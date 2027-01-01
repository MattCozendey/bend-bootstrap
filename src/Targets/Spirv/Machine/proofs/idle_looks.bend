# A lane without work looks at the boards
# =======================================
#
# Pass by pass, 8 lanes at a time; nobody shows anything, so then it decides as ./idle_passes.bend says.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Link/proofs/turn_mem.bend as Tm
import ../impl.bend as Ma
import ../group.bend as G
import ../peers.bend as Pr
import ./group.bend as Sl
import ./assign.bend as A
import ./together.bend as T
import ./zones.bend as Zo
import ./deals.bend as D
import ./control.bend as C
import ./control_own.bend as Co
import ./control_sites.bend as Cs
import ./columns.bend as Cl
import ./dispatch_deal.bend as Dd
import ./board_text.bend as Bt
import ./search.bend as S
import ./takes.bend as Tk
import ./lets.bend as L
import ./rooms.bend as Ro
import ./pass.bend as Pa
import ./turns_board.bend as Tu
import ./reads.bend as Re
import ./idle_loop.bend as Il
import ./idle_first.bend as Ifi
import ./idle_reads.bend as Ird
import ./lane_union.bend as Lu
import ./width_touched.bend as Wi
import ./known.bend as Kn
import ./known_zones.bend as Kz
import ./known_less.bend as Le
import ./idle_known.bend as Ik
import ./idle_fair.bend as If
import ./idle_symbols.bend as Is
import ./idle_apart.bend as Ia
import ./idle_zones.bend as Iz

import ./idle_loops.bend as Ip
import ./idle_passes.bend as Ie

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# what stays in all passes
def Stays(+l: Nat) -> L.Sets():
  [L.Known{G.On(), 1}, L.Known{G.Me(), Gr.U(l)}, L.Known{G.Aside(), 0}, L.Known{G.Fail(), 0}, L.Known{G.Wish(), 0}, L.Known{G.Fc(), 0}, L.Known{G.Ripe(), 0}]

def Passed(+two: Nat, +b: Bool, +p: Nat, +xs: Us(), +s: Nat, +vs: Us(), +bs: Mm.Buffers) -> Type:
  Tu.Passed(1n+p, two, b, xs, 8n+Pa.Start(s), Gr.U(1n+s), vs, bs)

# what the boards say
def Boards(+two: Nat, +b: Bool, +e: U32, +p: Nat, +xs: Us(), +bs: Mm.Buffers) -> Data:
  K.P2(Li.Le(List.length(&2, U32, xs), 64n), K.P2(Ifi.Calm(xs), K.P2(Bt.Slot.is(bs, two, 1n+p, 47n, e), Bt.Shown(xs, 0n, bs, two, b, e))))

def len.small(+xs: Us(), +h: Li.Le(List.length(&2, U32, xs), 64n)) -> S.Small(List.length(&2, U32, xs)):
  K.le.trans(List.length(&2, U32, xs), 64n, 448n, h, {==})

def passed(+two: Nat, +b: Bool, +e: U32, +p: Nat, +xs: Us(), +s: Nat, +vs: Us(), +bs: Mm.Buffers, +h: Li.Le(1n+s, 8n), bo: Boards(two, b, e, p, xs, bs), +a: Tu.At(vs, 1n+p, two, b, xs, Pa.Start(s), Gr.U(1n+s))) -> Passed(two, b, p, xs, s, vs, bs):
  match bo:
    case Tuple{+hx, Tuple{_, Tuple{+ep, +sh}}}:
      Tu.pass(1n+p, two, b, xs, s, vs, bs, e, h, len.small(xs, hx), ep, sh, a)

def ws.of(+two: Nat, +b: Bool, +p: Nat, +xs: Us(), +s: Nat, +vs: Us(), +bs: Mm.Buffers, x: Passed(two, b, p, xs, s, vs, bs)) -> Us():
  match x:
    case (+ws, (_, (_, _))):
      ws

def run.of(+two: Nat, +b: Bool, +p: Nat, +xs: Us(), +s: Nat, +vs: Us(), +bs: Mm.Buffers, x: Passed(two, b, p, xs, s, vs, bs)) -> {Me.Code.run(Tu.Pass(), Gr.U(1n+p), 0, 0, vs, bs) == Some{Me.St{ws.of(two, b, p, xs, s, vs, bs, x), bs}} : Maybe<&2, Me.St>}:
  match x:
    case (+ws, (+run, (_, _))):
      run

def at.of(+two: Nat, +b: Bool, +p: Nat, +xs: Us(), +s: Nat, +vs: Us(), +bs: Mm.Buffers, x: Passed(two, b, p, xs, s, vs, bs)) -> Tu.At(ws.of(two, b, p, xs, s, vs, bs, x), 1n+p, two, b, xs, 8n+Pa.Start(s), Tu.Next(8n+Pa.Start(s), Gr.U(1n+s), xs)):
  match x:
    case (+ws, (_, (+a, _))):
      a

def one.stays(+two: Nat, +b: Bool, +p: Nat, +xs: Us(), +s: Nat, +vs: Us(), +bs: Mm.Buffers, x: Passed(two, b, p, xs, s, vs, bs), +i: U32, +v: U32, h: Bt.Vars.has(vs, i, v), g: {Bt.Numbers.has(Bt.Read.vars(), i) == False{} : Bool}) -> Bt.Vars.has(ws.of(two, b, p, xs, s, vs, bs, x), i, v):
  match x:
    case (+ws, (_, (_, but))):
      L.keep.one(Bt.Read.vars(), vs, ws, i, v, but, h, g)

def stays(kp: L.Sets(), +two: Nat, +b: Bool, +e: U32, +p: Nat, +xs: Us(), +s: Nat, +vs: Us(), +bs: Mm.Buffers, +h: Li.Le(1n+s, 8n), +bo: Boards(two, b, e, p, xs, bs), +a: Tu.At(vs, 1n+p, two, b, xs, Pa.Start(s), Gr.U(1n+s)), hk: L.Has.all(kp, vs), hn: L.Sets.not(kp, Bt.Read.vars())) ->
  L.Has.all(kp, ws.of(two, b, p, xs, s, vs, bs, passed(two, b, e, p, xs, s, vs, bs, h, bo, a))):
  match kp hk hn:
    case Nil{} _ _:
      Unit{}
    case Con{L.Known{+i, +v}, +rest} Tuple{x, more} Tuple{y, mores}:
      (one.stays(two, b, p, xs, s, vs, bs, passed(two, b, e, p, xs, s, vs, bs, h, bo, a), i, v, x, y), stays(rest, two, b, e, p, xs, s, vs, bs, h, bo, a, more, mores))

# the shader's pass is this look
def run.pass(+two: Nat, +b: Bool, +p: Nat, +xs: Us(), +s: Nat, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +h: Li.Le(1n+s, 8n), a: Tu.At(vs, 1n+p, two, b, xs, Pa.Start(s), Gr.U(1n+s)), +go: {Me.Code.run(Tu.Pass(), Gr.U(1n+p), 0, 0, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}) -> {Me.Code.run(Ip.Pass(), Gr.U(1n+p), 0, 0, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>}:
  match a:
    case Tuple{+r, +kn}:
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Ip.Pass(), Gr.U(1n+p), 0, 0, vs, bs), Me.Code.run(Tu.Pass(), Gr.U(1n+p), 0, 0, vs, bs), Some{Me.St{ws, bs}},
        Re.body.pass(G.Group.slice(Re.Decide()), G.Group.slice(G.Group.turn()), Gr.U(1n+p), s, vs, bs, r, L.got(Tu.Known(1n+p, two, b, xs, Pa.Start(s), Gr.U(1n+s)), vs, G.Stage(), Gr.U(1n+s), r, {==}, kn, {==}), Re.stage.ok(s, h)), go)

# What it knows before a look
# ---------------------------

def stage.up(+vs: Us(), +ss: Us(), +s: Nat, h: Bt.Vars.has(vs, G.Stage(), Gr.U(1n+s))) -> Ip.At(vs, ss, G.Stage(), Ik.Num(U32.add(Gr.U(s), 1))):
  %Equal.sym(U32, U32.add(Gr.U(s), 1), Gr.U(1n+s), Re.one.more(s)) : Ip.At(vs, ss, G.Stage(), Ik.Num(_))
  Ip.num(vs, ss, G.Stage(), Gr.U(1n+s), h)

def looks(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +xs: Us(), +s: Nat, +vs: Us(), a: Tu.At(vs, 1n+p, two, b, xs, Pa.Start(s), Gr.U(1n+s)), st: L.Has.all(Stays(1n+p), vs)) -> Kn.Vars.hold(Ie.Env.vs(Ik.Look.env(Gr.U(s))), vs, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Ia.Starts(8n, two, Nat.mul(8n, s)))):
  match a st:
    case Tuple{+r, +kn} Tuple{+on, Tuple{+me, Tuple{+ap, Tuple{+fa, Tuple{+wi, Tuple{+fc, Tuple{+ri, _}}}}}}}:
      +us = Tu.Known(1n+p, two, b, xs, Pa.Start(s), Gr.U(1n+s))
      +ss = Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Ia.Starts(8n, two, Nat.mul(8n, s)))
      +ba = Gr.U(Nat.mul(1n+p, Sl.Slice.size(two)))
      (Ip.num(vs, ss, G.On(), 1, on), (Ip.sym(vs, ss, G.Base(), 1, ba, L.got(us, vs, G.Base(), ba, r, {==}, kn, {==}), {==}), (Ip.sym(vs, ss, G.Me(), 3, Gr.U(1n+p), me, {==}), (Ip.num(vs, ss, G.Aside(), 0, ap), (Ip.num(vs, ss, G.Fail(), 0, fa), (Ip.num(vs, ss, G.Wish(), 0, wi),
        (Ip.free(vs, ss, G.FL(), r, {==}), (Ip.free(vs, ss, G.FH(), r, {==}), (Ip.free(vs, ss, G.OL(), r, {==}), (Ip.free(vs, ss, G.OH(), r, {==}), (Ip.free(vs, ss, G.PL(), r, {==}), (Ip.free(vs, ss, G.PH(), r, {==}), (Ip.free(vs, ss, G.QL(), r, {==}), (Ip.free(vs, ss, G.QH(), r, {==}),
          (Ip.sym(vs, ss, G.Rel(), 2, Is.Rel(two), L.got(us, vs, G.Rel(), Is.Rel(two), r, {==}, kn, {==}), {==}), (Ip.sym(vs, ss, Ma.Two(), 5, Gr.U(two), L.got(us, vs, Ma.Two(), Gr.U(two), r, {==}, kn, {==}), {==}), (Ip.sym(vs, ss, G.Bank(), 6, Me.Bit(b), L.got(us, vs, G.Bank(), Me.Bit(b), r, {==}, kn, {==}), {==}),
            (Ip.num(vs, ss, Ma.Run(), 1, L.got(us, vs, Ma.Run(), 1, r, {==}, kn, {==})), (stage.up(vs, ss, s, L.got(us, vs, G.Stage(), Gr.U(1n+s), r, {==}, kn, {==})), (Ip.num(vs, ss, G.Fc(), 0, fc), (Ip.num(vs, ss, G.Ripe(), 0, ri),
              (Ip.free(vs, ss, G.T2(), r, {==}), (Ip.free(vs, ss, G.T(), r, {==}), (Ip.free(vs, ss, G.CH(), r, {==}), (Ip.free(vs, ss, G.U0(), r, {==}), Unit{})))))))))))))))))))))))))

# after the last look
def zeros(+vs: Us(), +ss: Us(), +i: U32, +x: U32, +e: {x == 0 : U32}, h: Bt.Vars.has(vs, i, x)) -> Ip.At(vs, ss, i, Ik.Num(0)):
  Ip.num(vs, ss, i, 0, (%e : Bt.Vars.has(vs, i, _); h))

def last(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +xs: Us(), +vs: Us(), a: K.P2(L.Room(vs), L.Has.all(Re.Ends(1n+p, two, b, xs, xs), vs)), +hc: Ip.Calms(xs), st: L.Has.all(Stays(1n+p), vs)) -> Ie.Nine(two, b, new, asks, e, ep, y, pa, ck, br, p, vs):
  match a hc st:
    case Tuple{+r, +kn} Tuple{+c0, Tuple{+c2, Tuple{+c3, +c4}}} Tuple{+on, Tuple{+me, Tuple{+ap, Tuple{+fa, Tuple{+wi, Tuple{+fc, Tuple{+ri, _}}}}}}}:
      +us = Re.Ends(1n+p, two, b, xs, xs)
      +ss = Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Nil{})
      +ba = Gr.U(Nat.mul(1n+p, Sl.Slice.size(two)))
      +ys = Bt.After(32n, xs)
      (r, (Ip.num(vs, ss, G.On(), 1, on), (Ip.sym(vs, ss, G.Base(), 1, ba, L.got(us, vs, G.Base(), ba, r, {==}, kn, {==}), {==}), (Ip.sym(vs, ss, G.Me(), 3, Gr.U(1n+p), me, {==}), (Ip.num(vs, ss, G.Aside(), 0, ap), (Ip.num(vs, ss, G.Fail(), 0, fa), (Ip.num(vs, ss, G.Wish(), 0, wi),
        (zeros(vs, ss, G.FL(), Cl.Col(0n, xs), Ip.col(0n, xs, c0), L.got(us, vs, G.FL(), Cl.Col(0n, xs), r, {==}, kn, {==})), (zeros(vs, ss, G.FH(), Cl.Col(0n, ys), Ip.col(0n, ys, Ip.nobody.after(32n, 0n, xs, c0)), L.got(us, vs, G.FH(), Cl.Col(0n, ys), r, {==}, kn, {==})), (zeros(vs, ss, G.OL(), Cl.Col(2n, xs), Ip.col(2n, xs, c2), L.got(us, vs, G.OL(), Cl.Col(2n, xs), r, {==}, kn, {==})), (zeros(vs, ss, G.OH(), Cl.Col(2n, ys), Ip.col(2n, ys, Ip.nobody.after(32n, 2n, xs, c2)), L.got(us, vs, G.OH(), Cl.Col(2n, ys), r, {==}, kn, {==})), (zeros(vs, ss, G.PL(), Cl.Col(3n, xs), Ip.col(3n, xs, c3), L.got(us, vs, G.PL(), Cl.Col(3n, xs), r, {==}, kn, {==})), (zeros(vs, ss, G.PH(), Cl.Col(3n, ys), Ip.col(3n, ys, Ip.nobody.after(32n, 3n, xs, c3)), L.got(us, vs, G.PH(), Cl.Col(3n, ys), r, {==}, kn, {==})), (zeros(vs, ss, G.QL(), Cl.Col(4n, xs), Ip.col(4n, xs, c4), L.got(us, vs, G.QL(), Cl.Col(4n, xs), r, {==}, kn, {==})), (zeros(vs, ss, G.QH(), Cl.Col(4n, ys), Ip.col(4n, ys, Ip.nobody.after(32n, 4n, xs, c4)), L.got(us, vs, G.QH(), Cl.Col(4n, ys), r, {==}, kn, {==})),
          (Ip.sym(vs, ss, G.Rel(), 2, Is.Rel(two), L.got(us, vs, G.Rel(), Is.Rel(two), r, {==}, kn, {==}), {==}), (Ip.sym(vs, ss, Ma.Two(), 5, Gr.U(two), L.got(us, vs, Ma.Two(), Gr.U(two), r, {==}, kn, {==}), {==}), (Ip.sym(vs, ss, G.Bank(), 6, Me.Bit(b), L.got(us, vs, G.Bank(), Me.Bit(b), r, {==}, kn, {==}), {==}),
            (Ip.num(vs, ss, Ma.Run(), 1, L.got(us, vs, Ma.Run(), 1, r, {==}, kn, {==})), (Ip.num(vs, ss, G.Stage(), 9, L.got(us, vs, G.Stage(), 9, r, {==}, kn, {==})), (Ip.num(vs, ss, G.Fc(), 0, fc), (Ip.num(vs, ss, G.Ripe(), 0, ri), Unit{}))))))))))))))))))))))

# The looks
# ---------

def few(s: Nat, +h: Li.Le(1n+s, 8n)) -> K.P2(Yes(Nat.is_lt(s, 8n)), Yes(Nat.is_lt(Nat.mul(8n, s), 57n))):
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
    case 8n++q:
      K.ff(K.P2(Yes(Nat.is_lt(8n+q, 8n)), Yes(Nat.is_lt(Nat.mul(8n, 8n+q), 57n))), h)

def whole(+n: Nat, +m: Nat, +h: {Nat.is_lt(n, m) == False{} : Bool}) -> Li.Le(m, n):
  K.lt.not(n, m, h)

def more.le(+xs: Us(), +s: Nat, +h: {Nat.is_lt(8n+Pa.Start(s), List.length(&2, U32, xs)) == True{} : Bool}, +g: Li.Le(List.length(&2, U32, xs), 64n)) -> Li.Le(2n+s, 8n):
  Re.stage.next(1n+s, K.le.trans(1n+Pa.Start(1n+s), List.length(&2, U32, xs), 64n, K.lt.le(8n+Pa.Start(s), List.length(&2, U32, xs), h), g))

def calm.of(+two: Nat, +b: Bool, +e: U32, +p: Nat, +xs: Us(), +bs: Mm.Buffers, bo: Boards(two, b, e, p, xs, bs)) -> Ip.Calms(xs):
  match bo:
    case Tuple{_, Tuple{+c, _}}:
      Ip.calms(xs, c)

def runs(+two: Nat, +b: Bool, +p: Nat, +xs: Us(), +s: Nat, +vs: Us(), a: Tu.At(vs, 1n+p, two, b, xs, Pa.Start(s), Gr.U(1n+s))) -> Bt.Vars.has(vs, Ma.Run(), 1):
  match a:
    case Tuple{+r, +kn}:
      L.got(Tu.Known(1n+p, two, b, xs, Pa.Start(s), Gr.U(1n+s)), vs, Ma.Run(), 1, r, {==}, kn, {==})

def touches(+two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +es: D.Deals(), +xs: Us(), +s: Nat, +vs: Us(), +bs: Mm.Buffers, hs: K.P2(Yes(Nat.is_lt(s, 8n)), Yes(Nat.is_lt(Nat.mul(8n, s), 57n))), c: Ie.Cond(two, p, b, k, w, es), +f: Is.Fit(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br), m: Ie.Mems(two, b, new, asks, e, ep, y, pa, ck, br, p, bs), +a: Tu.At(vs, 1n+p, two, b, xs, Pa.Start(s), Gr.U(1n+s)), +st: L.Has.all(Stays(1n+p), vs)) -> Zo.Inside(T.Code.touches(Ip.Pass(), Gr.U(1n+p), 0, 0, vs, bs), Ie.Zs(two, p, b, w, es)):
  match hs c m:
    case Tuple{+h8, +h57} Tuple{+c1, Tuple{+c2, Tuple{+c3, Tuple{+c4, Tuple{+c5, +l0}}}}} Tuple{+g, +hw}:
      +n = Gr.U(1n+p)
      Ie.inside.look(T.Code.touches(Ip.Pass(), n, 0, 0, vs, bs), two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, es, s, h57, (c1, (c2, (c3, (c4, (c5, l0))))), Kz.code(Ip.Pass(), Ie.Env.vs(Ik.Look.env(Gr.U(s))), Ik.Last.cells(), Ik.Fars(), Ik.Look.side(Gr.U(s)), Ik.Look.zones(), n, 0, 0, vs, bs, Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Ia.Starts(8n, two, Nat.mul(8n, s))),
        If.look.fair(s, h8), looks(two, b, new, asks, e, ep, y, pa, ck, br, p, xs, s, vs, a, st), hw, Ia.fars(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Ia.Starts(8n, two, Nat.mul(8n, s)), f), Ia.side(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, s, bs, g, l0, h8, f)))

# n: whether there are more lanes
def then(u: Bool, +q: Nat, +two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +es: D.Deals(), +xs: Us(), +s: Nat, +bs: Mm.Buffers, +ws: Us(), +c: Ie.Cond(two, p, b, k, w, es), +f: Is.Fit(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br), +bo: Boards(two, b, e, p, xs, bs), +m: Ie.Mems(two, b, new, asks, e, ep, y, pa, ck, br, p, bs), +e0: {Nat.is_lt(8n+Pa.Start(s), List.length(&2, U32, xs)) == u : Bool}, +a: Tu.At(ws, 1n+p, two, b, xs, 8n+Pa.Start(s), Tu.Next(8n+Pa.Start(s), Gr.U(1n+s), xs)), +st: L.Has.all(Stays(1n+p), ws),
  go: @+e1: {Nat.is_lt(8n+Pa.Start(s), List.length(&2, U32, xs)) == True{} : Bool} -> Ip.Goal(q, Gr.U(1n+p), ws, bs, Ie.Zs(two, p, b, w, es))) -> Ip.Goal(q, Gr.U(1n+p), ws, bs, Ie.Zs(two, p, b, w, es)):
  match u:
    case True{}:
      go(e0)
    case False{}:
      Ie.decide(q, two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, es, ws, bs, c, f, last(two, b, new, asks, e, ep, y, pa, ck, br, p, xs, ws, Ird.last.at(1n+p, two, b, xs, 8n+Pa.Start(s), Gr.U(1n+s), ws, whole(8n+Pa.Start(s), List.length(&2, U32, xs), e0), a), calm.of(two, b, e, p, xs, bs, bo), st), m)

def go(q: Nat, +two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +es: D.Deals(), +xs: Us(), +s: Nat, +vs: Us(), +bs: Mm.Buffers, +h: Li.Le(1n+s, 8n), +c: Ie.Cond(two, p, b, k, w, es), +f: Is.Fit(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br), +bo: Boards(two, b, e, p, xs, bs), +m: Ie.Mems(two, b, new, asks, e, ep, y, pa, ck, br, p, bs), +a: Tu.At(vs, 1n+p, two, b, xs, Pa.Start(s), Gr.U(1n+s)), +st: L.Has.all(Stays(1n+p), vs)) -> Ip.Goal(q, Gr.U(1n+p), vs, bs, Ie.Zs(two, p, b, w, es)):
  match q:
    case 0n:
      Ip.zero(Gr.U(1n+p), vs, bs, Ie.Zs(two, p, b, w, es), runs(two, b, p, xs, s, vs, a))
    case 1n+(+q):
      +n = Gr.U(1n+p)
      +ss = Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, Ia.Starts(8n, two, Nat.mul(8n, s)))
      +hs = few(s, h)
      +x = {ws.of(two, b, p, xs, s, vs, bs, passed(two, b, e, p, xs, s, vs, bs, h, bo, a)) : Us()}
      +run = {run.pass(two, b, p, xs, s, vs, bs, x, h, a, run.of(two, b, p, xs, s, vs, bs, passed(two, b, e, p, xs, s, vs, bs, h, bo, a))) : {Me.Code.run(Ip.Pass(), n, 0, 0, vs, bs) == Some{Me.St{x, bs}} : Maybe<&2, Me.St>}}
      +a2 = at.of(two, b, p, xs, s, vs, bs, passed(two, b, e, p, xs, s, vs, bs, h, bo, a))
      +s2 = stays(Stays(1n+p), two, b, e, p, xs, s, vs, bs, h, bo, a, st, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))
      Ip.step.of(Some{Me.St{x, bs}}, q, n, vs, bs, Ie.Zs(two, p, b, w, es), runs(two, b, p, xs, s, vs, a),
        touches(two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, es, xs, s, vs, bs, hs, c, f, m, a, st), run,
        then(Nat.is_lt(8n+Pa.Start(s), List.length(&2, U32, xs)), q, two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, es, xs, s, bs, x, c, f, bo, m, {==}, a2, s2,
          +e1 => go(q, two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, es, xs, 1n+s, x, bs, more.le(xs, s, e1, K.p2.fst(Li.Le(List.length(&2, U32, xs), 64n), K.P2(Ifi.Calm(xs), K.P2(Bt.Slot.is(bs, two, 1n+p, 47n, e), Bt.Shown(xs, 0n, bs, two, b, e))), bo)), c, f, bo, m, Re.more.at(1n+p, two, b, xs, s, x, e1, a2), s2)))
