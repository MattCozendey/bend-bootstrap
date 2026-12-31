# What the start of a turn passes
# ================================
#
# FACT begins: as law begins of own_turn_spec.bend, from Rt.run to the code of Rt.turn. It also says that what the run passes from there on (Passes of ../../../Native/proofs/passes.bend), it passes from Rt.run on. That both have
# the same result would not say this, and a walk of the machine needs it.

import Base
import ./begin_found.bend as Bf
import ../turn_bytes.bend as By
import ./deep.bend as Dp9
import ../../../Runtime/proofs/gc_fits.bend as Ft
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../Runtime/proofs/gc_lin.bend as L
import ../../../Native/proofs/leg.bend as Leg
import ../leg_run.bend as Lr
import ../turn_input.bend as Me9
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../Native/proofs/passes.bend as P
import ../../../../Program/impl.bend as Pg
import ../../../Runtime/impl.bend as Rt
import ./sim_heap.bend as ShQ
import ../../impl.bend as Sl
import ../sim_spec.bend as Ss
import ./sim_spec.bend as SsQ
import ../turn_begin.bend as Tb
import ./own_turn_begin.bend as TbN
import ./own_turn_input.bend as TiN
import ../turn_spec.bend as Ts
import ./own_turn_spec.bend as TsN

def Funs() -> Data:
  List<&2, Nt.Fun>

# From a jump to where the run passes
# -----------------------------------

# the run of c makes a jump to the function f, whose code is b. What b passes, c passes
def step(+p: Nat, +c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +f: Nt.Fn, +ws: P.Wds(), +s2: Nt.State, +b: Nt.Ins, +fs: Funs(), +g: P.Stop, +e: {Leg.run(1n+p, c, ls, s, fs) == Leg.jump(p, f, ws, s2) : Nt.Res}, found: {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>},
  h: P.Passes(p, b, ws, s2, fs, g)) -> P.Passes(1n+p, c, ls, s, fs, g):
  Leg.passes(1n+p, c, ls, s, fs, g, (%Equal.sym(Nt.Res, Leg.run(1n+p, c, ls, s, fs), Leg.jump(p, f, ws, s2), e) : Leg.Hits(_, fs, g); (b, (found, (False{}, h)))))

# the function u of n words
def code(+fs: Funs(), +u: Nat, +n: Nat, +c: Nt.Ins, h: Bf.Is(fs, u, n, c), +k: Nat, len: {Nat.is_eq(n, k) == True{} : Bool}) -> {Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), k) == Some{c} : Maybe<&2, Nt.Ins>}:
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, Nt.Fn.rt{u}), Some{Nt.Fun{Nt.Fn.rt{u}, n, c}}, h) : {Nt.Fun.code(_, k) == Some{c} : Maybe<&2, Nt.Ins>}
  %Equal.sym(Bool, Nat.is_eq(n, k), True{}, len) : {Nt.Fun.code.if(_, c) == Some{c} : Maybe<&2, Nt.Ins>}
  {==}

# The input
# ---------

def last.leg(+own9: Dp9.Deep(), +p: Nat, +fs: Funs(), +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng) ->
  {Leg.run(1n+p, Me9.Input.code(), [Nt.Wd.adr{a}, Nt.Wd.num{0n}, w], Ow.state(Dp9.own(own9), m, r, g), fs) == Leg.jump(p, Nt.Fn.rt{Rt.Rt.turn()}, [w], Ow.state(Dp9.own(own9), m, r, g)) : Nt.Res}:
  +s = Ow.state(Dp9.own(own9), m, r, g)
  +ls = {[Nt.Wd.adr{a}, Nt.Wd.num{0n}, w] : List<&2, Nt.Wd>}
  Equal.trans(Nt.Res, Leg.run(1n+p, Me9.Input.code(), ls, s, fs), Leg.run(1n+p, Me9.Input.last(), ls, s, fs), Leg.jump(p, Nt.Fn.rt{Rt.Rt.turn()}, [w], s), Lr.run.if(1n+p, True{}, Nt.Test.eq{}, Rt.L(1n), Rt.N(0n), Me9.Input.last(), Me9.Input.next(), ls, s, fs, {==}),
    Lr.run.jump(p, Nt.Fn.rt{Rt.Rt.turn()}, [Rt.L(2n)], ls, s, fs, [w], {==}))

def round.leg.at(+own9: Dp9.Deep(), +p: Nat, +fs: List<&2, Nt.Fun>, +a: Nat, +k: Nat, +x: Word(8n), +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +w2: Nt.Wd, +s2: Nt.State, +fits: {Nt.Nat.fits(k) == True{} : Bool},
  +byte: {Nt.Mem.byte(m, Hp.Eng.pages(g), Nt.Place.of(k, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, +made: {Nt.State.cell(Ow.state(Dp9.own(own9), m, r, g), Me9.Byte.cell(), Me9.Byte.wds(x, w)) == Nt.Made{w2, s2} : Nt.Made}) ->
  {Leg.run(p, Me9.Input.code(), [Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w], Ow.state(Dp9.own(own9), m, r, g), fs) == Leg.run(p, Me9.Input.again(), [Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}, w2], s2, fs) : Nt.Res}:
  +s = Ow.state(Dp9.own(own9), m, r, g)
  +ls = {[Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w] : List<&2, Nt.Wd>}
  +ls1 = {[Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}] : List<&2, Nt.Wd>}
  +e = Leg.run(p, Me9.Input.again(), [Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}, w2], s2, fs)
    Equal.trans(Nt.Res, Leg.run(p, Me9.Input.code(), ls, s, fs), Leg.run(p, Me9.Input.next(), ls, s, fs), e, Lr.run.if(p, False{}, Nt.Test.eq{}, Rt.L(1n), Rt.N(0n), Me9.Input.last(), Me9.Input.next(), ls, s, fs, {==}),
      Equal.trans(Nt.Res, Leg.run(p, Me9.Input.next(), ls, s, fs), Leg.run(p, Me9.Input.cell(), ls1, s, fs), e, Lr.run.let(p, Rt.Sub(Rt.L(1n), Rt.N(1n)), Me9.Input.cell(), ls, s, fs, Nt.Wd.num{k}, Me9.one.less(k, fits)),
        Lr.run.cell(p, Me9.Byte.cell(), Me9.Input.exps(), Me9.Input.again(), ls1, s, fs, Me9.Byte.wds(x, w), w2, s2,
          (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Mem.byte(m, Hp.Eng.pages(g), Nt.Place.of(k, a)), Some{Nt.Wd.word{8n, x}}, byte) : {Nt.Wds.cons(_, Some{[w]}) == Some{Me9.Byte.wds(x, w)} : Maybe<&2, List<&2, Nt.Wd>>}; {==}
            : {Nt.State.exps(s, Me9.Input.exps(), ls1) == Some{Me9.Byte.wds(x, w)} : Maybe<&2, List<&2, Nt.Wd>>}), made)))

def round.leg.goes(+own9: Dp9.Deep(), +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +a: Nat, +rest: List<&2, Word(8n)>, +x: Word(8n), +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +ready: TiN.Ready(own9, y, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), a, 1n+By.len(rest), xs, w, Ss.Here{m, r, g, new, old})) ->
  {Leg.run(p, Me9.Input.code(), [Nt.Wd.adr{a}, Nt.Wd.num{1n+By.len(rest)}, w], Ow.state(Dp9.own(own9), m, r, g), fs) ==
    Leg.run(p, Me9.Input.again(), [Nt.Wd.adr{a}, Nt.Wd.num{1n+By.len(rest)}, w, Nt.Wd.num{By.len(rest)}, Me9.Byte.word(x, w, r)], SsQ.Here.state(Dp9.own(own9), ShQ.Here.made(Dp9.own(own9), y, m, r, g, new, old, Me9.Byte.wds(x, w))), fs) : Nt.Res}:
  +bs = By.Back(Con{x, rest}, xs)
  +k = By.len(rest)
  +end = Ow.Top(g)
  +live = TiN.ready.live(own9, y, q, max, fl, ak, z, bs, a, 1n+k, xs, w, m, r, g, new, old, ready)
  +pg = Ow.pages(g)
  +bd = TiN.bounds(own9, y, fine, q, max, fl, ak, z, bs, a, k, xs, w, m, r, g, new, old, ready)
  round.leg.at(own9, p, fs, a, k, x, w, m, r, g, Me9.Byte.word(x, w, r), SsQ.Here.state(Dp9.own(own9), ShQ.Here.made(Dp9.own(own9), y, m, r, g, new, old, Me9.Byte.wds(x, w))),
    Ft.below(k, end, Ow.cap.of(g, end, Ow.engine(Dp9.own(own9), y, q, max, r, g, new, old, live), pg), L.fst(Gc.Le(k, end), Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), a), end), bd)),
    By.byte.at(k, bs, x, m, Hp.Eng.pages(g), end, a, pg, L.snd(Gc.Le(k, end), Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), a), end), bd), By.back.next(rest, x, xs), TiN.ready.words(own9, y, q, max, fl, ak, z, bs, a, 1n+k, xs, w, m, r, g, new, old, ready)),
    TiN.made.state(own9, y, x, xs, w, q, max, m, r, g, new, old, TiN.byte.made(own9, y, fine, q, max, fl, ak, z, bs, a, k, x, xs, w, m, r, g, new, old, ready)))

# from the code c with the locals ls to that of Rt.turn, in k steps. pass: what the run passes from there on, it passes from here on
def Goes(+own9: Dp9.Deep(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +i: List<&2, Word(8n)>, +fs: Funs(), +k: Nat, -run: Nat -> Nt.Res, +c: Nt.Ins, +ls: P.Wds(), +s: Nt.State) -> Type:
  Sigma<&1, &1, Nt.Wd, w => Sigma<&1, &1, Ss.Here, h => Sigma<&1, &1, TsN.Begun(own9, y, q, max, fl, ak, z, i, h, w), b =>
    Sigma<&1, &1, (@+p: Nat -> {run(Nat.add(k, p)) == Nt.Ins.run(p, Ts.Turn.code(), [w], SsQ.Here.state(Dp9.own(own9), h), fs) : Nt.Res}), u => Sigma<&1, &1, (@+p: Nat -> Gc.Lt(p, k) -> {run(p) == Nt.Res.more{} : Nt.Res}), l =>
      (@+p: Nat -> @+g: P.Stop -> P.Passes(p, Ts.Turn.code(), [w], SsQ.Here.state(Dp9.own(own9), h), fs, g) -> P.Passes(Nat.add(k, p), c, ls, s, fs, g))>>>>>

def goes.step(+own9: Dp9.Deep(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +i: List<&2, Word(8n)>, +fs: Funs(), +k: Nat, -run: Nat -> Nt.Res, -run2: Nat -> Nt.Res, +c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +c2: Nt.Ins, +ls2: P.Wds(), +s2: Nt.State, one: (@+p: Nat -> {run(1n+p) == run2(p) : Nt.Res}), two: (@+p: Nat -> {run(1n+p) == run2(p) : Nt.Res}),
  none: {run(0n) == Nt.Res.more{} : Nt.Res}, by: (@+p: Nat -> @+g: P.Stop -> P.Passes(p, c2, ls2, s2, fs, g) -> P.Passes(1n+p, c, ls, s, fs, g)), g: Goes(own9, y, q, max, fl, ak, z, i, fs, k, run2, c2, ls2, s2)) -> Goes(own9, y, q, max, fl, ak, z, i, fs, 1n+k, run, c, ls, s):
  (+w, (+h, (b, (goes, (less, pass))))) = g
  (w, (h, (b, (+p => Equal.trans(Nt.Res, run(1n+Nat.add(k, p)), run2(Nat.add(k, p)), Nt.Ins.run(p, Ts.Turn.code(), [w], SsQ.Here.state(Dp9.own(own9), h), fs), one(Nat.add(k, p)), goes(p)),
    (+p => lt => Me9.step.less(p, k, run, run2, two, none, less, lt), +p => +g2 => x => by(Nat.add(k, p))(g2)(pass(p)(g2)(x)))))))

def goes.back(+own9: Dp9.Deep(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +x: Word(8n), +rest: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, +fs: Funs(), +k: Nat, -run: Nat -> Nt.Res, +c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, g: Goes(own9, y, q, max, fl, ak, z, By.Back(rest, Con{x, xs}), fs, k, run, c, ls, s)) ->
  Goes(own9, y, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), fs, k, run, c, ls, s):
  %Me9.back.con(x, rest, xs) : Goes(own9, y, q, max, fl, ak, z, _, fs, k, run, c, ls, s)
  g

def Args(+a: Nat, +n: Nat, +w: Nt.Wd) -> P.Wds():
  [Nt.Wd.adr{a}, Nt.Wd.num{n}, w]

def last.all(+own9: Dp9.Deep(), +y: Rt.Layout, +fs: Funs(), +linked: Bf.Has(fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +a: Nat, +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, ready: TiN.Ready(own9, y, q, max, fl, ak, z, xs, a, 0n, xs, w, Ss.Here{m, r, g, new, old})) ->
  Goes(own9, y, q, max, fl, ak, z, xs, fs, 1n, p => Me9.Input.run(p, a, 0n, w, Ow.state(Dp9.own(own9), m, r, g), fs), Me9.Input.code(), Args(a, 0n, w), Ow.state(Dp9.own(own9), m, r, g)):
  +s = Ow.state(Dp9.own(own9), m, r, g)
  goes.step(own9, y, q, max, fl, ak, z, xs, fs, 0n, p => Me9.Input.run(p, a, 0n, w, s, fs), p => Nt.Ins.run(p, Ts.Turn.code(), [w], s, fs), Me9.Input.code(), Args(a, 0n, w), s, Ts.Turn.code(), [w], s, +p => TiN.last.goes(own9, p, y, fs, linked, a, w, m, r, g), +p => TiN.last.goes(own9, p, y, fs, linked, a, w, m, r, g),
    TiN.last.run(own9, 0n, y, fs, linked, a, w, m, r, g), +p => +g2 => x => step(p, Me9.Input.code(), Args(a, 0n, w), s, Nt.Fn.rt{Rt.Rt.turn()}, [w], s, Ts.Turn.code(), fs, g2, last.leg(own9, p, fs, a, w, m, r, g), code(fs, Rt.Rt.turn(), 1n, Ts.Turn.code(), Bf.turn(fs, linked), 1n, {==}), x),
    (w, (Ss.Here{m, r, g, new, old}, (TiN.last.begun(own9, y, q, max, fl, ak, z, a, xs, w, m, r, g, new, old, ready), (+p => {==}, (+p => lt => K.lt.zero({Nt.Ins.run(p, Ts.Turn.code(), [w], s, fs) == Nt.Res.more{} : Nt.Res}, p, lt), +p => +g2 => x => x))))))

def Loop(+own9: Dp9.Deep(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +a: Nat, +fs: Funs(), +rs: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, +w: Nt.Wd, +h: Ss.Here) -> Type:
  Goes(own9, y, q, max, fl, ak, z, By.Back(rs, xs), fs, 1n+By.len(rs), p => Me9.Input.run(p, a, By.len(rs), w, SsQ.Here.state(Dp9.own(own9), h), fs), Me9.Input.code(), Args(a, By.len(rs), w), SsQ.Here.state(Dp9.own(own9), h))

def round.pass(+own9: Dp9.Deep(), +p: Nat, +g2: P.Stop, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: Funs(), +linked: Bf.Has(fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +a: Nat, +rest: List<&2, Word(8n)>, +x: Word(8n), +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +ready: TiN.Ready(own9, y, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), a, 1n+By.len(rest), xs, w, Ss.Here{m, r, g, new, old}), t: P.Passes(p, Me9.Input.code(), Args(a, By.len(rest), Me9.Byte.word(x, w, r)), SsQ.Here.state(Dp9.own(own9), ShQ.Here.made(Dp9.own(own9), y, m, r, g, new, old, Me9.Byte.wds(x, w))), fs, g2)) ->
  P.Passes(1n+p, Me9.Input.code(), Args(a, 1n+By.len(rest), w), Ow.state(Dp9.own(own9), m, r, g), fs, g2):
  +k = By.len(rest)
  +w2 = Me9.Byte.word(x, w, r)
  +s = Ow.state(Dp9.own(own9), m, r, g)
  +s2 = SsQ.Here.state(Dp9.own(own9), ShQ.Here.made(Dp9.own(own9), y, m, r, g, new, old, Me9.Byte.wds(x, w)))
  +ls = {[Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}, w2] : List<&2, Nt.Wd>}
  step(p, Me9.Input.code(), Args(a, 1n+k, w), s, Nt.Fn.rt{Rt.Rt.input()}, Args(a, k, w2), s2, Me9.Input.code(), fs, g2,
    Equal.trans(Nt.Res, Leg.run(1n+p, Me9.Input.code(), Args(a, 1n+k, w), s, fs), Leg.run(1n+p, Me9.Input.again(), ls, s2, fs), Leg.jump(p, Nt.Fn.rt{Rt.Rt.input()}, Args(a, k, w2), s2), round.leg.goes(own9, 1n+p, y, fine, fs, q, max, fl, ak, z, a, rest, x, xs, w, m, r, g, new, old, ready),
      Lr.run.jump(p, Nt.Fn.rt{Rt.Rt.input()}, [Rt.L(0n), Rt.L(3n), Rt.L(4n)], ls, s2, fs, Args(a, k, w2), {==})), code(fs, Rt.Rt.input(), 3n, Me9.Input.code(), Bf.input(fs, linked), 3n, {==}), t)

def loop.con(+own9: Dp9.Deep(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: Funs(), +linked: Bf.Has(fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +a: Nat, +x: Word(8n), +rest: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +ready: TiN.Ready(own9, y, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), a, 1n+By.len(rest), xs, w, Ss.Here{m, r, g, new, old}), ih: Loop(own9, y, q, max, fl, ak, z, a, fs, rest, Con{x, xs}, Me9.Byte.word(x, w, r), ShQ.Here.made(Dp9.own(own9), y, m, r, g, new, old, Me9.Byte.wds(x, w)))) ->
  Loop(own9, y, q, max, fl, ak, z, a, fs, Con{x, rest}, xs, w, Ss.Here{m, r, g, new, old}):
  +k = By.len(rest)
  +w2 = Me9.Byte.word(x, w, r)
  +s = Ow.state(Dp9.own(own9), m, r, g)
  +s2 = SsQ.Here.state(Dp9.own(own9), ShQ.Here.made(Dp9.own(own9), y, m, r, g, new, old, Me9.Byte.wds(x, w)))
  goes.step(own9, y, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), fs, 1n+k, p => Me9.Input.run(p, a, 1n+k, w, s, fs), p => Me9.Input.run(p, a, k, w2, s2, fs), Me9.Input.code(), Args(a, 1n+k, w), s, Me9.Input.code(), Args(a, k, w2), s2,
    +p => TiN.round.step(own9, p, y, fine, fs, linked, q, max, fl, ak, z, a, rest, x, xs, w, m, r, g, new, old, ready), +p => TiN.round.step(own9, p, y, fine, fs, linked, q, max, fl, ak, z, a, rest, x, xs, w, m, r, g, new, old, ready),
    TiN.round.goes(own9, 0n, y, fine, fs, linked, q, max, fl, ak, z, a, rest, x, xs, w, m, r, g, new, old, ready), +p => +g2 => t => round.pass(own9, p, g2, y, fine, fs, linked, q, max, fl, ak, z, a, rest, x, xs, w, m, r, g, new, old, ready, t),
    goes.back(own9, y, q, max, fl, ak, z, x, rest, xs, fs, 1n+k, p => Me9.Input.run(p, a, k, w2, s2, fs), Me9.Input.code(), Args(a, k, w2), s2, ih))

def loop(+own9: Dp9.Deep(), rs: List<&2, Word(8n)>, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Bf.Has(fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +a: Nat, +xs: List<&2, Word(8n)>, +w: Nt.Wd, h: Ss.Here, +ready: TiN.Ready(own9, y, q, max, fl, ak, z, By.Back(rs, xs), a, By.len(rs), xs, w, h)) ->
  Loop(own9, y, q, max, fl, ak, z, a, fs, rs, xs, w, h):
  match rs h:
    case Nil{} Ss.Here{+m, +r, +g, +new, +old}:
      last.all(own9, y, fs, linked, q, max, fl, ak, z, a, xs, w, m, r, g, new, old, TiN.ready.as(own9, y, q, max, fl, ak, z, By.Back(Nil{}, xs), xs, a, By.len(Nil{}), 0n, xs, w, Ss.Here{m, r, g, new, old}, {==}, {==}, ready))
    case Con{+x, +rest} Ss.Here{+m, +r, +g, +new, +old}:
      +k = By.len(rest)
      +h2 = ShQ.Here.made(Dp9.own(own9), y, m, r, g, new, old, Me9.Byte.wds(x, w))
      +rd = {TiN.ready.as(own9, y, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), By.Back(Con{x, rest}, xs), a, By.len(Con{x, rest}), 1n+k, xs, w, Ss.Here{m, r, g, new, old}, {==}, {==}, ready) : TiN.Ready(own9, y, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), a, 1n+k, xs, w, Ss.Here{m, r, g, new, old})}
      loop.con(own9, y, fine, fs, linked, q, max, fl, ak, z, a, x, rest, xs, w, m, r, g, new, old, rd, loop(own9, rest, y, fine, fs, linked, q, max, fl, ak, z, a, Con{x, xs}, Me9.Byte.word(x, w, r), h2,
        TiN.ready.back(own9, y, q, max, fl, ak, z, a, k, x, rest, xs, Con{x, xs}, Me9.Byte.word(x, w, r), h2, TiN.round.of(own9, y, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), a, k, x, xs, w, m, r, g, new, old, rd, Ow.low.of(Dp9.own(own9), y, fine, q, max, r, g, new, old, TiN.ready.live(own9, y, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), a, 1n+k, xs, w, m, r, g, new, old, rd)), TiN.byte.made(own9, y, fine, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), a, k, x, xs, w, m, r, g, new, old, rd)))))

def loop.all(+own9: Dp9.Deep(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Bf.Has(fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +i: List<&2, Word(8n)>, +a: Nat, +w: Nt.Wd, +h: Ss.Here, ready: TiN.Ready(own9, y, q, max, fl, ak, z, i, a, By.len(i), Nil{}, w, h)) ->
  Goes(own9, y, q, max, fl, ak, z, i, fs, 1n+By.len(i), p => Me9.Input.run(p, a, By.len(i), w, SsQ.Here.state(Dp9.own(own9), h), fs), Me9.Input.code(), Args(a, By.len(i), w), SsQ.Here.state(Dp9.own(own9), h)):
  +rs = By.Back(i, Nil{})
  +e = By.back.twice(i)
  +l = Equal.trans(Nat, By.len(rs), Nat.add(By.len(i), 0n), By.len(i), By.back.len(i, Nil{}), K.add.zero(By.len(i)))
  +r0 = {(%Equal.sym(Nat, By.len(rs), By.len(i), l) : TiN.Ready(own9, y, q, max, fl, ak, z, i, a, _, Nil{}, w, h); ready) : TiN.Ready(own9, y, q, max, fl, ak, z, i, a, By.len(rs), Nil{}, w, h)}
  +r1 = {(%Equal.sym(List<&2, Word(8n)>, By.Back(rs, Nil{}), i, e) : TiN.Ready(own9, y, q, max, fl, ak, z, _, a, By.len(rs), Nil{}, w, h); r0) : TiN.Ready(own9, y, q, max, fl, ak, z, By.Back(rs, Nil{}), a, By.len(rs), Nil{}, w, h)}
  %l : Goes(own9, y, q, max, fl, ak, z, i, fs, 1n+_, p => Me9.Input.run(p, a, _, w, SsQ.Here.state(Dp9.own(own9), h), fs), Me9.Input.code(), Args(a, _, w), SsQ.Here.state(Dp9.own(own9), h))
  %e : Goes(own9, y, q, max, fl, ak, z, _, fs, 1n+By.len(rs), p => Me9.Input.run(p, a, By.len(rs), w, SsQ.Here.state(Dp9.own(own9), h), fs), Me9.Input.code(), Args(a, By.len(rs), w), SsQ.Here.state(Dp9.own(own9), h))
  loop(own9, rs, y, fine, fs, linked, q, max, fl, ak, z, a, Nil{}, w, h, r1)

# Rt.run
# ------

def leg.store(+own9: Dp9.Deep(), p: Nat, +i: Nat, +w: Nt.Wd, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +t: Nt.State, e: {Nt.State.store(Ow.state(Dp9.own(own9), m, r, g), Nat.add(i, Rt.Bottom.frame()), w) == Some{t} : Maybe<&2, Nt.State>}) ->
  {Leg.run(p, Nt.Ins.store{Rt.A(Rt.Bottom.frame()), i, Rt.W(w), c}, ls, Ow.state(Dp9.own(own9), m, r, g), fs) == Leg.run(p, c, ls, t, fs) : Nt.Res}:
  match p:
    case 0n:
      Tb.res.store(Nt.State.store(Ow.state(Dp9.own(own9), m, r, g), Nat.add(i, Rt.Bottom.frame()), w), t, s2 => Leg.run(0n, c, ls, s2, fs), e)
    case 1n+(+j):
      Tb.res.store(Nt.State.store(Ow.state(Dp9.own(own9), m, r, g), Nat.add(i, Rt.Bottom.frame()), w), t, s2 => Leg.run(1n+j, c, ls, s2, fs), e)

def start.leg(+own9: Dp9.Deep(), +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: Funs(), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(Dp9.own(own9), y, q, max, r, g, new, old), +a: Nat, +n: Nat) ->
  {Leg.run(1n+p, Tb.Run.code(), Tb.Run.locals(a, n), Ow.state(Dp9.own(own9), m, r, g), fs) == Leg.jump(p, Nt.Fn.rt{Rt.Rt.input()}, Args(a, n, Nt.Wd.ctor{Pg.Program.name.nil()}), Ow.state(Dp9.own(own9), Tb.Bottom.put(m), r, g)) : Nt.Res}:
  +ls = Tb.Run.locals(a, n)
  +nil = {Nt.Wd.ctor{Pg.Program.name.nil()} : Nt.Wd}
  +hdr = {Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}} : Nt.Wd}
  +end = Ow.Top(g)
  +four = TbN.ends.past(own9, y, fine, q, max, r, g, new, old, live)
  +s = Ow.state(Dp9.own(own9), m, r, g)
  +m1 = Nt.Mem.put([hdr], m, 2n)
  +s1 = Ow.state(Dp9.own(own9), m1, r, g)
  +s2 = Ow.state(Dp9.own(own9), Tb.Bottom.put(m), r, g)
  +e = Leg.jump(p, Nt.Fn.rt{Rt.Rt.input()}, Args(a, n, nil), s2)
  Equal.trans(Nt.Res, Leg.run(1n+p, Tb.Run.code(), ls, s, fs), Leg.run(1n+p, Tb.Run.next(), ls, s1, fs), e, leg.store(own9, 1n+p, 0n, hdr, Tb.Run.next(), ls, m, r, g, fs, s1, Ow.store(Dp9.own(own9), y, q, max, m, r, g, new, old, live, 2n, hdr, K.le.lt(2n, end, K.le.trans(3n, 4n, end, {==}, four)), {==})),
    Equal.trans(Nt.Res, Leg.run(1n+p, Tb.Run.next(), ls, s1, fs), Leg.run(1n+p, Tb.Run.call(), ls, s2, fs), e, leg.store(own9, 1n+p, 1n, Nt.Wd.none{}, Tb.Run.call(), ls, m1, r, g, fs, s2, Ow.store(Dp9.own(own9), y, q, max, m1, r, g, new, old, live, 3n, Nt.Wd.none{}, K.le.lt(3n, end, four), {==})),
      Lr.run.jump(p, Nt.Fn.rt{Rt.Rt.input()}, [Rt.L(0n), Rt.L(1n), Rt.W(nil)], ls, s2, fs, Args(a, n, nil), {==})))

# FACT begins: law begins of own_turn_spec.bend, with what the run passes
def begins(+own9: Dp9.Deep(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: Funs(), +linked: Bf.Has(fs), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +z: Gc.Tree, +i: List<&2, Word(8n)>, +a: Nat, +ws: P.Wds(), +fl: Nt.Wd, +fe: Bf.Since(Dp9.own(own9), m, fl),
  input: Dp9.Input.is(Dp9.own(own9), y, q, max, z, i, a, Hp.Turned.goes{ws, m, r, g, new, old}), +free: Ss.T(Ts.Tree.is_free(z))) ->
  Goes(own9, y, q, max, fl, Hp.Eng.oks(g), z, i, fs, 2n+By.len(i), p => Ts.Turn.run(p, a, By.len(i), Ow.state(Dp9.own(own9), m, r, g), fs), Tb.Run.code(), Tb.Run.locals(a, By.len(i)), Ow.state(Dp9.own(own9), m, r, g)):
  (+live, (hz, (_, (words, (room, (low, (_, four))))))) = input
  +n = By.len(i)
  +nil = {Nt.Wd.ctor{Pg.Program.name.nil()} : Nt.Wd}
  +s = Ow.state(Dp9.own(own9), m, r, g)
  +s2 = Ow.state(Dp9.own(own9), Tb.Bottom.put(m), r, g)
  goes.step(own9, y, q, max, fl, Hp.Eng.oks(g), z, i, fs, 1n+n, p => Ts.Turn.run(p, a, n, s, fs), p => Me9.Input.run(p, a, n, nil, s2, fs), Tb.Run.code(), Tb.Run.locals(a, n), s, Me9.Input.code(), Args(a, n, nil), s2,
    +p => TbN.start.step(own9, p, y, fine, fs, linked, q, max, m, r, g, new, old, live, a, n), +p => TbN.start.step(own9, p, y, fine, fs, linked, q, max, m, r, g, new, old, live, a, n), TbN.start.goes(own9, 0n, y, fine, fs, linked, q, max, m, r, g, new, old, live, a, n),
    +p => +g2 => t => step(p, Tb.Run.code(), Tb.Run.locals(a, n), s, Nt.Fn.rt{Rt.Rt.input()}, Args(a, n, nil), s2, Me9.Input.code(), fs, g2, start.leg(own9, p, y, fine, fs, q, max, m, r, g, new, old, live, a, n), code(fs, Rt.Rt.input(), 3n, Me9.Input.code(), Bf.input(fs, linked), 3n, {==}), t),
    loop.all(own9, y, fine, fs, linked, q, max, fl, Hp.Eng.oks(g), z, i, a, nil, Ss.Here{Tb.Bottom.put(m), r, g, new, old}, TbN.start.ready(own9, y, fine, q, max, m, r, g, new, old, fl, fe, z, i, a, live, hz, words, room, low, four, free)))
