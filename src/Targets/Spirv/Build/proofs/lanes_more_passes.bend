# The way to the next call, with more functions
# ==============================================
#
# Passes of ../../../../Compiler/Native/proofs/checked_passes.bend says that a run which keeps a rule comes to a function. With more functions (More of ./alone_more.bend) it comes there too: LEMMA passes. Made by handover/inside/lanes_more_passes.py

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/passes.bend as Ow
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ./alone_more.bend as Mr
import ./lanes_more_run.bend as Rn

def Ws() -> Data:
  List<&2, Nt.Wd>

def MI() -> Data:
  Maybe<&2, Nt.Ins>

def MF() -> Data:
  Maybe<&2, Nt.Fun>

# The parts of a way
# ------------------

def word(w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Data, -g: Nt.Wd -> Data, h: Ow.In.word(w, f), next: @+x: Nt.Wd -> f(x) -> g(x)) -> Ow.In.word(w, g):
  match w h:
    case Some{+x} h:
      next(x)(h)
    case None{} h:
      Empty.absurd(Empty, h)

def words(w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Data, -g: List<&2, Nt.Wd> -> Data, h: Ow.In.words(w, f), next: @+x: List<&2, Nt.Wd> -> f(x) -> g(x)) -> Ow.In.words(w, g):
  match w h:
    case Some{+x} h:
      next(x)(h)
    case None{} h:
      Empty.absurd(Empty, h)

def state(w: Maybe<&2, Nt.State>, -f: Nt.State -> Data, -g: Nt.State -> Data, h: Ow.In.state(w, f), next: @+x: Nt.State -> f(x) -> g(x)) -> Ow.In.state(w, g):
  match w h:
    case Some{+x} h:
      next(x)(h)
    case None{} h:
      Empty.absurd(Empty, h)

def place(w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Data, -g: Nt.Place -> Data, h: Ow.In.place(w, f), next: @+x: Nt.Place -> f(x) -> g(x)) -> Ow.In.place(w, g):
  match w h:
    case Some{+x} h:
      next(x)(h)
    case None{} h:
      Empty.absurd(Empty, h)

def adr(w: Maybe<&2, Nat>, -f: Nat -> Data, -g: Nat -> Data, h: Ow.In.adr(w, f), next: @+x: Nat -> f(x) -> g(x)) -> Ow.In.adr(w, g):
  match w h:
    case Some{+x} h:
      next(x)(h)
    case None{} h:
      Empty.absurd(Empty, h)

def made(r: Nt.Made, -f: Nt.Wd -> Nt.State -> Data, -g: Nt.Wd -> Nt.State -> Data, h: Ow.In.made(r, f), next: @+x: Nt.Wd -> @+s: Nt.State -> f(x)(s) -> g(x)(s)) -> Ow.In.made(r, g):
  match r h:
    case Nt.Made{+w, +s} h:
      next(w)(s)(h)
    case Nt.Made.wrong{} h:
      Empty.absurd(Empty, h)

def byte(+w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Data, -g: Word(8n) -> Data, h: Ow.In.byte(w, f), next: @+x: Word(8n) -> f(x) -> g(x)) -> Ow.In.byte(w, g):
  (+b, (a, i)) = h
  (b, (a, next(b)(i)))

def num(+w: Maybe<&2, Nt.Wd>, -f: Nat -> Data, -g: Nat -> Data, h: Ow.In.num(w, f), next: @+x: Nat -> f(x) -> g(x)) -> Ow.In.num(w, g):
  (+b, (a, i)) = h
  (b, (a, next(b)(i)))

def test(b: Maybe<&2, Bool>, -f: Unit -> Data, -g: Unit -> Data, -f2: Unit -> Data, -g2: Unit -> Data, h: Ow.In.if(b, f, g), k: f(Unit{}) -> f2(Unit{}), l: g(Unit{}) -> g2(Unit{})) -> Ow.In.if(b, f2, g2):
  match b h:
    case Some{True{}} h:
      k(h)
    case Some{False{}} h:
      l(h)
    case None{} h:
      Empty.absurd(Empty, h)

def fix(b: Maybe<&2, Bool>, +w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Data, -g: Unit -> Data, -f2: Nt.Wd -> Data, -g2: Unit -> Data, h: Ow.In.fix(b, w, f, g), k: @+x: Nt.Wd -> f(x) -> f2(x), l: g(Unit{}) -> g2(Unit{})) -> Ow.In.fix(b, w, f2, g2):
  match b h:
    case Some{True{}} h:
      word(w, f, f2, h, k)
    case Some{False{}} h:
      l(h)
    case None{} h:
      Empty.absurd(Empty, h)

# two runs where the first does not go wrong
def then(r: Nt.Res, +q: Nt.Res, -f: Nt.Wd -> Nt.State -> Data, -g: Nt.Wd -> Nt.State -> Data, e: Mr.Rel(r, q), h: Ow.In.then(r, f), next: @+x: Nt.Wd -> @+s: Nt.State -> f(x)(s) -> g(x)(s)) -> Ow.In.then(q, g):
  match r e h:
    case Nt.Res.ret{+w, +s} e h:
      %e : Ow.In.then(_, g)
      next(w)(s)(h)
    case Nt.Res.trap{} _ h:
      Empty.absurd(Ow.In.then(q, g), h)
    case Nt.Res.wrong{} _ h:
      Empty.absurd(Ow.In.then(q, g), h)
    case Nt.Res.more{} _ h:
      Empty.absurd(Ow.In.then(q, g), h)

def need(+r: Nt.Res, +q: Nt.Res, -f: Nt.Wd -> Nt.State -> Data, -g: Nt.Wd -> Nt.State -> Data, e: Mr.Rel(r, q), h: Ow.In.need(r, f), next: @+x: Nt.Wd -> @+s: Nt.State -> f(x)(s) -> g(x)(s)) -> Ow.In.need(q, g):
  (+w, (+s, (+a, (b, i)))) = h
  (w, (s, (Equal.sym(Nt.Res, Nt.Res.ret{w, s}, q, (%a : Mr.Rel(_, q); e)), (b, next(w)(s)(i)))))

# the code that fs finds is that of gs
def code.at(d: MF(), +n: Nat, +c: Nt.Ins, +e: {Nt.Fun.code(d, n) == Some{c} : MI()}, +z: MF(), a: Mr.Finds(d, z)) -> {Nt.Fun.code(z, n) == Some{c} : MI()}:
  match a:
    case Inl{+x}:
      K.none.some(Nt.Ins, {Nt.Fun.code(z, n) == Some{c} : MI()}, c, (%x : {Nt.Fun.code(_, n) == Some{c} : MI()}; e))
    case Inr{+x}:
      %x : {Nt.Fun.code(_, n) == Some{c} : MI()}
      e

def code.of(w: MI(), +v: MI(), -f: Nt.Ins -> Data, -g: Nt.Ins -> Data, h: Ow.In.code(w, f), same: @+c: Nt.Ins -> {w == Some{c} : MI()} -> {v == Some{c} : MI()}, next: @+x: Nt.Ins -> f(x) -> g(x)) -> Ow.In.code(v, g):
  match w h same:
    case Some{+c} h same:
      %Equal.sym(MI(), v, Some{c}, same(c)({==})) : Ow.In.code(_, g)
      next(c)(h)
    case None{} h _:
      Empty.absurd(Ow.In.code(v, g), h)

def code(+d: MF(), +z: MF(), +n: Nat, -f: Nt.Ins -> Data, -g: Nt.Ins -> Data, +a: Mr.Finds(d, z), h: Ow.In.code(Nt.Fun.code(d, n), f), next: @+x: Nt.Ins -> f(x) -> g(x)) -> Ow.In.code(Nt.Fun.code(z, n), g):
  code.of(Nt.Fun.code(d, n), Nt.Fun.code(z, n), f, g, h, +c => e => code.at(d, n, c, e, z, a), next)

def enter.pick(b: Bool, -A: Data, -B: Data, -C: Data, h: Ow.Pick(b, A, B), next: B -> C) -> Ow.Pick(b, A, C):
  match b:
    case True{}:
      h
    case False{}:
      next(h)

def enter(+nr: Ck.Rule, +p: Nat, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs), +g: Ow.Stop, -A: Nt.Ins -> Data, -B: Nt.Ins -> Data, h: Pc.Enter(nr, p, f, ws, s, fs, g, A), next: @+c: Nt.Ins -> A(c) -> B(c)) -> Pc.Enter(nr, p, f, ws, s, gs, g, B):
  (+c, (e, (+b, i))) = h
  (c, (code.at(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), c, e, Ck.Plain.find(nr, gs, f), Rn.finds(nr, fs, gs, m, f)), (b, enter.pick(b, {Ow.Stop{p, f, ws, s} == g : Ow.Stop}, A(c), B(c), i, next(c)))))

def named(+nr: Ck.Rule, +p: Nat, +x: Nt.Wd, +ws: Ws(), +s: Nt.State, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs), +g: Ow.Stop, -A: Nt.Ins -> Data, -B: Nt.Ins -> Data, h: Sigma<&2, &2, Nt.Fn, f => Ow.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, fs, g, A))>, next: @+c: Nt.Ins -> A(c) -> B(c)) -> Sigma<&2, &2, Nt.Fn, f => Ow.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, gs, g, B))>:
  (+f, (e, i)) = h
  (f, (e, enter(nr, p, f, ws, s, fs, gs, m, g, A, B, i, next)))

# The way
# -------

# LEMMA
def passes(+nr: Ck.Rule, n: Nat, c: Nt.Ins, +ls: Ws(), +s: Nt.State, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs), +g: Ow.Stop, h: Pc.Passes(nr, n, c, ls, s, fs, g)) -> Pc.Passes(nr, n, c, ls, s, gs, g):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      word(Ck.State.exp(nr, s, e, ls), w => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), w => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, gs, g), h, +w => hx => passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, gs, m, g, hx))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      test(Ck.State.test(nr, s, o, x, y, ls), u => Pc.Passes(nr, n0, a, ls, s, fs, g), u => Pc.Passes(nr, n0, b, ls, s, fs, g), u => Pc.Passes(nr, n0, a, ls, s, gs, g), u => Pc.Passes(nr, n0, b, ls, s, gs, g), h, k => passes(nr, n0, a, ls, s, fs, gs, m, g, k), k => passes(nr, n0, b, ls, s, fs, gs, m, g, k))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      words(Ck.State.exps(nr, s, es, ls), ws => Ow.In.made(Ck.State.cell(nr, s, t, ws), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), ws => Ow.In.made(Ck.State.cell(nr, s, t, ws), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs, g)), h, +ws => hx => made(Ck.State.cell(nr, s, t, ws), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs, g), hx, +w => +s2 => hxx => passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m, g, hxx)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      adr(Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => Ow.In.word(Ck.State.exp(nr, s, e, ls), w => Ow.In.state(Ck.State.store(nr, s, b, w), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g))), b => Ow.In.word(Ck.State.exp(nr, s, e, ls), w => Ow.In.state(Ck.State.store(nr, s, b, w), s2 => Pc.Passes(nr, n0, d, ls, s2, gs, g))), h, +b => hx => word(Ck.State.exp(nr, s, e, ls), w => Ow.In.state(Ck.State.store(nr, s, b, w), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g)), w => Ow.In.state(Ck.State.store(nr, s, b, w), s2 => Pc.Passes(nr, n0, d, ls, s2, gs, g)), hx, +w => hxx => state(Ck.State.store(nr, s, b, w), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g), s2 => Pc.Passes(nr, n0, d, ls, s2, gs, g), hxx, +s2 => hxxx => passes(nr, n0, d, ls, s2, fs, gs, m, g, hxxx))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      word(Ck.State.exp(nr, s, e, ls), w => Pc.Passes(nr, n0, d, ls, Nt.State.set(s, i, w), fs, g), w => Pc.Passes(nr, n0, d, ls, Nt.State.set(s, i, w), gs, g), h, +w => hx => passes(nr, n0, d, ls, Nt.State.set(s, i, w), fs, gs, m, g, hx))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      place(Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), q => Ow.In.byte(Ck.State.exp(nr, s, e, ls), b => Ow.In.state(Ck.State.put(nr, s, q, b), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g))), q => Ow.In.byte(Ck.State.exp(nr, s, e, ls), b => Ow.In.state(Ck.State.put(nr, s, q, b), s2 => Pc.Passes(nr, n0, d, ls, s2, gs, g))), h, +q => hx => byte(Ck.State.exp(nr, s, e, ls), b => Ow.In.state(Ck.State.put(nr, s, q, b), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g)), b => Ow.In.state(Ck.State.put(nr, s, q, b), s2 => Pc.Passes(nr, n0, d, ls, s2, gs, g)), hx, +b => hxx => state(Ck.State.put(nr, s, q, b), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g), s2 => Pc.Passes(nr, n0, d, ls, s2, gs, g), hxx, +s2 => hxxx => passes(nr, n0, d, ls, s2, fs, gs, m, g, hxxx))))
    case +n0 Nt.Ins.grow{+e, +d}:
      num(Ck.State.exp(nr, s, e, ls), k0 => Ow.In.made(Nt.State.grow(s, k0), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), k0 => Ow.In.made(Nt.State.grow(s, k0), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs, g)), h, +k0 => hx => made(Nt.State.grow(s, k0), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs, g), hx, +w => +s2 => hxx => passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m, g, hxx)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      num(Ck.State.exp(nr, s, e, ls), k0 => Ow.In.made(Nt.State.flat.grow(s, k0), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), k0 => Ow.In.made(Nt.State.flat.grow(s, k0), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs, g)), h, +k0 => hx => made(Nt.State.flat.grow(s, k0), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs, g), hx, +w => +s2 => hxx => passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m, g, hxx)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), w => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, gs, g), h, +w => hx => passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, gs, m, g, hx))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      word(Ck.State.exp(nr, s, e, ls), w => Ow.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g)), w => Ow.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Pc.Passes(nr, n0, d, ls, s2, gs, g)), h, +w => hx => state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g), s2 => Pc.Passes(nr, n0, d, ls, s2, gs, g), hx, +s2 => hxx => passes(nr, n0, d, ls, s2, fs, gs, m, g, hxx)))
    case 0n Nt.Ins.call{_, _, _}:
      h
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      words(Ck.State.exps(nr, s, es, ls), +ws => Ow.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Ow.In.then(Rn.Called(nr, f, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), +ws => Ow.In.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Ow.In.then(Rn.Called(nr, f, p, b, ws, s, gs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs, g))), h, +ws => hx => code(Nt.Fun.find(fs, Nt.Fn.rt{f}), Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => Ow.In.then(Rn.Called(nr, f, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), +b => Ow.In.then(Rn.Called(nr, f, p, b, ws, s, gs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs, g)), Mr.finds(fs, gs, m, Nt.Fn.rt{f}), hx, +b => l => then(Rn.Called(nr, f, p, b, ws, s, fs), Rn.Called(nr, f, p, b, ws, s, gs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs, g), Rn.called(nr, f, p, b, ws, s, fs, gs, m, +ws2 => +s0 => Rn.ins(nr, p, b, ws2, s0, fs, gs, m)), l, +w => +s2 => k => passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m, g, k))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Pc.Passes(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty, w => Pc.Passes(nr, 0n, d, Nt.Wds.snoc(ls, w), s, gs, g), u => Empty, h, +w => k => passes(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, gs, m, g, k), k => k)
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Ow.In.words(Ck.State.exps(nr, s, es, ls), +ws => Ow.In.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ow.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), w => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, gs, g), u => Ow.In.words(Ck.State.exps(nr, s, es, ls), +ws => Ow.In.code(Nt.Fun.code(Ck.Plain.find(nr, gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ow.In.need(Ck.Ins.run(nr, p, b, ws, s, gs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs, g)))), h, +w => k => passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, gs, m, g, k), j => words(Ck.State.exps(nr, s, es, ls), +ws => Ow.In.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ow.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), +ws => Ow.In.code(Nt.Fun.code(Ck.Plain.find(nr, gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ow.In.need(Ck.Ins.run(nr, p, b, ws, s, gs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs, g))), j, +ws => jx => code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), Ck.Plain.find(nr, gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), b => Ow.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), b => Ow.In.need(Ck.Ins.run(nr, p, b, ws, s, gs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs, g)), Rn.finds(nr, fs, gs, m, Nt.Fn.rt{f}), jx, +b => l => need(Ck.Ins.run(nr, p, b, ws, s, fs), Ck.Ins.run(nr, p, b, ws, s, gs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs, g), Rn.ins(nr, p, b, ws, s, fs, gs, m), l, +w => +s2 => k => passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m, g, k)))))
    case 0n Nt.Ins.jump{_, _}:
      h
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      words(Ck.State.exps(nr, s, es, ls), ws => Pc.Enter(nr, p, f, ws, s, fs, g, b => Pc.Passes(nr, p, b, ws, s, fs, g)), ws => Pc.Enter(nr, p, f, ws, s, gs, g, b => Pc.Passes(nr, p, b, ws, s, gs, g)), h, +ws => hx => enter(nr, p, f, ws, s, fs, gs, m, g, b => Pc.Passes(nr, p, b, ws, s, fs, g), b => Pc.Passes(nr, p, b, ws, s, gs, g), hx, +b => k => passes(nr, p, b, ws, s, fs, gs, m, g, k)))
    case 0n Nt.Ins.goto{_, _}:
      h
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      words(Ck.State.exps(nr, s, es, ls), +ws => Ow.In.word(Ck.State.exp(nr, s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => Ow.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, fs, g, b => Pc.Passes(nr, p, b, ws, s, fs, g)))>), +ws => Ow.In.word(Ck.State.exp(nr, s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => Ow.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, gs, g, b => Pc.Passes(nr, p, b, ws, s, gs, g)))>), h, +ws => hx => word(Ck.State.exp(nr, s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => Ow.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, fs, g, b => Pc.Passes(nr, p, b, ws, s, fs, g)))>, x => Sigma<&2, &2, Nt.Fn, f => Ow.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, gs, g, b => Pc.Passes(nr, p, b, ws, s, gs, g)))>, hx, +x => hxx => named(nr, p, x, ws, s, fs, gs, m, g, b => Pc.Passes(nr, p, b, ws, s, fs, g), b => Pc.Passes(nr, p, b, ws, s, gs, g), hxx, +b => k => passes(nr, p, b, ws, s, fs, gs, m, g, k))))
    case 0n Nt.Ins.ret{_}:
      h
    case 0n Nt.Ins.trap{}:
      h
    case 1n+_ Nt.Ins.ret{_}:
      h
    case 1n+_ Nt.Ins.trap{}:
      h
