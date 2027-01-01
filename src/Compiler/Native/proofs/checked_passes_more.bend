# The way to a function, with a rule that allows more
# ===================================================
#
# As FACT ins of ./checked_more.bend, for Passes of ./checked_passes.bend: a run that keeps the rule o and comes to a function keeps o2, which allows more, and comes there too. LEMMA passes

import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt
import ./checked.bend as Ck
import ./checked_more.bend as Cm
import ./passes.bend as Ow
import ./checked_passes.bend as Pc

def Ws() -> Data:
  List<&2, Nt.Wd>

def Fs() -> Data:
  List<&2, Nt.Fun>

# The parts of a way
# ------------------

def same(-A: Data, +w: Maybe<&2, A>, +v: Maybe<&2, A>, +x: A, u: Cm.Un(A, w, v), +e: {w == Some{x} : Maybe<&2, A>}) -> {v == Some{x} : Maybe<&2, A>}:
  match u:
    case Inl{+n}:
      K.none.some(A, {v == Some{x} : Maybe<&2, A>}, x, (%n : {_ == Some{x} : Maybe<&2, A>}; e))
    case Inr{+n}:
      %n : {_ == Some{x} : Maybe<&2, A>}
      e

def word(w: Maybe<&2, Nt.Wd>, +v: Maybe<&2, Nt.Wd>, u: Cm.Un(Nt.Wd, w, v), -f: Nt.Wd -> Data, -g: Nt.Wd -> Data, h: Ow.In.word(w, f), next: @+x: Nt.Wd -> f(x) -> g(x)) -> Ow.In.word(v, g):
  match w u h:
    case Some{+x} +u h:
      %Equal.sym(Maybe<&2, Nt.Wd>, v, Some{x}, same(Nt.Wd, Some{x}, v, x, u, {==})) : Ow.In.word(_, g)
      next(x)(h)
    case None{} _ h:
      Empty.absurd(Ow.In.word(v, g), h)

def words(w: Maybe<&2, List<&2, Nt.Wd>>, +v: Maybe<&2, List<&2, Nt.Wd>>, u: Cm.Un(List<&2, Nt.Wd>, w, v), -f: List<&2, Nt.Wd> -> Data, -g: List<&2, Nt.Wd> -> Data, h: Ow.In.words(w, f), next: @+x: List<&2, Nt.Wd> -> f(x) -> g(x)) -> Ow.In.words(v, g):
  match w u h:
    case Some{+x} +u h:
      %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, v, Some{x}, same(List<&2, Nt.Wd>, Some{x}, v, x, u, {==})) : Ow.In.words(_, g)
      next(x)(h)
    case None{} _ h:
      Empty.absurd(Ow.In.words(v, g), h)

def state(w: Maybe<&2, Nt.State>, +v: Maybe<&2, Nt.State>, u: Cm.Un(Nt.State, w, v), -f: Nt.State -> Data, -g: Nt.State -> Data, h: Ow.In.state(w, f), next: @+x: Nt.State -> f(x) -> g(x)) -> Ow.In.state(v, g):
  match w u h:
    case Some{+x} +u h:
      %Equal.sym(Maybe<&2, Nt.State>, v, Some{x}, same(Nt.State, Some{x}, v, x, u, {==})) : Ow.In.state(_, g)
      next(x)(h)
    case None{} _ h:
      Empty.absurd(Ow.In.state(v, g), h)

def place(w: Maybe<&2, Nt.Place>, +v: Maybe<&2, Nt.Place>, u: Cm.Un(Nt.Place, w, v), -f: Nt.Place -> Data, -g: Nt.Place -> Data, h: Ow.In.place(w, f), next: @+x: Nt.Place -> f(x) -> g(x)) -> Ow.In.place(v, g):
  match w u h:
    case Some{+x} +u h:
      %Equal.sym(Maybe<&2, Nt.Place>, v, Some{x}, same(Nt.Place, Some{x}, v, x, u, {==})) : Ow.In.place(_, g)
      next(x)(h)
    case None{} _ h:
      Empty.absurd(Ow.In.place(v, g), h)

def adr(w: Maybe<&2, Nat>, +v: Maybe<&2, Nat>, u: Cm.Un(Nat, w, v), -f: Nat -> Data, -g: Nat -> Data, h: Ow.In.adr(w, f), next: @+x: Nat -> f(x) -> g(x)) -> Ow.In.adr(v, g):
  match w u h:
    case Some{+x} +u h:
      %Equal.sym(Maybe<&2, Nat>, v, Some{x}, same(Nat, Some{x}, v, x, u, {==})) : Ow.In.adr(_, g)
      next(x)(h)
    case None{} _ h:
      Empty.absurd(Ow.In.adr(v, g), h)

def code(w: Maybe<&2, Nt.Ins>, +v: Maybe<&2, Nt.Ins>, u: Cm.Un(Nt.Ins, w, v), -f: Nt.Ins -> Data, -g: Nt.Ins -> Data, h: Ow.In.code(w, f), next: @+x: Nt.Ins -> f(x) -> g(x)) -> Ow.In.code(v, g):
  match w u h:
    case Some{+x} +u h:
      %Equal.sym(Maybe<&2, Nt.Ins>, v, Some{x}, same(Nt.Ins, Some{x}, v, x, u, {==})) : Ow.In.code(_, g)
      next(x)(h)
    case None{} _ h:
      Empty.absurd(Ow.In.code(v, g), h)

def is.made(r: Nt.Made) -> Bool:
  match r:
    case Nt.Made{_, _}:
      False{}
    case Nt.Made.wrong{}:
      True{}

def made(r: Nt.Made, +q: Nt.Made, u: Cm.Mub(r, q), -f: Nt.Wd -> Nt.State -> Data, -g: Nt.Wd -> Nt.State -> Data, h: Ow.In.made(r, f), next: @+x: Nt.Wd -> @+s: Nt.State -> f(x)(s) -> g(x)(s)) -> Ow.In.made(q, g):
  match r u h:
    case Nt.Made{+w, +s} Inl{+e} h:
      K.ff(Ow.In.made(q, g), Equal.trans(Bool, False{}, is.made(Nt.Made.wrong{}), True{}, Equal.cong(Nt.Made, Bool, is.made, Nt.Made{w, s}, Nt.Made.wrong{}, e), {==}))
    case Nt.Made{+w, +s} Inr{+e} h:
      %e : Ow.In.made(_, g)
      next(w)(s)(h)
    case Nt.Made.wrong{} _ h:
      Empty.absurd(Ow.In.made(q, g), h)

def byte(+w: Maybe<&2, Nt.Wd>, +v: Maybe<&2, Nt.Wd>, u: Cm.Un(Nt.Wd, w, v), -f: Word(8n) -> Data, -g: Word(8n) -> Data, h: Ow.In.byte(w, f), next: @+x: Word(8n) -> f(x) -> g(x)) -> Ow.In.byte(v, g):
  (+b, (+a, i)) = h
  (b, (same(Nt.Wd, w, v, Nt.Wd.word{8n, b}, u, a), next(b)(i)))

def num(+w: Maybe<&2, Nt.Wd>, +v: Maybe<&2, Nt.Wd>, u: Cm.Un(Nt.Wd, w, v), -f: Nat -> Data, -g: Nat -> Data, h: Ow.In.num(w, f), next: @+x: Nat -> f(x) -> g(x)) -> Ow.In.num(v, g):
  (+b, (+a, i)) = h
  (b, (same(Nt.Wd, w, v, Nt.Wd.num{b}, u, a), next(b)(i)))

def test(b: Maybe<&2, Bool>, +c: Maybe<&2, Bool>, u: Cm.Un(Bool, b, c), -f: Unit -> Data, -g: Unit -> Data, -f2: Unit -> Data, -g2: Unit -> Data, h: Ow.In.if(b, f, g), k: f(Unit{}) -> f2(Unit{}), l: g(Unit{}) -> g2(Unit{})) -> Ow.In.if(c, f2, g2):
  match b u h:
    case Some{True{}} +u h:
      %Equal.sym(Maybe<&2, Bool>, c, Some{True{}}, same(Bool, Some{True{}}, c, True{}, u, {==})) : Ow.In.if(_, f2, g2)
      k(h)
    case Some{False{}} +u h:
      %Equal.sym(Maybe<&2, Bool>, c, Some{False{}}, same(Bool, Some{False{}}, c, False{}, u, {==})) : Ow.In.if(_, f2, g2)
      l(h)
    case None{} _ h:
      Empty.absurd(Ow.In.if(c, f2, g2), h)

def fix(b: Maybe<&2, Bool>, +c: Maybe<&2, Bool>, u: Cm.Un(Bool, b, c), +w: Maybe<&2, Nt.Wd>, +v: Maybe<&2, Nt.Wd>, +uw: Cm.Un(Nt.Wd, w, v), -f: Nt.Wd -> Data, -g: Unit -> Data, -f2: Nt.Wd -> Data, -g2: Unit -> Data, h: Ow.In.fix(b, w, f, g), k: @+x: Nt.Wd -> f(x) -> f2(x), l: g(Unit{}) -> g2(Unit{})) -> Ow.In.fix(c, v, f2, g2):
  match b u h:
    case Some{True{}} +u h:
      %Equal.sym(Maybe<&2, Bool>, c, Some{True{}}, same(Bool, Some{True{}}, c, True{}, u, {==})) : Ow.In.fix(_, v, f2, g2)
      word(w, v, uw, f, f2, h, k)
    case Some{False{}} +u h:
      %Equal.sym(Maybe<&2, Bool>, c, Some{False{}}, same(Bool, Some{False{}}, c, False{}, u, {==})) : Ow.In.fix(_, v, f2, g2)
      l(h)
    case None{} _ h:
      Empty.absurd(Ow.In.fix(c, v, f2, g2), h)

def ret.same(+w: Nt.Wd, +s: Nt.State, +q: Nt.Res, u: Cm.Sub(Nt.Res.ret{w, s}, q)) -> {Nt.Res.ret{w, s} == q : Nt.Res}:
  match u:
    case Inl{e}:
      K.ff({Nt.Res.ret{w, s} == q : Nt.Res}, e)
    case Inr{e}:
      e

# two runs where the first does not go wrong
def then(r: Nt.Res, +q: Nt.Res, e: Cm.Sub(r, q), -f: Nt.Wd -> Nt.State -> Data, -g: Nt.Wd -> Nt.State -> Data, h: Ow.In.then(r, f), next: @+x: Nt.Wd -> @+s: Nt.State -> f(x)(s) -> g(x)(s)) -> Ow.In.then(q, g):
  match r e h:
    case Nt.Res.ret{+w, +s} e h:
      %ret.same(w, s, q, e) : Ow.In.then(_, g)
      next(w)(s)(h)
    case Nt.Res.trap{} _ h:
      Empty.absurd(Ow.In.then(q, g), h)
    case Nt.Res.wrong{} _ h:
      Empty.absurd(Ow.In.then(q, g), h)
    case Nt.Res.more{} _ h:
      Empty.absurd(Ow.In.then(q, g), h)

def need(+r: Nt.Res, +q: Nt.Res, e: Cm.Sub(r, q), -f: Nt.Wd -> Nt.State -> Data, -g: Nt.Wd -> Nt.State -> Data, h: Ow.In.need(r, f), next: @+x: Nt.Wd -> @+s: Nt.State -> f(x)(s) -> g(x)(s)) -> Ow.In.need(q, g):
  (+w, (+s, (+a, (b, i)))) = h
  (w, (s, (Equal.sym(Nt.Res, Nt.Res.ret{w, s}, q, ret.same(w, s, q, (%a : Cm.Sub(_, q); e))), (b, next(w)(s)(i)))))

def enter.pick(b: Bool, -A: Data, -B: Data, -C: Data, h: Ow.Pick(b, A, B), next: B -> C) -> Ow.Pick(b, A, C):
  match b:
    case True{}:
      h
    case False{}:
      next(h)

def enter(+o: Ck.Rule, +o2: Ck.Rule, +mo: Cm.More(o, o2), +p: Nat, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +fs: Fs(), +g: Ow.Stop, -A: Nt.Ins -> Data, -B: Nt.Ins -> Data, h: Pc.Enter(o, p, f, ws, s, fs, g, A), next: @+c: Nt.Ins -> A(c) -> B(c)) -> Pc.Enter(o2, p, f, ws, s, fs, g, B):
  (+c, (+e, (+b, i))) = h
  (c, (same(Nt.Ins, Nt.Fun.code(Ck.Plain.find(o, fs, f), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Ck.Plain.find(o2, fs, f), List.length(&2, Nt.Wd, ws)), c, Cm.s.code(o, o2, mo, fs, f, List.length(&2, Nt.Wd, ws)), e), (b, enter.pick(b, {Ow.Stop{p, f, ws, s} == g : Ow.Stop}, A(c), B(c), i, next(c)))))

def named(+o: Ck.Rule, +o2: Ck.Rule, +mo: Cm.More(o, o2), +p: Nat, +x: Nt.Wd, +ws: Ws(), +s: Nt.State, +fs: Fs(), +g: Ow.Stop, -A: Nt.Ins -> Data, -B: Nt.Ins -> Data, h: Sigma<&2, &2, Nt.Fn, f => Ow.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(o, p, f, ws, s, fs, g, A))>, next: @+c: Nt.Ins -> A(c) -> B(c)) -> Sigma<&2, &2, Nt.Fn, f => Ow.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(o2, p, f, ws, s, fs, g, B))>:
  (+f, (e, i)) = h
  (f, (e, enter(o, o2, mo, p, f, ws, s, fs, g, A, B, i, next)))

# The way
# -------

# LEMMA
def passes(+o: Ck.Rule, +o2: Ck.Rule, +mo: Cm.More(o, o2), n: Nat, c: Nt.Ins, +ls: Ws(), +s: Nt.State, +fs: Fs(), +g: Ow.Stop, h: Pc.Passes(o, n, c, ls, s, fs, g)) -> Pc.Passes(o2, n, c, ls, s, fs, g):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), Cm.s.exp(o, o2, mo, s, e, ls), w => Pc.Passes(o, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), w => Pc.Passes(o2, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), h, +w => hx => passes(o, o2, mo, n0, d, Nt.Wds.snoc(ls, w), s, fs, g, hx))
    case +n0 Nt.Ins.if{+t, +x, +y, +a, +b}:
      test(Ck.State.test(o, s, t, x, y, ls), Ck.State.test(o2, s, t, x, y, ls), Cm.s.test(o, o2, mo, s, t, x, y, ls), u => Pc.Passes(o, n0, a, ls, s, fs, g), u => Pc.Passes(o, n0, b, ls, s, fs, g), u => Pc.Passes(o2, n0, a, ls, s, fs, g), u => Pc.Passes(o2, n0, b, ls, s, fs, g), h, k => passes(o, o2, mo, n0, a, ls, s, fs, g, k), k => passes(o, o2, mo, n0, b, ls, s, fs, g, k))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      words(Ck.State.exps(o, s, es, ls), Ck.State.exps(o2, s, es, ls), Cm.s.exps(o, o2, mo, s, es, ls), +ws => Ow.In.made(Ck.State.cell(o, s, t, ws), w => s2 => Pc.Passes(o, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), +ws => Ow.In.made(Ck.State.cell(o2, s, t, ws), w => s2 => Pc.Passes(o2, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), h, +ws => hx => made(Ck.State.cell(o, s, t, ws), Ck.State.cell(o2, s, t, ws), Cm.s.cell(o, o2, mo, s, t, ws), w => s2 => Pc.Passes(o, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(o2, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), hx, +w => +s2 => hxx => passes(o, o2, mo, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, hxx)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      adr(Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), Nt.Wd.plus(Ck.State.exp(o2, s, a, ls), i), Cm.s.adr(o, o2, mo, s, a, ls, i), b => Ow.In.word(Ck.State.exp(o, s, e, ls), w => Ow.In.state(Ck.State.store(o, s, b, w), s2 => Pc.Passes(o, n0, d, ls, s2, fs, g))), b => Ow.In.word(Ck.State.exp(o2, s, e, ls), w => Ow.In.state(Ck.State.store(o2, s, b, w), s2 => Pc.Passes(o2, n0, d, ls, s2, fs, g))), h, +b => hx => word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), Cm.s.exp(o, o2, mo, s, e, ls), w => Ow.In.state(Ck.State.store(o, s, b, w), s2 => Pc.Passes(o, n0, d, ls, s2, fs, g)), w => Ow.In.state(Ck.State.store(o2, s, b, w), s2 => Pc.Passes(o2, n0, d, ls, s2, fs, g)), hx, +w => hxx => state(Ck.State.store(o, s, b, w), Ck.State.store(o2, s, b, w), Cm.s.store(o, o2, mo, s, b, w), s2 => Pc.Passes(o, n0, d, ls, s2, fs, g), s2 => Pc.Passes(o2, n0, d, ls, s2, fs, g), hxx, +s2 => hxxx => passes(o, o2, mo, n0, d, ls, s2, fs, g, hxxx))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), Cm.s.exp(o, o2, mo, s, e, ls), w => Pc.Passes(o, n0, d, ls, Nt.State.set(s, i, w), fs, g), w => Pc.Passes(o2, n0, d, ls, Nt.State.set(s, i, w), fs, g), h, +w => hx => passes(o, o2, mo, n0, d, ls, Nt.State.set(s, i, w), fs, g, hx))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      place(Nt.Wd.place(Ck.State.exp(o, s, a, ls), Ck.State.exp(o, s, x, ls)), Nt.Wd.place(Ck.State.exp(o2, s, a, ls), Ck.State.exp(o2, s, x, ls)), Cm.place.un(Ck.State.exp(o, s, a, ls), Ck.State.exp(o2, s, a, ls), Ck.State.exp(o, s, x, ls), Ck.State.exp(o2, s, x, ls), Cm.s.exp(o, o2, mo, s, a, ls), Cm.s.exp(o, o2, mo, s, x, ls)), q => Ow.In.byte(Ck.State.exp(o, s, e, ls), b => Ow.In.state(Ck.State.put(o, s, q, b), s2 => Pc.Passes(o, n0, d, ls, s2, fs, g))), q => Ow.In.byte(Ck.State.exp(o2, s, e, ls), b => Ow.In.state(Ck.State.put(o2, s, q, b), s2 => Pc.Passes(o2, n0, d, ls, s2, fs, g))), h, +q => hx => byte(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), Cm.s.exp(o, o2, mo, s, e, ls), b => Ow.In.state(Ck.State.put(o, s, q, b), s2 => Pc.Passes(o, n0, d, ls, s2, fs, g)), b => Ow.In.state(Ck.State.put(o2, s, q, b), s2 => Pc.Passes(o2, n0, d, ls, s2, fs, g)), hx, +b => hxx => state(Ck.State.put(o, s, q, b), Ck.State.put(o2, s, q, b), Cm.s.put(o, o2, mo, s, q, b), s2 => Pc.Passes(o, n0, d, ls, s2, fs, g), s2 => Pc.Passes(o2, n0, d, ls, s2, fs, g), hxx, +s2 => hxxx => passes(o, o2, mo, n0, d, ls, s2, fs, g, hxxx))))
    case +n0 Nt.Ins.grow{+e, +d}:
      num(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), Cm.s.exp(o, o2, mo, s, e, ls), k0 => Ow.In.made(Nt.State.grow(s, k0), w => s2 => Pc.Passes(o, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), k0 => Ow.In.made(Nt.State.grow(s, k0), w => s2 => Pc.Passes(o2, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), h, +k0 => hx => made(Nt.State.grow(s, k0), Nt.State.grow(s, k0), Inr{{==}}, w => s2 => Pc.Passes(o, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(o2, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), hx, +w => +s2 => hxx => passes(o, o2, mo, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, hxx)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      num(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), Cm.s.exp(o, o2, mo, s, e, ls), k0 => Ow.In.made(Nt.State.flat.grow(s, k0), w => s2 => Pc.Passes(o, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), k0 => Ow.In.made(Nt.State.flat.grow(s, k0), w => s2 => Pc.Passes(o2, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), h, +k0 => hx => made(Nt.State.flat.grow(s, k0), Nt.State.flat.grow(s, k0), Inr{{==}}, w => s2 => Pc.Passes(o, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(o2, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), hx, +w => +s2 => hxx => passes(o, o2, mo, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, hxx)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o2, s, e, ls)), Cm.s.flat(o, o2, mo, s, e, ls), w => Pc.Passes(o, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), w => Pc.Passes(o2, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), h, +w => hx => passes(o, o2, mo, n0, d, Nt.Wds.snoc(ls, w), s, fs, g, hx))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      word(Ck.State.exp(o, s, e, ls), Ck.State.exp(o2, s, e, ls), Cm.s.exp(o, o2, mo, s, e, ls), w => Ow.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), s2 => Pc.Passes(o, n0, d, ls, s2, fs, g)), w => Ow.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o2, s, a, ls), w), s), s2 => Pc.Passes(o2, n0, d, ls, s2, fs, g)), h, +w => hx => state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o2, s, a, ls), w), s), Cm.s.set(o, o2, mo, s, a, ls, w), s2 => Pc.Passes(o, n0, d, ls, s2, fs, g), s2 => Pc.Passes(o2, n0, d, ls, s2, fs, g), hx, +s2 => hxx => passes(o, o2, mo, n0, d, ls, s2, fs, g, hxx)))
    case 0n Nt.Ins.call{_, _, _}:
      h
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      words(Ck.State.exps(o, s, es, ls), Ck.State.exps(o2, s, es, ls), Cm.s.exps(o, o2, mo, s, es, ls), +ws => Ow.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Ow.In.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), +ws => Ow.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Ow.In.then(Ck.Call.run(o2, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o2, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(o2, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), h, +ws => hx => code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Inr{{==}}, +b => Ow.In.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), +b => Ow.In.then(Ck.Call.run(o2, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o2, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(o2, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), hx, +b => l => then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), Ck.Call.run(o2, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o2, p, b, ws2, s0, fs)), Cm.call(o, o2, mo, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs), +ws2 => +s0 => Ck.Ins.run(o2, p, b, ws2, s0, fs), +ws2 => +s0 => Cm.ins(o, o2, mo, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(o2, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), l, +w => +s2 => k => passes(o, o2, mo, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, k))))
    case 0n Nt.Ins.fix{+t, +x, +y, +a, +f, +es, +d}:
      fix(Ck.State.test(o, s, t, x, y, ls), Ck.State.test(o2, s, t, x, y, ls), Cm.s.test(o, o2, mo, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), Ck.State.exp(o2, s, a, ls), Cm.s.exp(o, o2, mo, s, a, ls), w => Pc.Passes(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty, w => Pc.Passes(o2, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty, h, +w => k => passes(o, o2, mo, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k => k)
    case 1n+(+p) Nt.Ins.fix{+t, +x, +y, +a, +f, +es, +d}:
      fix(Ck.State.test(o, s, t, x, y, ls), Ck.State.test(o2, s, t, x, y, ls), Cm.s.test(o, o2, mo, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), Ck.State.exp(o2, s, a, ls), Cm.s.exp(o, o2, mo, s, a, ls), w => Pc.Passes(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Ow.In.words(Ck.State.exps(o, s, es, ls), +ws => Ow.In.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ow.In.need(Ck.Ins.run(o, p, b, ws, s, fs), w => s2 => Pc.Passes(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), w => Pc.Passes(o2, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Ow.In.words(Ck.State.exps(o2, s, es, ls), +ws => Ow.In.code(Nt.Fun.code(Ck.Plain.find(o2, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ow.In.need(Ck.Ins.run(o2, p, b, ws, s, fs), w => s2 => Pc.Passes(o2, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), h, +w => k => passes(o, o2, mo, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g, k), j => words(Ck.State.exps(o, s, es, ls), Ck.State.exps(o2, s, es, ls), Cm.s.exps(o, o2, mo, s, es, ls), +ws => Ow.In.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ow.In.need(Ck.Ins.run(o, p, b, ws, s, fs), w => s2 => Pc.Passes(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), +ws => Ow.In.code(Nt.Fun.code(Ck.Plain.find(o2, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ow.In.need(Ck.Ins.run(o2, p, b, ws, s, fs), w => s2 => Pc.Passes(o2, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), j, +ws => jx => code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Ck.Plain.find(o2, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Cm.s.code(o, o2, mo, fs, Nt.Fn.rt{f}, List.length(&2, Nt.Wd, ws)), b => Ow.In.need(Ck.Ins.run(o, p, b, ws, s, fs), w => s2 => Pc.Passes(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), b => Ow.In.need(Ck.Ins.run(o2, p, b, ws, s, fs), w => s2 => Pc.Passes(o2, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), jx, +b => l => need(Ck.Ins.run(o, p, b, ws, s, fs), Ck.Ins.run(o2, p, b, ws, s, fs), Cm.ins(o, o2, mo, p, b, ws, s, fs), w => s2 => Pc.Passes(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(o2, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), l, +w => +s2 => k => passes(o, o2, mo, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, k)))))
    case 0n Nt.Ins.jump{_, _}:
      h
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      words(Ck.State.exps(o, s, es, ls), Ck.State.exps(o2, s, es, ls), Cm.s.exps(o, o2, mo, s, es, ls), +ws => Pc.Enter(o, p, f, ws, s, fs, g, b => Pc.Passes(o, p, b, ws, s, fs, g)), +ws => Pc.Enter(o2, p, f, ws, s, fs, g, b => Pc.Passes(o2, p, b, ws, s, fs, g)), h, +ws => hx => enter(o, o2, mo, p, f, ws, s, fs, g, b => Pc.Passes(o, p, b, ws, s, fs, g), b => Pc.Passes(o2, p, b, ws, s, fs, g), hx, +b => k => passes(o, o2, mo, p, b, ws, s, fs, g, k)))
    case 0n Nt.Ins.goto{_, _}:
      h
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      words(Ck.State.exps(o, s, es, ls), Ck.State.exps(o2, s, es, ls), Cm.s.exps(o, o2, mo, s, es, ls), +ws => Ow.In.word(Ck.State.exp(o, s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => Ow.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(o, p, f, ws, s, fs, g, b => Pc.Passes(o, p, b, ws, s, fs, g)))>), +ws => Ow.In.word(Ck.State.exp(o2, s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => Ow.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(o2, p, f, ws, s, fs, g, b => Pc.Passes(o2, p, b, ws, s, fs, g)))>), h, +ws => hx => word(Ck.State.exp(o, s, i, ls), Ck.State.exp(o2, s, i, ls), Cm.s.exp(o, o2, mo, s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => Ow.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(o, p, f, ws, s, fs, g, b => Pc.Passes(o, p, b, ws, s, fs, g)))>, x => Sigma<&2, &2, Nt.Fn, f => Ow.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(o2, p, f, ws, s, fs, g, b => Pc.Passes(o2, p, b, ws, s, fs, g)))>, hx, +x => hxx => named(o, o2, mo, p, x, ws, s, fs, g, b => Pc.Passes(o, p, b, ws, s, fs, g), b => Pc.Passes(o2, p, b, ws, s, fs, g), hxx, +b => k => passes(o, o2, mo, p, b, ws, s, fs, g, k))))
    case 0n Nt.Ins.ret{_}:
      h
    case 0n Nt.Ins.trap{}:
      h
    case 1n+_ Nt.Ins.ret{_}:
      h
    case 1n+_ Nt.Ins.trap{}:
      h
