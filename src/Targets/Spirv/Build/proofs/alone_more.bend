# A program with more functions
# =============================
#
# The linked program has the functions that many lanes need besides those of Select (Parts.both of lanes_program.bend). No code of Select calls them: where a run with the functions of Select does not go wrong, the run with all functions is the same.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/proofs/same.bend as Sm
import ../../../../Compiler/Native/proofs/view.bend as Nv

def Fns() -> Data:
  List<&2, Nt.Fun>

def Ws() -> Data:
  List<&2, Nt.Wd>

# a goes wrong, or b is the same
def Rel(a: Nt.Res, +b: Nt.Res) -> Data:
  match a:
    case Nt.Res.ret{+w, +s}:
      {Nt.Res.ret{w, s} == b : Nt.Res}
    case Nt.Res.trap{}:
      {Nt.Res.trap{} == b : Nt.Res}
    case Nt.Res.wrong{}:
      Unit
    case Nt.Res.more{}:
      {Nt.Res.more{} == b : Nt.Res}

def both(a: Nt.Res, +b: Nt.Res, h: Rel(a, b), -G: @-x: Nt.Res -> @-y: Nt.Res -> Data, no: @-y: Nt.Res -> G(Nt.Res.wrong{}, y), yes: @x: Nt.Res -> G(x, x)) -> G(a, b):
  match a h:
    case Nt.Res.ret{+w, +s} e:
      %e : G(Nt.Res.ret{w, s}, _)
      yes(Nt.Res.ret{w, s})
    case Nt.Res.trap{} e:
      %e : G(Nt.Res.trap{}, _)
      yes(Nt.Res.trap{})
    case Nt.Res.wrong{} _:
      no(b)
    case Nt.Res.more{} e:
      %e : G(Nt.Res.more{}, _)
      yes(Nt.Res.more{})

# gs finds each function of fs
def More(fs: Fns(), +gs: Fns()) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{Nt.Fun{+f, +n, +c}, rest}:
      Gc.And({Nt.Fun.find(gs, f) == Some{Nt.Fun{f, n, c}} : Maybe<&2, Nt.Fun>}, More(rest, gs))

def Finds(+a: Maybe<&2, Nt.Fun>, +b: Maybe<&2, Nt.Fun>) -> Data:
  Gc.Alt({a == None{} : Maybe<&2, Nt.Fun>}, {a == b : Maybe<&2, Nt.Fun>})

def finds.if(b: Bool, +d: Nt.Fun, +rest: Fns(), +f: Nt.Fn, +q: Maybe<&2, Nt.Fun>, yes: {b == True{} : Bool} -> {Some{d} == q : Maybe<&2, Nt.Fun>}, no: Finds(Nt.Fun.find(rest, f), q)) -> Finds(Nt.Fun.find.if(b, d, _ => Nt.Fun.find(rest, f)), q):
  match b:
    case True{}:
      Inr{yes({==})}
    case False{}:
      no

def finds(fs: Fns(), +gs: Fns(), m: More(fs, gs), +f: Nt.Fn) -> Finds(Nt.Fun.find(fs, f), Nt.Fun.find(gs, f)):
  match fs m:
    case Nil{} _:
      Inl{{==}}
    case Con{Nt.Fun{+g, +n, +c}, +rest} Tuple{+e, r}:
      finds.if(Nt.Fn.is_eq(g, f), Nt.Fun{g, n, c}, rest, f, Nt.Fun.find(gs, f), h => (%Sm.fn.eq(g, f, h) : {Some{Nt.Fun{g, n, c}} == Nt.Fun.find(gs, _) : Maybe<&2, Nt.Fun>}; Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(gs, g), Some{Nt.Fun{g, n, c}}, e)), finds(rest, gs, r, f))

# The results
# -----------

def word(w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, h: @+x: Nt.Wd -> Rel(f(x), g(x))) -> Rel(Nt.Res.word(w, f), Nt.Res.word(w, g)):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def words(w: Maybe<&2, Ws()>, -f: Ws() -> Nt.Res, -g: Ws() -> Nt.Res, h: @+x: Ws() -> Rel(f(x), g(x))) -> Rel(Nt.Res.words(w, f), Nt.Res.words(w, g)):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def state(w: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, h: @+x: Nt.State -> Rel(f(x), g(x))) -> Rel(Nt.Res.state(w, f), Nt.Res.state(w, g)):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def adr(w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, h: @+x: Nat -> Rel(f(x), g(x))) -> Rel(Nt.Res.adr(w, f), Nt.Res.adr(w, g)):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def place(w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, h: @+x: Nt.Place -> Rel(f(x), g(x))) -> Rel(Nt.Res.place(w, f), Nt.Res.place(w, g)):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def code.same(w: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, h: @+x: Nt.Ins -> Rel(f(x), g(x))) -> Rel(Nt.Res.code(w, f), Nt.Res.code(w, g)):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def byte.word(k: Nat, v: Word(k), -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, h: @+x: Word(8n) -> Rel(f(x), g(x))) -> Rel(Nt.Res.byte(Some{Nt.Wd.word{k, v}}, f), Nt.Res.byte(Some{Nt.Wd.word{k, v}}, g)):
  match k v:
    case 8n +b: h(b)
    case 0n _: Unit{}
    case 1n _: Unit{}
    case 2n _: Unit{}
    case 3n _: Unit{}
    case 4n _: Unit{}
    case 5n _: Unit{}
    case 6n _: Unit{}
    case 7n _: Unit{}
    case 9n+_ _: Unit{}

def byte(w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, h: @+x: Word(8n) -> Rel(f(x), g(x))) -> Rel(Nt.Res.byte(w, f), Nt.Res.byte(w, g)):
  match w:
    case None{}:
      Unit{}
    case Some{w0}:
      Nv.wd.at.f(8n, Data, w0, x => Rel(Nt.Res.byte(Some{x}, f), Nt.Res.byte(Some{x}, g)), x => Unit, x => T => T, x => Unit{}, {==}, +k => +v => byte.word(k, v, f, g, h))

def num(w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, h: @+x: Nat -> Rel(f(x), g(x))) -> Rel(Nt.Res.num(w, f), Nt.Res.num(w, g)):
  match w:
    case None{}:
      Unit{}
    case Some{w0}:
      Nv.wd.at.f(Nu.n16(), Data, w0, x => Rel(Nt.Res.num(Some{x}, f), Nt.Res.num(Some{x}, g)), x => Unit, x => T => T, x => Unit{}, {==}, +k => h(k))

def test(b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -f2: Unit -> Nt.Res, -g: Unit -> Nt.Res, -g2: Unit -> Nt.Res, h: Rel(f(Unit{}), f2(Unit{})), k: Rel(g(Unit{}), g2(Unit{}))) -> Rel(Nt.Res.if(b, f, g), Nt.Res.if(b, f2, g2)):
  match b:
    case Some{True{}}:
      h
    case Some{False{}}:
      k
    case None{}:
      Unit{}

def made(r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: @+x: Nt.Wd -> @+s: Nt.State -> Rel(f(x)(s), g(x)(s))) -> Rel(Nt.Res.made(r, f), Nt.Res.made(r, g)):
  match r:
    case Nt.Made{+x, +s}:
      h(x)(s)
    case Nt.Made.wrong{}:
      Unit{}

def fix(b: Maybe<&2, Bool>, +w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -f2: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -g2: Unit -> Nt.Res, h: @+x: Nt.Wd -> Rel(f(x), f2(x)), k: Rel(g(Unit{}), g2(Unit{}))) -> Rel(Nt.Res.fix(b, w, f, g), Nt.Res.fix(b, w, f2, g2)):
  match b:
    case Some{True{}}:
      word(w, f, f2, h)
    case Some{False{}}:
      k
    case None{}:
      Unit{}

def need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: @+x: Nt.Wd -> @+s: Nt.State -> Rel(f(x)(s), g(x)(s))) -> Rel(Nt.Res.need.if(b, w, s, f), Nt.Res.need.if(b, w, s, g)):
  match b:
    case Some{True{}}:
      {==}
    case Some{False{}}:
      h(w)(s)
    case None{}:
      Unit{}

def then.same(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: @+x: Nt.Wd -> @+s: Nt.State -> Rel(f(x)(s), g(x)(s))) -> Rel(Nt.Res.then(r, f), Nt.Res.then(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      h(w)(s)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      {==}

def then(+r: Nt.Res, +q: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, a: Rel(r, q), h: @+x: Nt.Wd -> @+s: Nt.State -> Rel(f(x)(s), g(x)(s))) -> Rel(Nt.Res.then(r, f), Nt.Res.then(q, g)):
  both(r, q, a, x => y => Rel(Nt.Res.then(x, f), Nt.Res.then(y, g)), _ => Unit{}, x => then.same(x, f, g, h))

def need.same(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: @+x: Nt.Wd -> @+s: Nt.State -> Rel(f(x)(s), g(x)(s))) -> Rel(Nt.Res.need(r, f), Nt.Res.need(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, g, h)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      {==}

def need(+r: Nt.Res, +q: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, a: Rel(r, q), h: @+x: Nt.Wd -> @+s: Nt.State -> Rel(f(x)(s), g(x)(s))) -> Rel(Nt.Res.need(r, f), Nt.Res.need(q, g)):
  both(r, q, a, x => y => Rel(Nt.Res.need(x, f), Nt.Res.need(y, g)), _ => Unit{}, x => need.same(x, f, g, h))

# the code that fs finds, and that of gs
def code(+d: Maybe<&2, Nt.Fun>, +e: Maybe<&2, Nt.Fun>, +n: Nat, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, a: Gc.Alt({d == None{} : Maybe<&2, Nt.Fun>}, {d == e : Maybe<&2, Nt.Fun>}), h: @+x: Nt.Ins -> Rel(f(x), g(x))) -> Rel(Nt.Res.code(Nt.Fun.code(d, n), f), Nt.Res.code(Nt.Fun.code(e, n), g)):
  match a:
    case Inl{z}:
      %Equal.sym(Maybe<&2, Nt.Fun>, d, None{}, z) : Rel(Nt.Res.code(Nt.Fun.code(_, n), f), Nt.Res.code(Nt.Fun.code(e, n), g))
      Unit{}
    case Inr{z}:
      %z : Rel(Nt.Res.code(Nt.Fun.code(d, n), f), Nt.Res.code(Nt.Fun.code(_, n), g))
      code.same(Nt.Fun.code(d, n), f, g, h)

def goto.if(b: Bool, +c: Nt.Ins, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, h: @+x: Nt.Ins -> Rel(f(x), g(x))) -> Rel(Nt.Res.goto.if(b, c, f), Nt.Res.goto.if(b, c, g)):
  match b:
    case True{}:
      h(c)
    case False{}:
      {==}

def goto.same(d: Maybe<&2, Nt.Fun>, +n: Nat, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, h: @+x: Nt.Ins -> Rel(f(x), g(x))) -> Rel(Nt.Res.goto(d, n, f), Nt.Res.goto(d, n, g)):
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      goto.if(Nat.is_eq(m, n), c, f, g, h)
    case None{}:
      Unit{}

def goto(+d: Maybe<&2, Nt.Fun>, +e: Maybe<&2, Nt.Fun>, +n: Nat, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, a: Gc.Alt({d == None{} : Maybe<&2, Nt.Fun>}, {d == e : Maybe<&2, Nt.Fun>}), h: @+x: Nt.Ins -> Rel(f(x), g(x))) -> Rel(Nt.Res.goto(d, n, f), Nt.Res.goto(e, n, g)):
  match a:
    case Inl{z}:
      %Equal.sym(Maybe<&2, Nt.Fun>, d, None{}, z) : Rel(Nt.Res.goto(_, n, f), Nt.Res.goto(e, n, g))
      Unit{}
    case Inr{z}:
      %z : Rel(Nt.Res.goto(d, n, f), Nt.Res.goto(_, n, g))
      goto.same(d, n, f, g, h)

def named(f: Maybe<&2, Nt.Fn>, +fs: Fns(), +gs: Fns(), +m: More(fs, gs)) -> Gc.Alt({Nt.Fun.named(fs, f) == None{} : Maybe<&2, Nt.Fun>}, {Nt.Fun.named(fs, f) == Nt.Fun.named(gs, f) : Maybe<&2, Nt.Fun>}):
  match f:
    case Some{+g}:
      finds(fs, gs, m, g)
    case None{}:
      Inl{{==}}

# The code
# --------

# LEMMA ins: with more functions the code gives the same, when it does not go wrong
def ins(n: Nat, c: Nt.Ins, +ls: Ws(), +s: Nt.State, +fs: Fns(), +gs: Fns(), +m: More(fs, gs)) -> Rel(Nt.Ins.run(n, c, ls, s, fs), Nt.Ins.run(n, c, ls, s, gs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => ins(n0, d, Nt.Wds.snoc(ls, w), s, fs, gs, m))
    case +n0 Nt.Ins.if{+o, +x, +y, +h, +e}:
      test(Nt.State.test(s, o, x, y, ls), u => Nt.Ins.run(n0, h, ls, s, fs), u => Nt.Ins.run(n0, h, ls, s, gs), u => Nt.Ins.run(n0, e, ls, s, fs), u => Nt.Ins.run(n0, e, ls, s, gs), ins(n0, h, ls, s, fs, gs, m), ins(n0, e, ls, s, fs, gs, m))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +ws => made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => ins(n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, gs))), +b => word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, gs)), +w => state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => Nt.Ins.run(n0, d, ls, s2, gs), +s2 => ins(n0, d, ls, s2, fs, gs, m))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, i, w), fs), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, i, w), gs), +w => ins(n0, d, ls, Nt.State.set(s, i, w), fs, gs, m))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), p => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, p, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), p => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, p, b), s2 => Nt.Ins.run(n0, d, ls, s2, gs))), +p => byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, p, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), b => Nt.Res.state(Nt.State.put(s, p, b), s2 => Nt.Ins.run(n0, d, ls, s2, gs)), +b => state(Nt.State.put(s, p, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => Nt.Ins.run(n0, d, ls, s2, gs), +s2 => ins(n0, d, ls, s2, fs, gs, m))))
    case +n0 Nt.Ins.grow{+e, +d}:
      num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +k => made(Nt.State.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => ins(n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => ins(n0, d, Nt.Wds.snoc(ls, w), s, fs, gs, m))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, gs)), +w => state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => Nt.Ins.run(n0, d, ls, s2, gs), +s2 => ins(n0, d, ls, s2, fs, gs, m)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +k => made(Nt.State.flat.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => ins(n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))
    case 0n Nt.Ins.call{_, _, _}:
      {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, gs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs))), +ws => code(Nt.Fun.find(fs, Nt.Fn.rt{f}), Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, gs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)), finds(fs, gs, m, Nt.Fn.rt{f}), +b => then(Nt.Ins.run(p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, gs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs), ins(p, b, ws, s, fs, gs, m), +w => +s2 => ins(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d}:
      fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, gs), u => Nt.Res.more{}, u => Nt.Res.more{}, +w => ins(0n, d, Nt.Wds.snoc(ls, w), s, fs, gs, m), {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, gs), u => Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), u => Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, gs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)))), +w => ins(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, gs, m), words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, gs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs))), +ws => code(Nt.Fun.find(fs, Nt.Fn.rt{f}), Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, gs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)), finds(fs, gs, m, Nt.Fn.rt{f}), +b => need(Nt.Ins.run(p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, gs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs), ins(p, b, ws, s, fs, gs, m), +w => +s2 => ins(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))))
    case 0n Nt.Ins.jump{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs)), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, gs)), +ws => code(Nt.Fun.find(fs, f), Nt.Fun.find(gs, f), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs), b => Nt.Ins.run(p, b, ws, s, gs), finds(fs, gs, m, f), +b => ins(p, b, ws, s, fs, gs, m)))
    case 0n Nt.Ins.goto{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      words(Nt.State.exps(s, es, ls), ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs))), ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(gs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, gs))), +ws => word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs)), x => Nt.Res.goto(Nt.Fun.named(gs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, gs)), +x => goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), Nt.Fun.named(gs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs), b => Nt.Ins.run(p, b, ws, s, gs), named(Nt.Wd.fn(x), fs, gs, m), +b => ins(p, b, ws, s, fs, gs, m))))
    case 0n Nt.Ins.ret{+e}:
      word(Nt.State.exp(s, e, ls), w => Nt.Res.ret{w, s}, w => Nt.Res.ret{w, s}, +w => {==})
    case 1n+_ Nt.Ins.ret{+e}:
      word(Nt.State.exp(s, e, ls), w => Nt.Res.ret{w, s}, w => Nt.Res.ret{w, s}, +w => {==})
    case 0n Nt.Ins.trap{}:
      {==}
    case 1n+_ Nt.Ins.trap{}:
      {==}

# The turns
# ---------

def Turns(a: Nt.Turn, +b: Nt.Turn) -> Data:
  match a:
    case Nt.Turn.ask{+a, +t}:
      {Nt.Turn.ask{a, t} == b : Nt.Turn}
    case Nt.Turn.halt{+a}:
      {Nt.Turn.halt{a} == b : Nt.Turn}
    case Nt.Turn.memory{}:
      {Nt.Turn.memory{} == b : Nt.Turn}
    case Nt.Turn.none{}:
      {Nt.Turn.none{} == b : Nt.Turn}
    case Nt.Turn.trap{}:
      {Nt.Turn.trap{} == b : Nt.Turn}
    case Nt.Turn.wrong{}:
      Unit
    case Nt.Turn.more{}:
      {Nt.Turn.more{} == b : Nt.Turn}

def Turns.both(a: Nt.Turn, +b: Nt.Turn, h: Turns(a, b), -G: @-x: Nt.Turn -> @-y: Nt.Turn -> Data, no: @-y: Nt.Turn -> G(Nt.Turn.wrong{}, y), yes: @x: Nt.Turn -> G(x, x)) -> G(a, b):
  match a h:
    case Nt.Turn.ask{+a, +t} e:
      %e : G(Nt.Turn.ask{a, t}, _)
      yes(Nt.Turn.ask{a, t})
    case Nt.Turn.halt{+a} e:
      %e : G(Nt.Turn.halt{a}, _)
      yes(Nt.Turn.halt{a})
    case Nt.Turn.memory{} e:
      %e : G(Nt.Turn.memory{}, _)
      yes(Nt.Turn.memory{})
    case Nt.Turn.none{} e:
      %e : G(Nt.Turn.none{}, _)
      yes(Nt.Turn.none{})
    case Nt.Turn.trap{} e:
      %e : G(Nt.Turn.trap{}, _)
      yes(Nt.Turn.trap{})
    case Nt.Turn.wrong{} _:
      no(b)
    case Nt.Turn.more{} e:
      %e : G(Nt.Turn.more{}, _)
      yes(Nt.Turn.more{})

def turn.yes(a: Nt.Turn) -> Turns(a, a):
  match a:
    case Nt.Turn.ask{+a, +t}:
      {==}
    case Nt.Turn.halt{+a}:
      {==}
    case Nt.Turn.memory{}:
      {==}
    case Nt.Turn.none{}:
      {==}
    case Nt.Turn.trap{}:
      {==}
    case Nt.Turn.wrong{}:
      Unit{}
    case Nt.Turn.more{}:
      {==}

def then.turn.same(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Turn, -g: Nt.Wd -> Nt.State -> Nt.Turn, h: @+x: Nt.Wd -> @+s: Nt.State -> Turns(f(x)(s), g(x)(s))) -> Turns(Nt.Turn.then(r, f), Nt.Turn.then(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      h(w)(s)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      {==}

def then.turn(+r: Nt.Res, +q: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Turn, -g: Nt.Wd -> Nt.State -> Nt.Turn, a: Rel(r, q), h: @+x: Nt.Wd -> @+s: Nt.State -> Turns(f(x)(s), g(x)(s))) -> Turns(Nt.Turn.then(r, f), Nt.Turn.then(q, g)):
  both(r, q, a, x => y => Turns(Nt.Turn.then(x, f), Nt.Turn.then(y, g)), _ => Unit{}, x => then.turn.same(x, f, g, h))

def call(+n: Nat, +u: Nat, +ws: Ws(), +s: Nt.State, +fs: Fns(), +gs: Fns(), +m: More(fs, gs), -f: Nt.Wd -> Nt.State -> Nt.Turn, -g: Nt.Wd -> Nt.State -> Nt.Turn, h: @+x: Nt.Wd -> @+s: Nt.State -> Turns(f(x)(s), g(x)(s))) -> Turns(Nt.Turn.call(n, u, ws, s, fs, f), Nt.Turn.call(n, u, ws, s, gs, g)):
  then.turn(Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), c => Nt.Ins.run(n, c, ws, s, fs)), Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), c => Nt.Ins.run(n, c, ws, s, gs)), f, g,
    code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nt.Fun.find(gs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws), c => Nt.Ins.run(n, c, ws, s, fs), c => Nt.Ins.run(n, c, ws, s, gs), finds(fs, gs, m, Nt.Fn.rt{u}), +c => ins(n, c, ws, s, fs, gs, m)), h)

def state.turn(s: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Turn, -g: Nt.State -> Nt.Turn, h: @+x: Nt.State -> Turns(f(x), g(x))) -> Turns(Nt.Turn.state(s, f), Nt.Turn.state(s, g)):
  match s:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def alloced(w: Nt.Wd, -f: Nat -> Nt.Turn, -g: Nat -> Nt.Turn, h: @+x: Nat -> Turns(f(x), g(x))) -> Turns(Nt.Turn.alloced(w, f), Nt.Turn.alloced(w, g)):
  match w:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      Unit{}
    case Nt.Wd.ctor{+k}:
      Unit{}
    case Nt.Wd.odd{+k}:
      Unit{}
    case Nt.Wd.lab{+k}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{+n}:
      Unit{}
    case Nt.Wd.word{+n, +w}:
      Unit{}
    case Nt.Wd.u32{+w}:
      Unit{}
    case Nt.Wd.fun{+f}:
      Unit{}
    case Nt.Wd.exp{+f}:
      Unit{}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{+n, +f}:
      Unit{}
    case Nt.Wd.fwd{+a}:
      Unit{}
    case Nt.Wd.adr{+a}:
      h(a)
    case Nt.Wd.num{+n}:
      Unit{}
    case Nt.Wd.arr{+a, +s, +k, +u}:
      Unit{}
    case Nt.Wd.flat{+ws, +pages}:
      Unit{}
    case Nt.Wd.slot{+a, +n}:
      Unit{}
    case Nt.Wd.raw{+bs}:
      Unit{}

def sized(b: Bool, -f: Unit -> Nt.Turn, -g: Unit -> Nt.Turn, h: Turns(f(Unit{}), g(Unit{}))) -> Turns(Nt.Turn.sized(b, f), Nt.Turn.sized(b, g)):
  match b:
    case True{}:
      h
    case False{}:
      {==}

def Funs(p: Nt.Program) -> Fns():
  match p:
    case Nt.Program{ps, _, _, _, _}:
      Nt.Parts.funs(ps)

# p2 has the functions of p and maybe more, and the host calls the same two
def Wider(p: Nt.Program, p2: Nt.Program) -> Data:
  match p p2:
    case Nt.Program{ps, +a, +b, _, _} Nt.Program{ps2, +a2, +b2, _, _}:
      Gc.And(More(Nt.Parts.funs(ps), Nt.Parts.funs(ps2)), Gc.And({a == a2 : Nat}, {b == b2 : Nat}))

def turn(+n: Nat, p: Nt.Program, p2: Nt.Program, +i: List<&2, Word(8n)>, +s: Nt.State, h: Wider(p, p2)) -> Turns(Nt.Program.turn(n, p, i, s), Nt.Program.turn(n, p2, i, s)):
  match p p2 h:
    case Nt.Program{+ps, +a, +b, +gg, +pp} Nt.Program{+ps2, +a2, +b2, +gg2, +pp2} Tuple{+m, Tuple{+ea, +eb}}:
      %ea : Turns(Nt.Program.turn(n, Nt.Program{ps, a, b, gg, pp}, i, s), Nt.Program.turn(n, Nt.Program{ps2, _, b2, gg2, pp2}, i, s))
      %eb : Turns(Nt.Program.turn(n, Nt.Program{ps, a, b, gg, pp}, i, s), Nt.Program.turn(n, Nt.Program{ps2, a, _, gg2, pp2}, i, s))
      +fs = Nt.Parts.funs(ps)
      +gs = Nt.Parts.funs(ps2)
      +k = List.length(&2, Word(8n), i)
      sized(Nt.Nat.fits(k), u => Nt.Turn.call(n, a, [Nt.Wd.num{k}], s, fs, w => t => Nt.Turn.alloced(w, +v => Nt.Turn.state(Nt.State.write(t, v, i), t2 => Nt.Turn.call(n, b, [Nt.Wd.adr{v}, Nt.Wd.num{k}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))), u => Nt.Turn.call(n, a, [Nt.Wd.num{k}], s, gs, w => t => Nt.Turn.alloced(w, +v => Nt.Turn.state(Nt.State.write(t, v, i), t2 => Nt.Turn.call(n, b, [Nt.Wd.adr{v}, Nt.Wd.num{k}], t2, gs, st => t3 => Nt.Turn.status(st, t3))))), call(n, a, [Nt.Wd.num{k}], s, fs, gs, m, w => t => Nt.Turn.alloced(w, +v => Nt.Turn.state(Nt.State.write(t, v, i), t2 => Nt.Turn.call(n, b, [Nt.Wd.adr{v}, Nt.Wd.num{k}], t2, fs, st => t3 => Nt.Turn.status(st, t3)))), w => t => Nt.Turn.alloced(w, +v => Nt.Turn.state(Nt.State.write(t, v, i), t2 => Nt.Turn.call(n, b, [Nt.Wd.adr{v}, Nt.Wd.num{k}], t2, gs, st => t3 => Nt.Turn.status(st, t3)))), +w => +t => alloced(w, +v => Nt.Turn.state(Nt.State.write(t, v, i), t2 => Nt.Turn.call(n, b, [Nt.Wd.adr{v}, Nt.Wd.num{k}], t2, fs, st => t3 => Nt.Turn.status(st, t3))), +v => Nt.Turn.state(Nt.State.write(t, v, i), t2 => Nt.Turn.call(n, b, [Nt.Wd.adr{v}, Nt.Wd.num{k}], t2, gs, st => t3 => Nt.Turn.status(st, t3))), +v => state.turn(Nt.State.write(t, v, i), t2 => Nt.Turn.call(n, b, [Nt.Wd.adr{v}, Nt.Wd.num{k}], t2, fs, st => t3 => Nt.Turn.status(st, t3)), t2 => Nt.Turn.call(n, b, [Nt.Wd.adr{v}, Nt.Wd.num{k}], t2, gs, st => t3 => Nt.Turn.status(st, t3)), +t2 => call(n, b, [Nt.Wd.adr{v}, Nt.Wd.num{k}], t2, fs, gs, m, st => t3 => Nt.Turn.status(st, t3), st => t3 => Nt.Turn.status(st, t3), +st => +t3 => turn.yes(Nt.Turn.status(st, t3)))))))

def Ends(a: Nt.End, +b: Nt.End) -> Data:
  match a:
    case Nt.End.halt{+a, +t}:
      {Nt.End.halt{a, t} == b : Nt.End}
    case Nt.End.yield{+a}:
      {Nt.End.yield{a} == b : Nt.End}
    case Nt.End.memory{}:
      {Nt.End.memory{} == b : Nt.End}
    case Nt.End.none{}:
      {Nt.End.none{} == b : Nt.End}
    case Nt.End.trap{}:
      {Nt.End.trap{} == b : Nt.End}
    case Nt.End.wrong{}:
      Unit
    case Nt.End.more{}:
      {Nt.End.more{} == b : Nt.End}

def Ends.both(a: Nt.End, +b: Nt.End, h: Ends(a, b), -G: @-x: Nt.End -> @-y: Nt.End -> Data, no: @-y: Nt.End -> G(Nt.End.wrong{}, y), yes: @x: Nt.End -> G(x, x)) -> G(a, b):
  match a h:
    case Nt.End.halt{+a, +t} e:
      %e : G(Nt.End.halt{a, t}, _)
      yes(Nt.End.halt{a, t})
    case Nt.End.yield{+a} e:
      %e : G(Nt.End.yield{a}, _)
      yes(Nt.End.yield{a})
    case Nt.End.memory{} e:
      %e : G(Nt.End.memory{}, _)
      yes(Nt.End.memory{})
    case Nt.End.none{} e:
      %e : G(Nt.End.none{}, _)
      yes(Nt.End.none{})
    case Nt.End.trap{} e:
      %e : G(Nt.End.trap{}, _)
      yes(Nt.End.trap{})
    case Nt.End.wrong{} _:
      no(b)
    case Nt.End.more{} e:
      %e : G(Nt.End.more{}, _)
      yes(Nt.End.more{})

def end.yes(a: Nt.End) -> Ends(a, a):
  match a:
    case Nt.End.halt{+a, +t}:
      {==}
    case Nt.End.yield{+a}:
      {==}
    case Nt.End.memory{}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.trap{}:
      {==}
    case Nt.End.wrong{}:
      Unit{}
    case Nt.End.more{}:
      {==}

def after(+q: List<&2, Word(8n)>, +a: Nt.End, +b: Nt.End, h: Ends(a, b)) -> Ends(Nt.End.after(q, a), Nt.End.after(q, b)):
  Ends.both(a, b, h, x => y => Ends(Nt.End.after(q, x), Nt.End.after(q, y)), _ => Unit{}, x => end.yes(Nt.End.after(q, x)))

# LEMMA turns: a session of the wider program is the same, when it does not go wrong
def turns(rs: List<&2, List<&2, Word(8n)>>, t: Nt.Turn, +t2: Nt.Turn, +n: Nat, +p: Nt.Program, +p2: Nt.Program, +h: Wider(p, p2), a: Turns(t, t2)) -> Ends(Nt.Program.turns(rs, t, n, p), Nt.Program.turns(rs, t2, n, p2)):
  match rs t a:
    case Nil{} Nt.Turn.ask{+a, +t} e:
      %e : Ends(Nt.Program.turns(Nil{}, Nt.Turn.ask{a, t}, n, p), Nt.Program.turns(Nil{}, _, n, p2))
      {==}
    case Nil{} Nt.Turn.halt{+a} e:
      %e : Ends(Nt.Program.turns(Nil{}, Nt.Turn.halt{a}, n, p), Nt.Program.turns(Nil{}, _, n, p2))
      {==}
    case Nil{} Nt.Turn.memory{} e:
      %e : Ends(Nt.Program.turns(Nil{}, Nt.Turn.memory{}, n, p), Nt.Program.turns(Nil{}, _, n, p2))
      {==}
    case Nil{} Nt.Turn.none{} e:
      %e : Ends(Nt.Program.turns(Nil{}, Nt.Turn.none{}, n, p), Nt.Program.turns(Nil{}, _, n, p2))
      {==}
    case Nil{} Nt.Turn.trap{} e:
      %e : Ends(Nt.Program.turns(Nil{}, Nt.Turn.trap{}, n, p), Nt.Program.turns(Nil{}, _, n, p2))
      {==}
    case Nil{} Nt.Turn.wrong{} _:
      Unit{}
    case Nil{} Nt.Turn.more{} e:
      %e : Ends(Nt.Program.turns(Nil{}, Nt.Turn.more{}, n, p), Nt.Program.turns(Nil{}, _, n, p2))
      {==}
    case Con{+r, +rest} Nt.Turn.ask{+a, +t} e:
      %e : Ends(Nt.Program.turns(Con{r, rest}, Nt.Turn.ask{a, t}, n, p), Nt.Program.turns(Con{r, rest}, _, n, p2))
      after(a, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, t), n, p), Nt.Program.turns(rest, Nt.Program.turn(n, p2, r, t), n, p2), turns(rest, Nt.Program.turn(n, p, r, t), Nt.Program.turn(n, p2, r, t), n, p, p2, h, turn(n, p, p2, r, t, h)))
    case Con{+r, +rest} Nt.Turn.halt{+a} e:
      %e : Ends(Nt.Program.turns(Con{r, rest}, Nt.Turn.halt{a}, n, p), Nt.Program.turns(Con{r, rest}, _, n, p2))
      {==}
    case Con{+r, +rest} Nt.Turn.memory{} e:
      %e : Ends(Nt.Program.turns(Con{r, rest}, Nt.Turn.memory{}, n, p), Nt.Program.turns(Con{r, rest}, _, n, p2))
      {==}
    case Con{+r, +rest} Nt.Turn.none{} e:
      %e : Ends(Nt.Program.turns(Con{r, rest}, Nt.Turn.none{}, n, p), Nt.Program.turns(Con{r, rest}, _, n, p2))
      {==}
    case Con{+r, +rest} Nt.Turn.trap{} e:
      %e : Ends(Nt.Program.turns(Con{r, rest}, Nt.Turn.trap{}, n, p), Nt.Program.turns(Con{r, rest}, _, n, p2))
      {==}
    case Con{+r, +rest} Nt.Turn.wrong{} _:
      Unit{}
    case Con{+r, +rest} Nt.Turn.more{} e:
      %e : Ends(Nt.Program.turns(Con{r, rest}, Nt.Turn.more{}, n, p), Nt.Program.turns(Con{r, rest}, _, n, p2))
      {==}
