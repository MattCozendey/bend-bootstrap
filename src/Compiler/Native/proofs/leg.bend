# A run up to its first jump
# ==========================
#
# run is Ins.run of ../impl.bend, but it does not go into the function of a jump: its result says which one comes, with which words and steps (jump, goto), or what the word at the end is (done). They are written as a word of
# Nt.Res, so what is known of the parts of Ins.run holds for these runs too. FACT last: Ins.run is this run, and then the function that comes. FACT passes: a run that ends with the function of g passes g (./passes.bend).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt
import ./passes.bend as P

def done(w: Nt.Wd, s: Nt.State) -> Nt.Res:
  Nt.Res.ret{Nt.Wd.flat{Con{w, Nil{}}, 0n}, s}

# the function f comes, with the words ws, and p steps are left
def jump(p: Nat, f: Nt.Fn, ws: P.Wds(), s: Nt.State) -> Nt.Res:
  Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.fun{f}, ws}, 1n+p}, s}

# the function that the word x names
def goto(p: Nat, x: Nt.Wd, ws: P.Wds(), s: Nt.State) -> Nt.Res:
  Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.none{}, Con{x, ws}}, 1n+p}, s}

def need.if(none: Maybe<&2, Bool>, w: Nt.Wd, s: Nt.State, f: Nt.Wd -> Nt.State -> Nt.Res) -> Nt.Res:
  match none:
    case Some{True{}}:
      done(Nt.Status.none(), s)
    case Some{False{}}:
      f(w, s)
    case None{}:
      Nt.Res.wrong{}

def need(r: Nt.Res, f: Nt.Wd -> Nt.State -> Nt.Res) -> Nt.Res:
  match r:
    case Nt.Res.ret{+w, s}:
      need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f)
    case r0:
      r0

def run(n: Nat, c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match n c:
    case +n0 Nt.Ins.let{e, d}:
      Nt.Res.word(Nt.State.exp(s, e, ls), w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{o, x, y, h, m}:
      Nt.Res.if(Nt.State.test(s, o, x, y, ls), u => run(n0, h, ls, s, fs), u => run(n0, m, ls, s, fs))
    case +n0 Nt.Ins.cell{t, es, d}:
      Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.store{a, i, e, d}:
      Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w =>
        Nt.Res.state(Nt.State.store(s, b, w), s2 => run(n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.set{i, e, d}:
      Nt.Res.word(Nt.State.exp(s, e, ls), w => run(n0, d, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{a, x, e, d}:
      Nt.Res.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), p => Nt.Res.byte(Nt.State.exp(s, e, ls), b =>
        Nt.Res.state(Nt.State.put(s, p, b), s2 => run(n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.grow{e, d}:
      Nt.Res.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{e, d}:
      Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{a, e, d}:
      Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => run(n0, d, ls, s2, fs)))
    case +n0 Nt.Ins.flat_grow{e, d}:
      Nt.Res.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case 0n Nt.Ins.call{_, _, _}:
      Nt.Res.more{}
    case 1n+(+p) Nt.Ins.call{f, es, +d}:
      Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b =>
        Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))
    case 0n Nt.Ins.fix{o, x, y, a, _, _, d}:
      Nt.Res.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => run(0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{})
    case 1n+(+p) Nt.Ins.fix{o, x, y, a, f, es, +d}:
      Nt.Res.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), u =>
        Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b =>
          need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{_, _}:
      Nt.Res.more{}
    case 1n+(+p) Nt.Ins.jump{+f, es}:
      Nt.Res.words(Nt.State.exps(s, es, ls), +ws => jump(p, f, ws, s))
    case 0n Nt.Ins.goto{_, _}:
      Nt.Res.more{}
    case 1n+(+p) Nt.Ins.goto{i, es}:
      Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => goto(p, x, ws, s)))
    case _ Nt.Ins.ret{e}:
      Nt.Res.word(Nt.State.exp(s, e, ls), w => done(w, s))
    case _ Nt.Ins.trap{}:
      Nt.Res.trap{}

# The result of the whole run
# ---------------------------

def Last.goto(+p: Nat, us: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  match us:
    case Con{x, +ws}:
      Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs))
    case Nil{}:
      Nt.Res.wrong{}

def Last.head(w: Nt.Wd, +p: Nat, +us: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  match w:
    case Nt.Wd.fun{f}:
      P.Fn.run(p, f, us, s, fs)
    case Nt.Wd.none{}:
      Last.goto(p, us, s, fs)
    case _:
      Nt.Res.wrong{}

def Last.fun(+p: Nat, ws: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  match ws:
    case Con{w, +us}:
      Last.head(w, p, us, s, fs)
    case Nil{}:
      Nt.Res.wrong{}

def Last.word(ws: P.Wds(), s: Nt.State) -> Nt.Res:
  match ws:
    case Con{w, _}:
      Nt.Res.ret{w, s}
    case Nil{}:
      Nt.Res.wrong{}

def Last.at(n: Nat, ws: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  match n:
    case 0n:
      Last.word(ws, s)
    case 1n+(+p):
      Last.fun(p, ws, s, fs)

def Last.wd(w: Nt.Wd, +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  match w:
    case Nt.Wd.flat{ws, n}:
      Last.at(n, ws, s, fs)
    case _:
      Nt.Res.wrong{}

def Last(r: Nt.Res, +fs: P.Fs()) -> Nt.Res:
  match r:
    case Nt.Res.ret{w, +s}:
      Last.wd(w, s, fs)
    case Nt.Res.trap{}:
      Nt.Res.trap{}
    case Nt.Res.more{}:
      Nt.Res.more{}
    case Nt.Res.wrong{}:
      Nt.Res.wrong{}

def Ends(+fs: P.Fs(), a: Nt.Res, r: Nt.Res) -> Data:
  {a == Last(r, fs) : Nt.Res}

def two.word(w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.Wd -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.word(w, f), Nt.Res.word(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.words(w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, +fs: P.Fs(), next: @+x: List<&2, Nt.Wd> -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.words(w, f), Nt.Res.words(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.state(w: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.State -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.state(w, f), Nt.Res.state(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.place(w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.Place -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.place(w, f), Nt.Res.place(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.adr(w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, +fs: P.Fs(), next: @+x: Nat -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.adr(w, f), Nt.Res.adr(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.code(w: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.Ins -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.code(w, f), Nt.Res.code(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.made(r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: @+w: Nt.Wd -> @+s: Nt.State -> Ends(fs, f(w)(s), g(w)(s))) -> Ends(fs, Nt.Res.made(r, f), Nt.Res.made(r, g)):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)
    case Nt.Made.wrong{}:
      {==}

def two.then(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: @+w: Nt.Wd -> @+s: Nt.State -> Ends(fs, f(w)(s), g(w)(s))) -> Ends(fs, Nt.Res.then(r, f), Nt.Res.then(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def two.need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: Ends(fs, f(w)(s), g(w)(s))) -> Ends(fs, Nt.Res.need.if(b, w, s, f), need.if(b, w, s, g)):
  match b:
    case Some{True{}}:
      {==}
    case Some{False{}}:
      next
    case None{}:
      {==}

def two.need(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: @+w: Nt.Wd -> @+s: Nt.State -> Ends(fs, f(w)(s), g(w)(s))) -> Ends(fs, Nt.Res.need(r, f), need(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      two.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, g, fs, next(w)(s))
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def two.if(b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -F: Unit -> Nt.Res, -G: Unit -> Nt.Res, +fs: P.Fs(), yes: Ends(fs, f(Unit{}), F(Unit{})), no: Ends(fs, g(Unit{}), G(Unit{}))) -> Ends(fs, Nt.Res.if(b, f, g), Nt.Res.if(b, F, G)):
  match b:
    case Some{True{}}:
      yes
    case Some{False{}}:
      no
    case None{}:
      {==}

def two.fix(b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -F: Nt.Wd -> Nt.Res, -G: Unit -> Nt.Res, +fs: P.Fs(), yes: @+x: Nt.Wd -> Ends(fs, f(x), F(x)), no: Ends(fs, g(Unit{}), G(Unit{}))) -> Ends(fs, Nt.Res.fix(b, w, f, g), Nt.Res.fix(b, w, F, G)):
  match b:
    case Some{True{}}:
      two.word(w, f, F, fs, yes)
    case Some{False{}}:
      no
    case None{}:
      {==}

def two.num(w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, +fs: P.Fs(), next: @+x: Nat -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.num(w, f), Nt.Res.num(w, g)):
  match w:
    case Some{Nt.Wd.num{+x}}:
      next(x)
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.ctor{_}}:
      {==}
    case Some{Nt.Wd.odd{_}}:
      {==}
    case Some{Nt.Wd.lab{_}}:
      {==}
    case Some{Nt.Wd.rfl{}}:
      {==}
    case Some{Nt.Wd.opq{}}:
      {==}
    case Some{Nt.Wd.nil{}}:
      {==}
    case Some{Nt.Wd.nat{_}}:
      {==}
    case Some{Nt.Wd.word{_, _}}:
      {==}
    case Some{Nt.Wd.u32{_}}:
      {==}
    case Some{Nt.Wd.fun{_}}:
      {==}
    case Some{Nt.Wd.exp{_}}:
      {==}
    case Some{Nt.Wd.none{}}:
      {==}
    case Some{Nt.Wd.hdr{_, _}}:
      {==}
    case Some{Nt.Wd.fwd{_}}:
      {==}
    case Some{Nt.Wd.adr{_}}:
      {==}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.flat{_, _}}:
      {==}
    case Some{Nt.Wd.slot{_, _}}:
      {==}
    case Some{Nt.Wd.raw{_}}:
      {==}
    case None{}:
      {==}

def two.byte.n(n: Nat, +b: Word(n), -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, +fs: P.Fs(), next: @+x: Word(8n) -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f), Nt.Res.byte(Some{Nt.Wd.word{n, b}}, g)):
  match n b:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n +b0:
      next(b0)
    case 9n+_ _:
      {==}

def two.byte(w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, +fs: P.Fs(), next: @+x: Word(8n) -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.byte(w, f), Nt.Res.byte(w, g)):
  match w:
    case Some{Nt.Wd.word{+n, +b}}:
      two.byte.n(n, b, f, g, fs, next)
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.ctor{_}}:
      {==}
    case Some{Nt.Wd.odd{_}}:
      {==}
    case Some{Nt.Wd.lab{_}}:
      {==}
    case Some{Nt.Wd.rfl{}}:
      {==}
    case Some{Nt.Wd.opq{}}:
      {==}
    case Some{Nt.Wd.nil{}}:
      {==}
    case Some{Nt.Wd.nat{_}}:
      {==}
    case Some{Nt.Wd.u32{_}}:
      {==}
    case Some{Nt.Wd.fun{_}}:
      {==}
    case Some{Nt.Wd.exp{_}}:
      {==}
    case Some{Nt.Wd.none{}}:
      {==}
    case Some{Nt.Wd.hdr{_, _}}:
      {==}
    case Some{Nt.Wd.fwd{_}}:
      {==}
    case Some{Nt.Wd.adr{_}}:
      {==}
    case Some{Nt.Wd.num{_}}:
      {==}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.flat{_, _}}:
      {==}
    case Some{Nt.Wd.slot{_, _}}:
      {==}
    case Some{Nt.Wd.raw{_}}:
      {==}
    case None{}:
      {==}

# FACT: a run is the one up to its first jump, and then the function that comes
def last(n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Ends(fs, Nt.Ins.run(n, c, ls, s, fs), run(n, c, ls, s, fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      two.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs), fs, +w => last(n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      two.if(Nt.State.test(s, o, x, y, ls), _ => Nt.Ins.run(n0, a, ls, s, fs), _ => Nt.Ins.run(n0, b, ls, s, fs), _ => run(n0, a, ls, s, fs), _ => run(n0, b, ls, s, fs), fs, last(n0, a, ls, s, fs), last(n0, b, ls, s, fs))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      two.words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +ws => two.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      two.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => run(n0, d, ls, s2, fs))), fs, +b => two.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => run(n0, d, ls, s2, fs)), fs, +w => two.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => run(n0, d, ls, s2, fs), fs, +s2 => last(n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      two.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, i, w), fs), w => run(n0, d, ls, Nt.State.set(s, i, w), fs), fs, +w => last(n0, d, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      two.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => run(n0, d, ls, s2, fs))), fs, +q => two.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => run(n0, d, ls, s2, fs)), fs, +b => two.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => run(n0, d, ls, s2, fs), fs, +s2 => last(n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.grow{+e, +d}:
      two.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +k => two.made(Nt.State.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      two.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +k => two.made(Nt.State.flat.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      two.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs), fs, +w => last(n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      two.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => run(n0, d, ls, s2, fs)), fs, +w => two.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => run(n0, d, ls, s2, fs), fs, +s2 => last(n0, d, ls, s2, fs)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      two.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), fs, +ws => two.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +b => two.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      two.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.more{}, w => run(0n, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.more{}, fs, +w => last(0n, d, Nt.Wds.snoc(ls, w), s, fs), {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      two.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), fs, +w => last(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), two.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), fs, +ws => two.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +b => two.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{+f, +es}:
      {==}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      two.words(Nt.State.exps(s, es, ls), +ws => P.Fn.run(p, f, ws, s, fs), +ws => jump(p, f, ws, s), fs, +ws => {==})
    case 0n Nt.Ins.goto{+i, +es}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      two.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs))), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => goto(p, x, ws, s)), fs, +ws => two.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs)), x => goto(p, x, ws, s), fs, +x => {==}))
    case 0n Nt.Ins.ret{+e}:
      two.word(Nt.State.exp(s, e, ls), w => Nt.Res.ret{w, s}, w => done(w, s), fs, +w => {==})
    case 0n Nt.Ins.trap{}:
      {==}
    case 1n+_ Nt.Ins.ret{+e}:
      two.word(Nt.State.exp(s, e, ls), w => Nt.Res.ret{w, s}, w => done(w, s), fs, +w => {==})
    case 1n+_ Nt.Ins.trap{}:
      {==}

# The function that comes
# -----------------------

# the run goes on with the function f, which has a code: this is g
def Found(+p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  Sigma<&2, &2, Nt.Ins, b => P.And({Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>}, {P.Stop{p, f, ws, s} == g : P.Stop})>

def Hits.goto(+p: Nat, us: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  match us:
    case Con{x, +ws}:
      Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Found(p, f, ws, s, fs, g))>
    case Nil{}:
      Empty

def Hits.head(w: Nt.Wd, +p: Nat, +us: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  match w:
    case Nt.Wd.fun{+f}:
      Found(p, f, us, s, fs, g)
    case Nt.Wd.none{}:
      Hits.goto(p, us, s, fs, g)
    case _:
      Empty

def Hits.fun(+p: Nat, ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  match ws:
    case Con{w, +us}:
      Hits.head(w, p, us, s, fs, g)
    case Nil{}:
      Empty

def Hits.at(n: Nat, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  match n:
    case 0n:
      Empty
    case 1n+(+p):
      Hits.fun(p, ws, s, fs, g)

def Hits.wd(w: Nt.Wd, +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  match w:
    case Nt.Wd.flat{+ws, n}:
      Hits.at(n, ws, s, fs, g)
    case _:
      Empty

def Hits(r: Nt.Res, +fs: P.Fs(), +g: P.Stop) -> Data:
  match r:
    case Nt.Res.ret{w, +s}:
      Hits.wd(w, s, fs, g)
    case Nt.Res.trap{}:
      Empty
    case Nt.Res.more{}:
      Empty
    case Nt.Res.wrong{}:
      Empty

def one.word(w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -G: Nt.Wd -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(Nt.Res.word(w, f), fs, g), next: @+x: Nt.Wd -> Hits(f(x), fs, g) -> G(x)) -> P.In.word(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.words(w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -G: List<&2, Nt.Wd> -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(Nt.Res.words(w, f), fs, g), next: @+x: List<&2, Nt.Wd> -> Hits(f(x), fs, g) -> G(x)) -> P.In.words(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.state(w: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -G: Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(Nt.Res.state(w, f), fs, g), next: @+x: Nt.State -> Hits(f(x), fs, g) -> G(x)) -> P.In.state(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.place(w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -G: Nt.Place -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(Nt.Res.place(w, f), fs, g), next: @+x: Nt.Place -> Hits(f(x), fs, g) -> G(x)) -> P.In.place(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.adr(w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -G: Nat -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(Nt.Res.adr(w, f), fs, g), next: @+x: Nat -> Hits(f(x), fs, g) -> G(x)) -> P.In.adr(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.code(w: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -G: Nt.Ins -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(Nt.Res.code(w, f), fs, g), next: @+x: Nt.Ins -> Hits(f(x), fs, g) -> G(x)) -> P.In.code(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.made(r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(Nt.Res.made(r, f), fs, g), next: @+w: Nt.Wd -> @+s: Nt.State -> Hits(f(w)(s), fs, g) -> G(w)(s)) -> P.In.made(r, G):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)(h)
    case Nt.Made.wrong{}:
      h

def one.then(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(Nt.Res.then(r, f), fs, g), next: @+w: Nt.Wd -> @+s: Nt.State -> Hits(f(w)(s), fs, g) -> G(w)(s)) -> P.In.then(r, G):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)(h)
    case Nt.Res.trap{}:
      h
    case Nt.Res.wrong{}:
      h
    case Nt.Res.more{}:
      h

def one.need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, +e: {Nt.Test.run(Nt.Test.none{}, w, w) == b : Maybe<&2, Bool>}, h: Hits(need.if(b, w, s, f), fs, g), next: @+w: Nt.Wd -> @+s: Nt.State -> Hits(f(w)(s), fs, g) -> G(w)(s)) -> P.In.need(Nt.Res.ret{w, s}, G):
  match b:
    case Some{True{}}:
      Empty.absurd(P.In.need(Nt.Res.ret{w, s}, G), h)
    case Some{False{}}:
      (w, (s, ({==}, (e, next(w)(s)(h)))))
    case None{}:
      Empty.absurd(P.In.need(Nt.Res.ret{w, s}, G), h)

def one.need(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(need(r, f), fs, g), next: @+w: Nt.Wd -> @+s: Nt.State -> Hits(f(w)(s), fs, g) -> G(w)(s)) -> P.In.need(r, G):
  match r:
    case Nt.Res.ret{+w, +s}:
      one.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, G, fs, g, {==}, h, next)
    case Nt.Res.trap{}:
      Empty.absurd(P.In.need(Nt.Res.trap{}, G), h)
    case Nt.Res.wrong{}:
      Empty.absurd(P.In.need(Nt.Res.wrong{}, G), h)
    case Nt.Res.more{}:
      Empty.absurd(P.In.need(Nt.Res.more{}, G), h)

def one.if(b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -k: Unit -> Nt.Res, -F: Unit -> Data, -G: Unit -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(Nt.Res.if(b, f, k), fs, g), yes: Hits(f(Unit{}), fs, g) -> F(Unit{}), no: Hits(k(Unit{}), fs, g) -> G(Unit{})) -> P.In.if(b, F, G):
  match b:
    case Some{True{}}:
      yes(h)
    case Some{False{}}:
      no(h)
    case None{}:
      h

def one.fix(b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -k: Unit -> Nt.Res, -F: Nt.Wd -> Data, -G: Unit -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(Nt.Res.fix(b, w, f, k), fs, g), yes: @+x: Nt.Wd -> Hits(f(x), fs, g) -> F(x), no: Hits(k(Unit{}), fs, g) -> G(Unit{})) -> P.In.fix(b, w, F, G):
  match b:
    case Some{True{}}:
      one.word(w, f, F, fs, g, h, yes)
    case Some{False{}}:
      no(h)
    case None{}:
      h

def one.num(w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -G: Nat -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(Nt.Res.num(w, f), fs, g), next: @+x: Nat -> Hits(f(x), fs, g) -> G(x)) -> P.In.num(w, G):
  match w:
    case Some{Nt.Wd.num{+x}}:
      (x, ({==}, next(x)(h)))
    case Some{Nt.Wd.ptr{+x0, +x1, +x2, +x3}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.ptr{x0, x1, x2, x3}}, G), h)
    case Some{Nt.Wd.ctor{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.ctor{x0}}, G), h)
    case Some{Nt.Wd.odd{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.odd{x0}}, G), h)
    case Some{Nt.Wd.lab{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.lab{x0}}, G), h)
    case Some{Nt.Wd.rfl{}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.rfl{}}, G), h)
    case Some{Nt.Wd.opq{}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.opq{}}, G), h)
    case Some{Nt.Wd.nil{}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.nil{}}, G), h)
    case Some{Nt.Wd.nat{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.nat{x0}}, G), h)
    case Some{Nt.Wd.word{+x0, +x1}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.word{x0, x1}}, G), h)
    case Some{Nt.Wd.u32{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.u32{x0}}, G), h)
    case Some{Nt.Wd.fun{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.fun{x0}}, G), h)
    case Some{Nt.Wd.exp{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.exp{x0}}, G), h)
    case Some{Nt.Wd.none{}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.none{}}, G), h)
    case Some{Nt.Wd.hdr{+x0, +x1}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.hdr{x0, x1}}, G), h)
    case Some{Nt.Wd.fwd{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.fwd{x0}}, G), h)
    case Some{Nt.Wd.adr{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.adr{x0}}, G), h)
    case Some{Nt.Wd.arr{+x0, +x1, +x2, +x3}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.arr{x0, x1, x2, x3}}, G), h)
    case Some{Nt.Wd.flat{+x0, +x1}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.flat{x0, x1}}, G), h)
    case Some{Nt.Wd.slot{+x0, +x1}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.slot{x0, x1}}, G), h)
    case Some{Nt.Wd.raw{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.raw{x0}}, G), h)
    case None{}:
      Empty.absurd(P.In.num(None{}, G), h)

def one.byte.n(n: Nat, +b: Word(n), -f: Word(8n) -> Nt.Res, -G: Word(8n) -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f), fs, g), next: @+x: Word(8n) -> Hits(f(x), fs, g) -> G(x)) -> P.In.byte(Some{Nt.Wd.word{n, b}}, G):
  match n b:
    case 0n +b0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{0n, b0}}, G), h)
    case 1n +b0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{1n, b0}}, G), h)
    case 2n +b0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{2n, b0}}, G), h)
    case 3n +b0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{3n, b0}}, G), h)
    case 4n +b0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{4n, b0}}, G), h)
    case 5n +b0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{5n, b0}}, G), h)
    case 6n +b0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{6n, b0}}, G), h)
    case 7n +b0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{7n, b0}}, G), h)
    case 8n +b0:
      (b0, ({==}, next(b0)(h)))
    case 9n+(+n0) +b0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{9n+n0, b0}}, G), h)

def one.byte(w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -G: Word(8n) -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(Nt.Res.byte(w, f), fs, g), next: @+x: Word(8n) -> Hits(f(x), fs, g) -> G(x)) -> P.In.byte(w, G):
  match w:
    case Some{Nt.Wd.word{+n, +b}}:
      one.byte.n(n, b, f, G, fs, g, h, next)
    case Some{Nt.Wd.ptr{+x0, +x1, +x2, +x3}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.ptr{x0, x1, x2, x3}}, G), h)
    case Some{Nt.Wd.ctor{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.ctor{x0}}, G), h)
    case Some{Nt.Wd.odd{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.odd{x0}}, G), h)
    case Some{Nt.Wd.lab{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.lab{x0}}, G), h)
    case Some{Nt.Wd.rfl{}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.rfl{}}, G), h)
    case Some{Nt.Wd.opq{}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.opq{}}, G), h)
    case Some{Nt.Wd.nil{}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.nil{}}, G), h)
    case Some{Nt.Wd.nat{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.nat{x0}}, G), h)
    case Some{Nt.Wd.u32{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.u32{x0}}, G), h)
    case Some{Nt.Wd.fun{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.fun{x0}}, G), h)
    case Some{Nt.Wd.exp{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.exp{x0}}, G), h)
    case Some{Nt.Wd.none{}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.none{}}, G), h)
    case Some{Nt.Wd.hdr{+x0, +x1}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.hdr{x0, x1}}, G), h)
    case Some{Nt.Wd.fwd{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.fwd{x0}}, G), h)
    case Some{Nt.Wd.adr{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.adr{x0}}, G), h)
    case Some{Nt.Wd.num{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.num{x0}}, G), h)
    case Some{Nt.Wd.arr{+x0, +x1, +x2, +x3}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.arr{x0, x1, x2, x3}}, G), h)
    case Some{Nt.Wd.flat{+x0, +x1}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.flat{x0, x1}}, G), h)
    case Some{Nt.Wd.slot{+x0, +x1}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.slot{x0, x1}}, G), h)
    case Some{Nt.Wd.raw{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.raw{x0}}, G), h)
    case None{}:
      Empty.absurd(P.In.byte(None{}, G), h)

def found(+p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: Found(p, f, ws, s, fs, g)) -> P.Enter(p, f, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g)):
  (b, (e, q)) = h
  (b, (e, (True{}, q)))

def named(+p: Nat, +x: Nt.Wd, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: Hits(goto(p, x, ws, s), fs, g)) -> Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g)))>:
  (+f, (a, k)) = h
  (f, (a, found(p, f, ws, s, fs, g, k)))

def end(w: Maybe<&2, Nt.Wd>, +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: Hits(Nt.Res.word(w, x => done(x, s)), fs, g)) -> Empty:
  match w:
    case Some{_}:
      h
    case None{}:
      h

# FACT: a run whose first jump is the one of g passes g
def passes(n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: Hits(run(n, c, ls, s, fs), fs, g)) -> P.Passes(n, c, ls, s, fs, g):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      one.word(Nt.State.exp(s, e, ls), +w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g), fs, g, h, +w => hw => passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g, hw))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      one.if(Nt.State.test(s, o, x, y, ls), u => run(n0, a, ls, s, fs), u => run(n0, b, ls, s, fs), u => P.Passes(n0, a, ls, s, fs, g), u => P.Passes(n0, b, ls, s, fs, g), fs, g, h, k => passes(n0, a, ls, s, fs, g, k), k => passes(n0, b, ls, s, fs, g, k))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      one.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +ws => P.In.made(Nt.State.cell(s, t, ws), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, h, +ws => hws => one.made(Nt.State.cell(s, t, ws), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, hws, +w => +s2 => l => passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      one.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), +b => Nt.Res.word(Nt.State.exp(s, e, ls), +w => Nt.Res.state(Nt.State.store(s, b, w), s2 => run(n0, d, ls, s2, fs))), +b => P.In.word(Nt.State.exp(s, e, ls), +w => P.In.state(Nt.State.store(s, b, w), s2 => P.Passes(n0, d, ls, s2, fs, g))), fs, g, h, +b => hb => one.word(Nt.State.exp(s, e, ls), +w => Nt.Res.state(Nt.State.store(s, b, w), s2 => run(n0, d, ls, s2, fs)), +w => P.In.state(Nt.State.store(s, b, w), s2 => P.Passes(n0, d, ls, s2, fs, g)), fs, g, hb, +w => hw => one.state(Nt.State.store(s, b, w), s2 => run(n0, d, ls, s2, fs), s2 => P.Passes(n0, d, ls, s2, fs, g), fs, g, hw, +s2 => l => passes(n0, d, ls, s2, fs, g, l))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      one.word(Nt.State.exp(s, e, ls), +w => run(n0, d, ls, Nt.State.set(s, i, w), fs), +w => P.Passes(n0, d, ls, Nt.State.set(s, i, w), fs, g), fs, g, h, +w => hw => passes(n0, d, ls, Nt.State.set(s, i, w), fs, g, hw))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      one.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), +q => Nt.Res.byte(Nt.State.exp(s, e, ls), +b => Nt.Res.state(Nt.State.put(s, q, b), s2 => run(n0, d, ls, s2, fs))), +q => P.In.byte(Nt.State.exp(s, e, ls), +b => P.In.state(Nt.State.put(s, q, b), s2 => P.Passes(n0, d, ls, s2, fs, g))), fs, g, h, +q => hq => one.byte(Nt.State.exp(s, e, ls), +b => Nt.Res.state(Nt.State.put(s, q, b), s2 => run(n0, d, ls, s2, fs)), +b => P.In.state(Nt.State.put(s, q, b), s2 => P.Passes(n0, d, ls, s2, fs, g)), fs, g, hq, +b => hb => one.state(Nt.State.put(s, q, b), s2 => run(n0, d, ls, s2, fs), s2 => P.Passes(n0, d, ls, s2, fs, g), fs, g, hb, +s2 => l => passes(n0, d, ls, s2, fs, g, l))))
    case +n0 Nt.Ins.grow{+e, +d}:
      one.num(Nt.State.exp(s, e, ls), +k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => P.In.made(Nt.State.grow(s, k), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, h, +k => hk => one.made(Nt.State.grow(s, k), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, hk, +w => +s2 => l => passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      one.num(Nt.State.exp(s, e, ls), +k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => P.In.made(Nt.State.flat.grow(s, k), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, h, +k => hk => one.made(Nt.State.flat.grow(s, k), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, hk, +w => +s2 => l => passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      one.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), +w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g), fs, g, h, +w => hw => passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g, hw))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      one.word(Nt.State.exp(s, e, ls), +w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => run(n0, d, ls, s2, fs)), +w => P.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => P.Passes(n0, d, ls, s2, fs, g)), fs, g, h, +w => hw => one.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => run(n0, d, ls, s2, fs), s2 => P.Passes(n0, d, ls, s2, fs, g), fs, g, hw, +s2 => l => passes(n0, d, ls, s2, fs, g, l)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      h
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      one.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => P.In.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), fs, g, h, +ws => hws => one.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => P.In.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, hws, +b => hb => one.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, hb, +w => +s2 => l => passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, l))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      one.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => run(0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, w => P.Passes(0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty, fs, g, h, +w => k => passes(0n, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k => k)
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      one.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), u => P.In.words(Nt.State.exps(s, es, ls), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => P.In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), fs, g, h, +w => k => passes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k0 => one.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => P.In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), fs, g, k0, +ws => hws => one.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => P.In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, hws, +b => hb => one.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, hb, +w => +s2 => l => passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))))
    case 0n Nt.Ins.jump{+f, +es}:
      h
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      one.words(Nt.State.exps(s, es, ls), +ws => jump(p, f, ws, s), +ws => P.Enter(p, f, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g)), fs, g, h, +ws => k => found(p, f, ws, s, fs, g, k))
    case 0n Nt.Ins.goto{+i, +es}:
      h
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      one.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => goto(p, x, ws, s)), +ws => P.In.word(Nt.State.exp(s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g)))>), fs, g, h, +ws => k => one.word(Nt.State.exp(s, i, ls), x => goto(p, x, ws, s), x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g)))>, fs, g, k, +x => l => named(p, x, ws, s, fs, g, l)))
    case 0n Nt.Ins.ret{+e}:
      end(Nt.State.exp(s, e, ls), s, fs, g, h)
    case 0n Nt.Ins.trap{}:
      h
    case 1n+(+p) Nt.Ins.ret{+e}:
      end(Nt.State.exp(s, e, ls), s, fs, g, h)
    case 1n+(+p) Nt.Ins.trap{}:
      h
