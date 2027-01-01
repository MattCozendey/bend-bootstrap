# A run up to its first jump that keeps a rule
# ============================================
#
# The defs of leg.bend that speak of a run, for the runs of ./checked.bend. Run of ./checked_same.bend is the run up to its first jump. FACT last: the whole run is this one, and then the function that comes. FACT passes: a run whose first
# jump is to the function of g, or to one that passes g, passes g (./checked_passes.bend). Made by handover/inside/checked_leg.py

import Base
import ./leg.bend as Lg
import ./checked.bend as Ck
import ./checked_same.bend as Cs
import ./checked_passes.bend as Pc
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt
import ./passes.bend as P

def Last.goto(+nr: Ck.Rule, +p: Nat, us: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  match us:
    case Con{x, +ws}:
      Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(nr, p, b, ws, s, fs))
    case Nil{}:
      Nt.Res.wrong{}

def Last.head(+nr: Ck.Rule, w: Nt.Wd, +p: Nat, +us: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  match w:
    case Nt.Wd.fun{f}:
      Pc.Fn.run(nr, p, f, us, s, fs)
    case Nt.Wd.none{}:
      Last.goto(nr, p, us, s, fs)
    case _:
      Nt.Res.wrong{}

def Last.fun(+nr: Ck.Rule, +p: Nat, ws: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  match ws:
    case Con{w, +us}:
      Last.head(nr, w, p, us, s, fs)
    case Nil{}:
      Nt.Res.wrong{}

def Last.at(+nr: Ck.Rule, n: Nat, ws: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  match n:
    case 0n:
      Lg.Last.word(ws, s)
    case 1n+(+p):
      Last.fun(nr, p, ws, s, fs)

def Last.wd(+nr: Ck.Rule, w: Nt.Wd, +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  match w:
    case Nt.Wd.flat{ws, n}:
      Last.at(nr, n, ws, s, fs)
    case _:
      Nt.Res.wrong{}

def Last(+nr: Ck.Rule, r: Nt.Res, +fs: P.Fs()) -> Nt.Res:
  match r:
    case Nt.Res.ret{w, +s}:
      Last.wd(nr, w, s, fs)
    case Nt.Res.trap{}:
      Nt.Res.trap{}
    case Nt.Res.more{}:
      Nt.Res.more{}
    case Nt.Res.wrong{}:
      Nt.Res.wrong{}

def Ends(+nr: Ck.Rule, +fs: P.Fs(), a: Nt.Res, r: Nt.Res) -> Data:
  {a == Last(nr, r, fs) : Nt.Res}

def two.word(+nr: Ck.Rule, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.Wd -> Ends(nr, fs, f(x), g(x))) -> Ends(nr, fs, Nt.Res.word(w, f), Nt.Res.word(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.words(+nr: Ck.Rule, w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, +fs: P.Fs(), next: @+x: List<&2, Nt.Wd> -> Ends(nr, fs, f(x), g(x))) -> Ends(nr, fs, Nt.Res.words(w, f), Nt.Res.words(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.state(+nr: Ck.Rule, w: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.State -> Ends(nr, fs, f(x), g(x))) -> Ends(nr, fs, Nt.Res.state(w, f), Nt.Res.state(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.place(+nr: Ck.Rule, w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.Place -> Ends(nr, fs, f(x), g(x))) -> Ends(nr, fs, Nt.Res.place(w, f), Nt.Res.place(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.adr(+nr: Ck.Rule, w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, +fs: P.Fs(), next: @+x: Nat -> Ends(nr, fs, f(x), g(x))) -> Ends(nr, fs, Nt.Res.adr(w, f), Nt.Res.adr(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.code(+nr: Ck.Rule, w: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.Ins -> Ends(nr, fs, f(x), g(x))) -> Ends(nr, fs, Nt.Res.code(w, f), Nt.Res.code(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.made(+nr: Ck.Rule, r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: @+w: Nt.Wd -> @+s: Nt.State -> Ends(nr, fs, f(w)(s), g(w)(s))) -> Ends(nr, fs, Nt.Res.made(r, f), Nt.Res.made(r, g)):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)
    case Nt.Made.wrong{}:
      {==}

def two.then(+nr: Ck.Rule, r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: @+w: Nt.Wd -> @+s: Nt.State -> Ends(nr, fs, f(w)(s), g(w)(s))) -> Ends(nr, fs, Nt.Res.then(r, f), Nt.Res.then(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def two.need.if(+nr: Ck.Rule, b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: Ends(nr, fs, f(w)(s), g(w)(s))) -> Ends(nr, fs, Nt.Res.need.if(b, w, s, f), Lg.need.if(b, w, s, g)):
  match b:
    case Some{True{}}:
      {==}
    case Some{False{}}:
      next
    case None{}:
      {==}

def two.need(+nr: Ck.Rule, r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: @+w: Nt.Wd -> @+s: Nt.State -> Ends(nr, fs, f(w)(s), g(w)(s))) -> Ends(nr, fs, Nt.Res.need(r, f), Lg.need(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      two.need.if(nr, Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, g, fs, next(w)(s))
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def two.if(+nr: Ck.Rule, b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -F: Unit -> Nt.Res, -G: Unit -> Nt.Res, +fs: P.Fs(), yes: Ends(nr, fs, f(Unit{}), F(Unit{})), no: Ends(nr, fs, g(Unit{}), G(Unit{}))) -> Ends(nr, fs, Nt.Res.if(b, f, g), Nt.Res.if(b, F, G)):
  match b:
    case Some{True{}}:
      yes
    case Some{False{}}:
      no
    case None{}:
      {==}

def two.fix(+nr: Ck.Rule, b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -F: Nt.Wd -> Nt.Res, -G: Unit -> Nt.Res, +fs: P.Fs(), yes: @+x: Nt.Wd -> Ends(nr, fs, f(x), F(x)), no: Ends(nr, fs, g(Unit{}), G(Unit{}))) -> Ends(nr, fs, Nt.Res.fix(b, w, f, g), Nt.Res.fix(b, w, F, G)):
  match b:
    case Some{True{}}:
      two.word(nr, w, f, F, fs, yes)
    case Some{False{}}:
      no
    case None{}:
      {==}

def two.num(+nr: Ck.Rule, w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, +fs: P.Fs(), next: @+x: Nat -> Ends(nr, fs, f(x), g(x))) -> Ends(nr, fs, Nt.Res.num(w, f), Nt.Res.num(w, g)):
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

def two.byte.n(+nr: Ck.Rule, n: Nat, +b: Word(n), -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, +fs: P.Fs(), next: @+x: Word(8n) -> Ends(nr, fs, f(x), g(x))) -> Ends(nr, fs, Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f), Nt.Res.byte(Some{Nt.Wd.word{n, b}}, g)):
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

def two.byte(+nr: Ck.Rule, w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, +fs: P.Fs(), next: @+x: Word(8n) -> Ends(nr, fs, f(x), g(x))) -> Ends(nr, fs, Nt.Res.byte(w, f), Nt.Res.byte(w, g)):
  match w:
    case Some{Nt.Wd.word{+n, +b}}:
      two.byte.n(nr, n, b, f, g, fs, next)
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

def last(+nr: Ck.Rule, n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Ends(nr, fs, Ck.Ins.run(nr, n, c, ls, s, fs), Cs.Run(nr, n, c, ls, s, fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      two.word(nr, Ck.State.exp(nr, s, e, ls), w => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), fs, +w => last(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      two.if(nr, Ck.State.test(nr, s, o, x, y, ls), _ => Ck.Ins.run(nr, n0, a, ls, s, fs), _ => Ck.Ins.run(nr, n0, b, ls, s, fs), _ => Cs.Run(nr, n0, a, ls, s, fs), _ => Cs.Run(nr, n0, b, ls, s, fs), fs, last(nr, n0, a, ls, s, fs), last(nr, n0, b, ls, s, fs))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      two.words(nr, Ck.State.exps(nr, s, es, ls), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +ws => two.made(nr, Ck.State.cell(nr, s, t, ws), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      two.adr(nr, Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs))), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Cs.Run(nr, n0, d, ls, s2, fs))), fs, +b => two.word(nr, Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs)), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Cs.Run(nr, n0, d, ls, s2, fs)), fs, +w => two.state(nr, Ck.State.store(nr, s, b, w), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs), s2 => Cs.Run(nr, n0, d, ls, s2, fs), fs, +s2 => last(nr, n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      two.word(nr, Ck.State.exp(nr, s, e, ls), w => Ck.Ins.run(nr, n0, d, ls, Nt.State.set(s, i, w), fs), w => Cs.Run(nr, n0, d, ls, Nt.State.set(s, i, w), fs), fs, +w => last(nr, n0, d, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      two.place(nr, Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), q => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs))), q => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Cs.Run(nr, n0, d, ls, s2, fs))), fs, +q => two.byte(nr, Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs)), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Cs.Run(nr, n0, d, ls, s2, fs)), fs, +b => two.state(nr, Ck.State.put(nr, s, q, b), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs), s2 => Cs.Run(nr, n0, d, ls, s2, fs), fs, +s2 => last(nr, n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.grow{+e, +d}:
      two.num(nr, Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +k => two.made(nr, Nt.State.grow(s, k), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      two.num(nr, Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +k => two.made(nr, Nt.State.flat.grow(s, k), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      two.word(nr, Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), fs, +w => last(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      two.word(nr, Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Cs.Run(nr, n0, d, ls, s2, fs)), fs, +w => two.state(nr, Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs), s2 => Cs.Run(nr, n0, d, ls, s2, fs), fs, +s2 => last(nr, n0, d, ls, s2, fs)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      two.words(nr, Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), fs, +ws => two.code(nr, Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +b => two.then(nr, Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      two.fix(nr, Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Ck.Ins.run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.more{}, w => Cs.Run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.more{}, fs, +w => last(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs), {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      two.fix(nr, Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Lg.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), fs, +w => last(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), two.words(nr, Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Lg.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), fs, +ws => two.code(nr, Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Lg.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +b => two.need(nr, Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{+f, +es}:
      {==}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      two.words(nr, Ck.State.exps(nr, s, es, ls), +ws => Pc.Fn.run(nr, p, f, ws, s, fs), +ws => Lg.jump(p, f, ws, s), fs, +ws => {==})
    case 0n Nt.Ins.goto{+i, +es}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      two.words(nr, Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.word(Ck.State.exp(nr, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(nr, p, b, ws, s, fs))), +ws => Nt.Res.word(Ck.State.exp(nr, s, i, ls), x => Lg.goto(p, x, ws, s)), fs, +ws => two.word(nr, Ck.State.exp(nr, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(nr, p, b, ws, s, fs)), x => Lg.goto(p, x, ws, s), fs, +x => {==}))
    case 0n Nt.Ins.ret{+e}:
      two.word(nr, Ck.State.exp(nr, s, e, ls), w => Nt.Res.ret{w, s}, w => Lg.done(w, s), fs, +w => {==})
    case 0n Nt.Ins.trap{}:
      {==}
    case 1n+_ Nt.Ins.ret{+e}:
      two.word(nr, Ck.State.exp(nr, s, e, ls), w => Nt.Res.ret{w, s}, w => Lg.done(w, s), fs, +w => {==})
    case 1n+_ Nt.Ins.trap{}:
      {==}

def Found(+nr: Ck.Rule, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  Pc.Enter(nr, p, f, ws, s, fs, g, b => Pc.Passes(nr, p, b, ws, s, fs, g))

def Hits.goto(+nr: Ck.Rule, +p: Nat, us: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  match us:
    case Con{x, +ws}:
      Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Found(nr, p, f, ws, s, fs, g))>
    case Nil{}:
      Empty

def Hits.head(+nr: Ck.Rule, w: Nt.Wd, +p: Nat, +us: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  match w:
    case Nt.Wd.fun{+f}:
      Found(nr, p, f, us, s, fs, g)
    case Nt.Wd.none{}:
      Hits.goto(nr, p, us, s, fs, g)
    case _:
      Empty

def Hits.fun(+nr: Ck.Rule, +p: Nat, ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  match ws:
    case Con{w, +us}:
      Hits.head(nr, w, p, us, s, fs, g)
    case Nil{}:
      Empty

def Hits.at(+nr: Ck.Rule, n: Nat, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  match n:
    case 0n:
      Empty
    case 1n+(+p):
      Hits.fun(nr, p, ws, s, fs, g)

def Hits.wd(+nr: Ck.Rule, w: Nt.Wd, +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  match w:
    case Nt.Wd.flat{+ws, n}:
      Hits.at(nr, n, ws, s, fs, g)
    case _:
      Empty

def Hits(+nr: Ck.Rule, r: Nt.Res, +fs: P.Fs(), +g: P.Stop) -> Data:
  match r:
    case Nt.Res.ret{w, +s}:
      Hits.wd(nr, w, s, fs, g)
    case Nt.Res.trap{}:
      Empty
    case Nt.Res.more{}:
      Empty
    case Nt.Res.wrong{}:
      Empty

def one.word(+nr: Ck.Rule, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -G: Nt.Wd -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(nr, Nt.Res.word(w, f), fs, g), next: @+x: Nt.Wd -> Hits(nr, f(x), fs, g) -> G(x)) -> P.In.word(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.words(+nr: Ck.Rule, w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -G: List<&2, Nt.Wd> -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(nr, Nt.Res.words(w, f), fs, g), next: @+x: List<&2, Nt.Wd> -> Hits(nr, f(x), fs, g) -> G(x)) -> P.In.words(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.state(+nr: Ck.Rule, w: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -G: Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(nr, Nt.Res.state(w, f), fs, g), next: @+x: Nt.State -> Hits(nr, f(x), fs, g) -> G(x)) -> P.In.state(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.place(+nr: Ck.Rule, w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -G: Nt.Place -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(nr, Nt.Res.place(w, f), fs, g), next: @+x: Nt.Place -> Hits(nr, f(x), fs, g) -> G(x)) -> P.In.place(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.adr(+nr: Ck.Rule, w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -G: Nat -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(nr, Nt.Res.adr(w, f), fs, g), next: @+x: Nat -> Hits(nr, f(x), fs, g) -> G(x)) -> P.In.adr(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.code(+nr: Ck.Rule, w: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -G: Nt.Ins -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(nr, Nt.Res.code(w, f), fs, g), next: @+x: Nt.Ins -> Hits(nr, f(x), fs, g) -> G(x)) -> P.In.code(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.made(+nr: Ck.Rule, r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(nr, Nt.Res.made(r, f), fs, g), next: @+w: Nt.Wd -> @+s: Nt.State -> Hits(nr, f(w)(s), fs, g) -> G(w)(s)) -> P.In.made(r, G):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)(h)
    case Nt.Made.wrong{}:
      h

def one.then(+nr: Ck.Rule, r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(nr, Nt.Res.then(r, f), fs, g), next: @+w: Nt.Wd -> @+s: Nt.State -> Hits(nr, f(w)(s), fs, g) -> G(w)(s)) -> P.In.then(r, G):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)(h)
    case Nt.Res.trap{}:
      h
    case Nt.Res.wrong{}:
      h
    case Nt.Res.more{}:
      h

def one.need.if(+nr: Ck.Rule, b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, +e: {Nt.Test.run(Nt.Test.none{}, w, w) == b : Maybe<&2, Bool>}, h: Hits(nr, Lg.need.if(b, w, s, f), fs, g), next: @+w: Nt.Wd -> @+s: Nt.State -> Hits(nr, f(w)(s), fs, g) -> G(w)(s)) -> P.In.need(Nt.Res.ret{w, s}, G):
  match b:
    case Some{True{}}:
      Empty.absurd(P.In.need(Nt.Res.ret{w, s}, G), h)
    case Some{False{}}:
      (w, (s, ({==}, (e, next(w)(s)(h)))))
    case None{}:
      Empty.absurd(P.In.need(Nt.Res.ret{w, s}, G), h)

def one.need(+nr: Ck.Rule, r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(nr, Lg.need(r, f), fs, g), next: @+w: Nt.Wd -> @+s: Nt.State -> Hits(nr, f(w)(s), fs, g) -> G(w)(s)) -> P.In.need(r, G):
  match r:
    case Nt.Res.ret{+w, +s}:
      one.need.if(nr, Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, G, fs, g, {==}, h, next)
    case Nt.Res.trap{}:
      Empty.absurd(P.In.need(Nt.Res.trap{}, G), h)
    case Nt.Res.wrong{}:
      Empty.absurd(P.In.need(Nt.Res.wrong{}, G), h)
    case Nt.Res.more{}:
      Empty.absurd(P.In.need(Nt.Res.more{}, G), h)

def one.if(+nr: Ck.Rule, b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -k: Unit -> Nt.Res, -F: Unit -> Data, -G: Unit -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(nr, Nt.Res.if(b, f, k), fs, g), yes: Hits(nr, f(Unit{}), fs, g) -> F(Unit{}), no: Hits(nr, k(Unit{}), fs, g) -> G(Unit{})) -> P.In.if(b, F, G):
  match b:
    case Some{True{}}:
      yes(h)
    case Some{False{}}:
      no(h)
    case None{}:
      h

def one.fix(+nr: Ck.Rule, b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -k: Unit -> Nt.Res, -F: Nt.Wd -> Data, -G: Unit -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(nr, Nt.Res.fix(b, w, f, k), fs, g), yes: @+x: Nt.Wd -> Hits(nr, f(x), fs, g) -> F(x), no: Hits(nr, k(Unit{}), fs, g) -> G(Unit{})) -> P.In.fix(b, w, F, G):
  match b:
    case Some{True{}}:
      one.word(nr, w, f, F, fs, g, h, yes)
    case Some{False{}}:
      no(h)
    case None{}:
      h

def one.num(+nr: Ck.Rule, w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -G: Nat -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(nr, Nt.Res.num(w, f), fs, g), next: @+x: Nat -> Hits(nr, f(x), fs, g) -> G(x)) -> P.In.num(w, G):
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

def one.byte.n(+nr: Ck.Rule, n: Nat, +b: Word(n), -f: Word(8n) -> Nt.Res, -G: Word(8n) -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(nr, Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f), fs, g), next: @+x: Word(8n) -> Hits(nr, f(x), fs, g) -> G(x)) -> P.In.byte(Some{Nt.Wd.word{n, b}}, G):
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

def one.byte(+nr: Ck.Rule, w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -G: Word(8n) -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(nr, Nt.Res.byte(w, f), fs, g), next: @+x: Word(8n) -> Hits(nr, f(x), fs, g) -> G(x)) -> P.In.byte(w, G):
  match w:
    case Some{Nt.Wd.word{+n, +b}}:
      one.byte.n(nr, n, b, f, G, fs, g, h, next)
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

def named(+nr: Ck.Rule, +p: Nat, +x: Nt.Wd, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: Hits(nr, Lg.goto(p, x, ws, s), fs, g)) -> Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, fs, g, b => Pc.Passes(nr, p, b, ws, s, fs, g)))>:
  (+f, (a, k)) = h
  (f, (a, k))

def end(+nr: Ck.Rule, w: Maybe<&2, Nt.Wd>, +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: Hits(nr, Nt.Res.word(w, x => Lg.done(x, s)), fs, g)) -> Empty:
  match w:
    case Some{_}:
      h
    case None{}:
      h

def passes(+nr: Ck.Rule, n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: Hits(nr, Cs.Run(nr, n, c, ls, s, fs), fs, g)) -> Pc.Passes(nr, n, c, ls, s, fs, g):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      one.word(nr, Ck.State.exp(nr, s, e, ls), +w => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), fs, g, h, +w => hw => passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g, hw))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      one.if(nr, Ck.State.test(nr, s, o, x, y, ls), u => Cs.Run(nr, n0, a, ls, s, fs), u => Cs.Run(nr, n0, b, ls, s, fs), u => Pc.Passes(nr, n0, a, ls, s, fs, g), u => Pc.Passes(nr, n0, b, ls, s, fs, g), fs, g, h, k => passes(nr, n0, a, ls, s, fs, g, k), k => passes(nr, n0, b, ls, s, fs, g, k))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      one.words(nr, Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +ws => P.In.made(Ck.State.cell(nr, s, t, ws), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, h, +ws => hws => one.made(nr, Ck.State.cell(nr, s, t, ws), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, hws, +w => +s2 => l => passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      one.adr(nr, Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), +b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), +w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Cs.Run(nr, n0, d, ls, s2, fs))), +b => P.In.word(Ck.State.exp(nr, s, e, ls), +w => P.In.state(Ck.State.store(nr, s, b, w), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g))), fs, g, h, +b => hb => one.word(nr, Ck.State.exp(nr, s, e, ls), +w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Cs.Run(nr, n0, d, ls, s2, fs)), +w => P.In.state(Ck.State.store(nr, s, b, w), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g)), fs, g, hb, +w => hw => one.state(nr, Ck.State.store(nr, s, b, w), s2 => Cs.Run(nr, n0, d, ls, s2, fs), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g), fs, g, hw, +s2 => l => passes(nr, n0, d, ls, s2, fs, g, l))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      one.word(nr, Ck.State.exp(nr, s, e, ls), +w => Cs.Run(nr, n0, d, ls, Nt.State.set(s, i, w), fs), +w => Pc.Passes(nr, n0, d, ls, Nt.State.set(s, i, w), fs, g), fs, g, h, +w => hw => passes(nr, n0, d, ls, Nt.State.set(s, i, w), fs, g, hw))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      one.place(nr, Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), +q => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), +b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Cs.Run(nr, n0, d, ls, s2, fs))), +q => P.In.byte(Ck.State.exp(nr, s, e, ls), +b => P.In.state(Ck.State.put(nr, s, q, b), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g))), fs, g, h, +q => hq => one.byte(nr, Ck.State.exp(nr, s, e, ls), +b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Cs.Run(nr, n0, d, ls, s2, fs)), +b => P.In.state(Ck.State.put(nr, s, q, b), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g)), fs, g, hq, +b => hb => one.state(nr, Ck.State.put(nr, s, q, b), s2 => Cs.Run(nr, n0, d, ls, s2, fs), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g), fs, g, hb, +s2 => l => passes(nr, n0, d, ls, s2, fs, g, l))))
    case +n0 Nt.Ins.grow{+e, +d}:
      one.num(nr, Ck.State.exp(nr, s, e, ls), +k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => P.In.made(Nt.State.grow(s, k), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, h, +k => hk => one.made(nr, Nt.State.grow(s, k), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, hk, +w => +s2 => l => passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      one.num(nr, Ck.State.exp(nr, s, e, ls), +k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => P.In.made(Nt.State.flat.grow(s, k), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, h, +k => hk => one.made(nr, Nt.State.flat.grow(s, k), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, hk, +w => +s2 => l => passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      one.word(nr, Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), +w => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), fs, g, h, +w => hw => passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g, hw))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      one.word(nr, Ck.State.exp(nr, s, e, ls), +w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Cs.Run(nr, n0, d, ls, s2, fs)), +w => P.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g)), fs, g, h, +w => hw => one.state(nr, Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Cs.Run(nr, n0, d, ls, s2, fs), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g), fs, g, hw, +s2 => l => passes(nr, n0, d, ls, s2, fs, g, l)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      h
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      one.words(nr, Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => P.In.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), fs, g, h, +ws => hws => one.code(nr, Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => P.In.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, hws, +b => hb => one.then(nr, Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, hb, +w => +s2 => l => passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, l))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      one.fix(nr, Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Cs.Run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, w => Pc.Passes(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty, fs, g, h, +w => k => passes(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k => k)
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      one.fix(nr, Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Lg.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), u => P.In.words(Ck.State.exps(nr, s, es, ls), +ws => P.In.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => P.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), fs, g, h, +w => k => passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k0 => one.words(nr, Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Lg.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => P.In.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => P.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), fs, g, k0, +ws => hws => one.code(nr, Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Lg.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => P.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, hws, +b => hb => one.need(nr, Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, hb, +w => +s2 => l => passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))))
    case 0n Nt.Ins.jump{+f, +es}:
      h
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      one.words(nr, Ck.State.exps(nr, s, es, ls), +ws => Lg.jump(p, f, ws, s), +ws => Pc.Enter(nr, p, f, ws, s, fs, g, b => Pc.Passes(nr, p, b, ws, s, fs, g)), fs, g, h, +ws => k => k)
    case 0n Nt.Ins.goto{+i, +es}:
      h
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      one.words(nr, Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.word(Ck.State.exp(nr, s, i, ls), x => Lg.goto(p, x, ws, s)), +ws => P.In.word(Ck.State.exp(nr, s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, fs, g, b => Pc.Passes(nr, p, b, ws, s, fs, g)))>), fs, g, h, +ws => k => one.word(nr, Ck.State.exp(nr, s, i, ls), x => Lg.goto(p, x, ws, s), x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, fs, g, b => Pc.Passes(nr, p, b, ws, s, fs, g)))>, fs, g, k, +x => l => named(nr, p, x, ws, s, fs, g, l)))
    case 0n Nt.Ins.ret{+e}:
      end(nr, Ck.State.exp(nr, s, e, ls), s, fs, g, h)
    case 0n Nt.Ins.trap{}:
      h
    case 1n+(+p) Nt.Ins.ret{+e}:
      end(nr, Ck.State.exp(nr, s, e, ls), s, fs, g, h)
    case 1n+(+p) Nt.Ins.trap{}:
      h
