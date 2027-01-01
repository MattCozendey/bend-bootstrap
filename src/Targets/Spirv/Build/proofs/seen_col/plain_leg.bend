# leg.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/passes.bend as P
import ./plain_passes.bend as P0
import ../../../../../Compiler/Native/proofs/leg.bend as Me0
import ../../../../../Compiler/Native/proofs/checked.bend as Ck

def Last.goto(+own9: Gv9.Low, +p: Nat, us: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  match us:
    case Con{x, +ws}:
      Nt.Res.goto(Ck.Plain.named(Gv9.rule(own9), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Gv9.Ins.run(own9, p, b, ws, s, fs))
    case Nil{}:
      Nt.Res.wrong{}

def Last.head(+own9: Gv9.Low, w: Nt.Wd, +p: Nat, +us: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  match w:
    case Nt.Wd.fun{f}:
      P0.Fn.at(own9, p, f, us, s, fs)
    case Nt.Wd.none{}:
      Last.goto(own9, p, us, s, fs)
    case _:
      Nt.Res.wrong{}

def Last.fun(+own9: Gv9.Low, +p: Nat, ws: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  match ws:
    case Con{w, +us}:
      Last.head(own9, w, p, us, s, fs)
    case Nil{}:
      Nt.Res.wrong{}

def Last.at(+own9: Gv9.Low, n: Nat, ws: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  match n:
    case 0n:
      Me0.Last.word(ws, s)
    case 1n+(+p):
      Last.fun(own9, p, ws, s, fs)

def Last.wd(+own9: Gv9.Low, w: Nt.Wd, +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  match w:
    case Nt.Wd.flat{ws, n}:
      Last.at(own9, n, ws, s, fs)
    case _:
      Nt.Res.wrong{}

def Last(+own9: Gv9.Low, r: Nt.Res, +fs: P.Fs()) -> Nt.Res:
  match r:
    case Nt.Res.ret{w, +s}:
      Last.wd(own9, w, s, fs)
    case Nt.Res.trap{}:
      Nt.Res.trap{}
    case Nt.Res.more{}:
      Nt.Res.more{}
    case Nt.Res.wrong{}:
      Nt.Res.wrong{}

def Ends(+own9: Gv9.Low, +fs: P.Fs(), a: Nt.Res, r: Nt.Res) -> Data:
  {a == Last(own9, r, fs) : Nt.Res}

def two.word(+own9: Gv9.Low, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.Wd -> Ends(own9, fs, f(x), g(x))) -> Ends(own9, fs, Nt.Res.word(w, f), Nt.Res.word(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.words(+own9: Gv9.Low, w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, +fs: P.Fs(), next: @+x: List<&2, Nt.Wd> -> Ends(own9, fs, f(x), g(x))) -> Ends(own9, fs, Nt.Res.words(w, f), Nt.Res.words(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.state(+own9: Gv9.Low, w: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.State -> Ends(own9, fs, f(x), g(x))) -> Ends(own9, fs, Nt.Res.state(w, f), Nt.Res.state(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.place(+own9: Gv9.Low, w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.Place -> Ends(own9, fs, f(x), g(x))) -> Ends(own9, fs, Nt.Res.place(w, f), Nt.Res.place(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.adr(+own9: Gv9.Low, w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, +fs: P.Fs(), next: @+x: Nat -> Ends(own9, fs, f(x), g(x))) -> Ends(own9, fs, Nt.Res.adr(w, f), Nt.Res.adr(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.code(+own9: Gv9.Low, w: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.Ins -> Ends(own9, fs, f(x), g(x))) -> Ends(own9, fs, Nt.Res.code(w, f), Nt.Res.code(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.made(+own9: Gv9.Low, r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: @+w: Nt.Wd -> @+s: Nt.State -> Ends(own9, fs, f(w)(s), g(w)(s))) -> Ends(own9, fs, Nt.Res.made(r, f), Nt.Res.made(r, g)):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)
    case Nt.Made.wrong{}:
      {==}

def two.then(+own9: Gv9.Low, r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: @+w: Nt.Wd -> @+s: Nt.State -> Ends(own9, fs, f(w)(s), g(w)(s))) -> Ends(own9, fs, Nt.Res.then(r, f), Nt.Res.then(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def two.need.if(+own9: Gv9.Low, b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: Ends(own9, fs, f(w)(s), g(w)(s))) -> Ends(own9, fs, Nt.Res.need.if(b, w, s, f), Me0.need.if(b, w, s, g)):
  match b:
    case Some{True{}}:
      {==}
    case Some{False{}}:
      next
    case None{}:
      {==}

def two.need(+own9: Gv9.Low, r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: @+w: Nt.Wd -> @+s: Nt.State -> Ends(own9, fs, f(w)(s), g(w)(s))) -> Ends(own9, fs, Nt.Res.need(r, f), Me0.need(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      two.need.if(own9, Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, g, fs, next(w)(s))
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def two.if(+own9: Gv9.Low, b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -F: Unit -> Nt.Res, -G: Unit -> Nt.Res, +fs: P.Fs(), yes: Ends(own9, fs, f(Unit{}), F(Unit{})), no: Ends(own9, fs, g(Unit{}), G(Unit{}))) -> Ends(own9, fs, Nt.Res.if(b, f, g), Nt.Res.if(b, F, G)):
  match b:
    case Some{True{}}:
      yes
    case Some{False{}}:
      no
    case None{}:
      {==}

def two.fix(+own9: Gv9.Low, b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -F: Nt.Wd -> Nt.Res, -G: Unit -> Nt.Res, +fs: P.Fs(), yes: @+x: Nt.Wd -> Ends(own9, fs, f(x), F(x)), no: Ends(own9, fs, g(Unit{}), G(Unit{}))) -> Ends(own9, fs, Nt.Res.fix(b, w, f, g), Nt.Res.fix(b, w, F, G)):
  match b:
    case Some{True{}}:
      two.word(own9, w, f, F, fs, yes)
    case Some{False{}}:
      no
    case None{}:
      {==}

def two.num(+own9: Gv9.Low, w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, +fs: P.Fs(), next: @+x: Nat -> Ends(own9, fs, f(x), g(x))) -> Ends(own9, fs, Nt.Res.num(w, f), Nt.Res.num(w, g)):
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

def two.byte.n(+own9: Gv9.Low, n: Nat, +b: Word(n), -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, +fs: P.Fs(), next: @+x: Word(8n) -> Ends(own9, fs, f(x), g(x))) -> Ends(own9, fs, Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f), Nt.Res.byte(Some{Nt.Wd.word{n, b}}, g)):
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

def two.byte(+own9: Gv9.Low, w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, +fs: P.Fs(), next: @+x: Word(8n) -> Ends(own9, fs, f(x), g(x))) -> Ends(own9, fs, Nt.Res.byte(w, f), Nt.Res.byte(w, g)):
  match w:
    case Some{Nt.Wd.word{+n, +b}}:
      two.byte.n(own9, n, b, f, g, fs, next)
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

def last(+own9: Gv9.Low, n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Ends(own9, fs, Gv9.Ins.run(own9, n, c, ls, s, fs), Gv9.Leg.run(own9, n, c, ls, s, fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      two.word(own9, Gv9.State.exp(own9, s, e, ls), w => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Gv9.Leg.run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs), fs, +w => last(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      two.if(own9, Gv9.State.test(own9, s, o, x, y, ls), _ => Gv9.Ins.run(own9, n0, a, ls, s, fs), _ => Gv9.Ins.run(own9, n0, b, ls, s, fs), _ => Gv9.Leg.run(own9, n0, a, ls, s, fs), _ => Gv9.Leg.run(own9, n0, b, ls, s, fs), fs, last(own9, n0, a, ls, s, fs), last(own9, n0, b, ls, s, fs))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      two.words(own9, Gv9.State.exps(own9, s, es, ls), ws => Nt.Res.made(Gv9.State.cell(own9, s, t, ws), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Gv9.State.cell(own9, s, t, ws), w => s2 => Gv9.Leg.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +ws => two.made(own9, Gv9.State.cell(own9, s, t, ws), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Gv9.Leg.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      two.adr(own9, Nt.Wd.plus(Gv9.State.exp(own9, s, a, ls), i), b => Nt.Res.word(Gv9.State.exp(own9, s, e, ls), w => Nt.Res.state(Gv9.State.store(own9, s, b, w), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs))), b => Nt.Res.word(Gv9.State.exp(own9, s, e, ls), w => Nt.Res.state(Gv9.State.store(own9, s, b, w), s2 => Gv9.Leg.run(own9, n0, d, ls, s2, fs))), fs, +b => two.word(own9, Gv9.State.exp(own9, s, e, ls), w => Nt.Res.state(Gv9.State.store(own9, s, b, w), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs)), w => Nt.Res.state(Gv9.State.store(own9, s, b, w), s2 => Gv9.Leg.run(own9, n0, d, ls, s2, fs)), fs, +w => two.state(own9, Gv9.State.store(own9, s, b, w), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs), s2 => Gv9.Leg.run(own9, n0, d, ls, s2, fs), fs, +s2 => last(own9, n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      two.word(own9, Gv9.State.exp(own9, s, e, ls), w => Gv9.Ins.run(own9, n0, d, ls, Nt.State.set(s, i, w), fs), w => Gv9.Leg.run(own9, n0, d, ls, Nt.State.set(s, i, w), fs), fs, +w => last(own9, n0, d, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      two.place(own9, Nt.Wd.place(Gv9.State.exp(own9, s, a, ls), Gv9.State.exp(own9, s, x, ls)), q => Nt.Res.byte(Gv9.State.exp(own9, s, e, ls), b => Nt.Res.state(Gv9.State.put(own9, s, q, b), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs))), q => Nt.Res.byte(Gv9.State.exp(own9, s, e, ls), b => Nt.Res.state(Gv9.State.put(own9, s, q, b), s2 => Gv9.Leg.run(own9, n0, d, ls, s2, fs))), fs, +q => two.byte(own9, Gv9.State.exp(own9, s, e, ls), b => Nt.Res.state(Gv9.State.put(own9, s, q, b), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs)), b => Nt.Res.state(Gv9.State.put(own9, s, q, b), s2 => Gv9.Leg.run(own9, n0, d, ls, s2, fs)), fs, +b => two.state(own9, Gv9.State.put(own9, s, q, b), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs), s2 => Gv9.Leg.run(own9, n0, d, ls, s2, fs), fs, +s2 => last(own9, n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.grow{+e, +d}:
      two.num(own9, Gv9.State.exp(own9, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Gv9.Leg.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +k => two.made(own9, Nt.State.grow(s, k), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Gv9.Leg.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      two.num(own9, Gv9.State.exp(own9, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Gv9.Leg.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +k => two.made(own9, Nt.State.flat.grow(s, k), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Gv9.Leg.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      two.word(own9, Nt.Flat.get(Nt.State.flat(s), Gv9.State.exp(own9, s, e, ls)), w => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Gv9.Leg.run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs), fs, +w => last(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      two.word(own9, Gv9.State.exp(own9, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, s, a, ls), w), s), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, s, a, ls), w), s), s2 => Gv9.Leg.run(own9, n0, d, ls, s2, fs)), fs, +w => two.state(own9, Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, s, a, ls), w), s), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs), s2 => Gv9.Leg.run(own9, n0, d, ls, s2, fs), fs, +s2 => last(own9, n0, d, ls, s2, fs)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      two.words(own9, Gv9.State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Gv9.Go(own9, p, Nt.Fn.rt{f}, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Gv9.Go(own9, p, Nt.Fn.rt{f}, b, ws, s, fs), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), fs, +ws => two.code(own9, Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Gv9.Go(own9, p, Nt.Fn.rt{f}, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => Nt.Res.then(Gv9.Go(own9, p, Nt.Fn.rt{f}, b, ws, s, fs), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +b => two.then(own9, Gv9.Go(own9, p, Nt.Fn.rt{f}, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      two.fix(own9, Gv9.State.test(own9, s, o, x, y, ls), Gv9.State.exp(own9, s, a, ls), w => Gv9.Ins.run(own9, 0n, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.more{}, w => Gv9.Leg.run(own9, 0n, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.more{}, fs, +w => last(own9, 0n, d, Nt.Wds.snoc(ls, w), s, fs), {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      two.fix(own9, Gv9.State.test(own9, s, o, x, y, ls), Gv9.State.exp(own9, s, a, ls), w => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.words(Gv9.State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.words(Gv9.State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Me0.need(Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), fs, +w => last(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), two.words(own9, Gv9.State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Me0.need(Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), fs, +ws => two.code(own9, Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Me0.need(Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +b => two.need(own9, Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{+f, +es}:
      {==}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      two.words(own9, Gv9.State.exps(own9, s, es, ls), +ws => P0.Fn.at(own9, p, f, ws, s, fs), +ws => Me0.jump(p, f, ws, s), fs, +ws => {==})
    case 0n Nt.Ins.goto{+i, +es}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      two.words(own9, Gv9.State.exps(own9, s, es, ls), +ws => Nt.Res.word(Gv9.State.exp(own9, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(Gv9.rule(own9), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Gv9.Ins.run(own9, p, b, ws, s, fs))), +ws => Nt.Res.word(Gv9.State.exp(own9, s, i, ls), x => Me0.goto(p, x, ws, s)), fs, +ws => two.word(own9, Gv9.State.exp(own9, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(Gv9.rule(own9), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Gv9.Ins.run(own9, p, b, ws, s, fs)), x => Me0.goto(p, x, ws, s), fs, +x => {==}))
    case 0n Nt.Ins.ret{+e}:
      two.word(own9, Gv9.State.exp(own9, s, e, ls), w => Nt.Res.ret{w, s}, w => Me0.done(w, s), fs, +w => {==})
    case 0n Nt.Ins.trap{}:
      {==}
    case 1n+_ Nt.Ins.ret{+e}:
      two.word(own9, Gv9.State.exp(own9, s, e, ls), w => Nt.Res.ret{w, s}, w => Me0.done(w, s), fs, +w => {==})
    case 1n+_ Nt.Ins.trap{}:
      {==}

def Found(+own9: Gv9.Low, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  P.Enter(p, f, ws, s, fs, g, b => P0.Passes(own9, p, b, ws, s, fs, g))

def Hits.goto(+own9: Gv9.Low, +p: Nat, us: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  match us:
    case Con{x, +ws}:
      Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Found(own9, p, f, ws, s, fs, g))>
    case Nil{}:
      Empty

def Hits.head(+own9: Gv9.Low, w: Nt.Wd, +p: Nat, +us: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  match w:
    case Nt.Wd.fun{+f}:
      Found(own9, p, f, us, s, fs, g)
    case Nt.Wd.none{}:
      Hits.goto(own9, p, us, s, fs, g)
    case _:
      Empty

def Hits.fun(+own9: Gv9.Low, +p: Nat, ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  match ws:
    case Con{w, +us}:
      Hits.head(own9, w, p, us, s, fs, g)
    case Nil{}:
      Empty

def Hits.at(+own9: Gv9.Low, n: Nat, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  match n:
    case 0n:
      Empty
    case 1n+(+p):
      Hits.fun(own9, p, ws, s, fs, g)

def Hits.wd(+own9: Gv9.Low, w: Nt.Wd, +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  match w:
    case Nt.Wd.flat{+ws, n}:
      Hits.at(own9, n, ws, s, fs, g)
    case _:
      Empty

def Hits(+own9: Gv9.Low, r: Nt.Res, +fs: P.Fs(), +g: P.Stop) -> Data:
  match r:
    case Nt.Res.ret{w, +s}:
      Hits.wd(own9, w, s, fs, g)
    case Nt.Res.trap{}:
      Empty
    case Nt.Res.more{}:
      Empty
    case Nt.Res.wrong{}:
      Empty

def one.word(+own9: Gv9.Low, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -G: Nt.Wd -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(own9, Nt.Res.word(w, f), fs, g), next: @+x: Nt.Wd -> Hits(own9, f(x), fs, g) -> G(x)) -> P.In.word(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.words(+own9: Gv9.Low, w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -G: List<&2, Nt.Wd> -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(own9, Nt.Res.words(w, f), fs, g), next: @+x: List<&2, Nt.Wd> -> Hits(own9, f(x), fs, g) -> G(x)) -> P.In.words(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.state(+own9: Gv9.Low, w: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -G: Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(own9, Nt.Res.state(w, f), fs, g), next: @+x: Nt.State -> Hits(own9, f(x), fs, g) -> G(x)) -> P.In.state(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.place(+own9: Gv9.Low, w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -G: Nt.Place -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(own9, Nt.Res.place(w, f), fs, g), next: @+x: Nt.Place -> Hits(own9, f(x), fs, g) -> G(x)) -> P.In.place(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.adr(+own9: Gv9.Low, w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -G: Nat -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(own9, Nt.Res.adr(w, f), fs, g), next: @+x: Nat -> Hits(own9, f(x), fs, g) -> G(x)) -> P.In.adr(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.code(+own9: Gv9.Low, w: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -G: Nt.Ins -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(own9, Nt.Res.code(w, f), fs, g), next: @+x: Nt.Ins -> Hits(own9, f(x), fs, g) -> G(x)) -> P.In.code(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.made(+own9: Gv9.Low, r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(own9, Nt.Res.made(r, f), fs, g), next: @+w: Nt.Wd -> @+s: Nt.State -> Hits(own9, f(w)(s), fs, g) -> G(w)(s)) -> P.In.made(r, G):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)(h)
    case Nt.Made.wrong{}:
      h

def one.then(+own9: Gv9.Low, r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(own9, Nt.Res.then(r, f), fs, g), next: @+w: Nt.Wd -> @+s: Nt.State -> Hits(own9, f(w)(s), fs, g) -> G(w)(s)) -> P.In.then(r, G):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)(h)
    case Nt.Res.trap{}:
      h
    case Nt.Res.wrong{}:
      h
    case Nt.Res.more{}:
      h

def one.need.if(+own9: Gv9.Low, b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, +e: {Nt.Test.run(Nt.Test.none{}, w, w) == b : Maybe<&2, Bool>}, h: Hits(own9, Me0.need.if(b, w, s, f), fs, g), next: @+w: Nt.Wd -> @+s: Nt.State -> Hits(own9, f(w)(s), fs, g) -> G(w)(s)) -> P.In.need(Nt.Res.ret{w, s}, G):
  match b:
    case Some{True{}}:
      Empty.absurd(P.In.need(Nt.Res.ret{w, s}, G), h)
    case Some{False{}}:
      (w, (s, ({==}, (e, next(w)(s)(h)))))
    case None{}:
      Empty.absurd(P.In.need(Nt.Res.ret{w, s}, G), h)

def one.need(+own9: Gv9.Low, r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(own9, Me0.need(r, f), fs, g), next: @+w: Nt.Wd -> @+s: Nt.State -> Hits(own9, f(w)(s), fs, g) -> G(w)(s)) -> P.In.need(r, G):
  match r:
    case Nt.Res.ret{+w, +s}:
      one.need.if(own9, Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, G, fs, g, {==}, h, next)
    case Nt.Res.trap{}:
      Empty.absurd(P.In.need(Nt.Res.trap{}, G), h)
    case Nt.Res.wrong{}:
      Empty.absurd(P.In.need(Nt.Res.wrong{}, G), h)
    case Nt.Res.more{}:
      Empty.absurd(P.In.need(Nt.Res.more{}, G), h)

def one.if(+own9: Gv9.Low, b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -k: Unit -> Nt.Res, -F: Unit -> Data, -G: Unit -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(own9, Nt.Res.if(b, f, k), fs, g), yes: Hits(own9, f(Unit{}), fs, g) -> F(Unit{}), no: Hits(own9, k(Unit{}), fs, g) -> G(Unit{})) -> P.In.if(b, F, G):
  match b:
    case Some{True{}}:
      yes(h)
    case Some{False{}}:
      no(h)
    case None{}:
      h

def one.fix(+own9: Gv9.Low, b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -k: Unit -> Nt.Res, -F: Nt.Wd -> Data, -G: Unit -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(own9, Nt.Res.fix(b, w, f, k), fs, g), yes: @+x: Nt.Wd -> Hits(own9, f(x), fs, g) -> F(x), no: Hits(own9, k(Unit{}), fs, g) -> G(Unit{})) -> P.In.fix(b, w, F, G):
  match b:
    case Some{True{}}:
      one.word(own9, w, f, F, fs, g, h, yes)
    case Some{False{}}:
      no(h)
    case None{}:
      h

def one.num(+own9: Gv9.Low, w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -G: Nat -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(own9, Nt.Res.num(w, f), fs, g), next: @+x: Nat -> Hits(own9, f(x), fs, g) -> G(x)) -> P.In.num(w, G):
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

def one.byte.n(+own9: Gv9.Low, n: Nat, +b: Word(n), -f: Word(8n) -> Nt.Res, -G: Word(8n) -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(own9, Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f), fs, g), next: @+x: Word(8n) -> Hits(own9, f(x), fs, g) -> G(x)) -> P.In.byte(Some{Nt.Wd.word{n, b}}, G):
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

def one.byte(+own9: Gv9.Low, w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -G: Word(8n) -> Data, +fs: P.Fs(), +g: P.Stop, h: Hits(own9, Nt.Res.byte(w, f), fs, g), next: @+x: Word(8n) -> Hits(own9, f(x), fs, g) -> G(x)) -> P.In.byte(w, G):
  match w:
    case Some{Nt.Wd.word{+n, +b}}:
      one.byte.n(own9, n, b, f, G, fs, g, h, next)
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

def named(+own9: Gv9.Low, +p: Nat, +x: Nt.Wd, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: Hits(own9, Me0.goto(p, x, ws, s), fs, g)) -> Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, b => P0.Passes(own9, p, b, ws, s, fs, g)))>:
  (+f, (a, k)) = h
  (f, (a, k))

def end(+own9: Gv9.Low, w: Maybe<&2, Nt.Wd>, +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: Hits(own9, Nt.Res.word(w, x => Me0.done(x, s)), fs, g)) -> Empty:
  match w:
    case Some{_}:
      h
    case None{}:
      h

def passes(+own9: Gv9.Low, n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: Hits(own9, Gv9.Leg.run(own9, n, c, ls, s, fs), fs, g)) -> P0.Passes(own9, n, c, ls, s, fs, g):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      one.word(own9, Gv9.State.exp(own9, s, e, ls), +w => Gv9.Leg.run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => P0.Passes(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), fs, g, h, +w => hw => passes(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs, g, hw))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      one.if(own9, Gv9.State.test(own9, s, o, x, y, ls), u => Gv9.Leg.run(own9, n0, a, ls, s, fs), u => Gv9.Leg.run(own9, n0, b, ls, s, fs), u => P0.Passes(own9, n0, a, ls, s, fs, g), u => P0.Passes(own9, n0, b, ls, s, fs, g), fs, g, h, k => passes(own9, n0, a, ls, s, fs, g, k), k => passes(own9, n0, b, ls, s, fs, g, k))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      one.words(own9, Gv9.State.exps(own9, s, es, ls), +ws => Nt.Res.made(Gv9.State.cell(own9, s, t, ws), w => s2 => Gv9.Leg.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +ws => P.In.made(Gv9.State.cell(own9, s, t, ws), w => s2 => P0.Passes(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, h, +ws => hws => one.made(own9, Gv9.State.cell(own9, s, t, ws), w => s2 => Gv9.Leg.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P0.Passes(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, hws, +w => +s2 => l => passes(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      one.adr(own9, Nt.Wd.plus(Gv9.State.exp(own9, s, a, ls), i), +b => Nt.Res.word(Gv9.State.exp(own9, s, e, ls), +w => Nt.Res.state(Gv9.State.store(own9, s, b, w), s2 => Gv9.Leg.run(own9, n0, d, ls, s2, fs))), +b => P.In.word(Gv9.State.exp(own9, s, e, ls), +w => P.In.state(Gv9.State.store(own9, s, b, w), s2 => P0.Passes(own9, n0, d, ls, s2, fs, g))), fs, g, h, +b => hb => one.word(own9, Gv9.State.exp(own9, s, e, ls), +w => Nt.Res.state(Gv9.State.store(own9, s, b, w), s2 => Gv9.Leg.run(own9, n0, d, ls, s2, fs)), +w => P.In.state(Gv9.State.store(own9, s, b, w), s2 => P0.Passes(own9, n0, d, ls, s2, fs, g)), fs, g, hb, +w => hw => one.state(own9, Gv9.State.store(own9, s, b, w), s2 => Gv9.Leg.run(own9, n0, d, ls, s2, fs), s2 => P0.Passes(own9, n0, d, ls, s2, fs, g), fs, g, hw, +s2 => l => passes(own9, n0, d, ls, s2, fs, g, l))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      one.word(own9, Gv9.State.exp(own9, s, e, ls), +w => Gv9.Leg.run(own9, n0, d, ls, Nt.State.set(s, i, w), fs), +w => P0.Passes(own9, n0, d, ls, Nt.State.set(s, i, w), fs, g), fs, g, h, +w => hw => passes(own9, n0, d, ls, Nt.State.set(s, i, w), fs, g, hw))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      one.place(own9, Nt.Wd.place(Gv9.State.exp(own9, s, a, ls), Gv9.State.exp(own9, s, x, ls)), +q => Nt.Res.byte(Gv9.State.exp(own9, s, e, ls), +b => Nt.Res.state(Gv9.State.put(own9, s, q, b), s2 => Gv9.Leg.run(own9, n0, d, ls, s2, fs))), +q => P.In.byte(Gv9.State.exp(own9, s, e, ls), +b => P.In.state(Gv9.State.put(own9, s, q, b), s2 => P0.Passes(own9, n0, d, ls, s2, fs, g))), fs, g, h, +q => hq => one.byte(own9, Gv9.State.exp(own9, s, e, ls), +b => Nt.Res.state(Gv9.State.put(own9, s, q, b), s2 => Gv9.Leg.run(own9, n0, d, ls, s2, fs)), +b => P.In.state(Gv9.State.put(own9, s, q, b), s2 => P0.Passes(own9, n0, d, ls, s2, fs, g)), fs, g, hq, +b => hb => one.state(own9, Gv9.State.put(own9, s, q, b), s2 => Gv9.Leg.run(own9, n0, d, ls, s2, fs), s2 => P0.Passes(own9, n0, d, ls, s2, fs, g), fs, g, hb, +s2 => l => passes(own9, n0, d, ls, s2, fs, g, l))))
    case +n0 Nt.Ins.grow{+e, +d}:
      one.num(own9, Gv9.State.exp(own9, s, e, ls), +k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Gv9.Leg.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => P.In.made(Nt.State.grow(s, k), w => s2 => P0.Passes(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, h, +k => hk => one.made(own9, Nt.State.grow(s, k), w => s2 => Gv9.Leg.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P0.Passes(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, hk, +w => +s2 => l => passes(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      one.num(own9, Gv9.State.exp(own9, s, e, ls), +k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Gv9.Leg.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => P.In.made(Nt.State.flat.grow(s, k), w => s2 => P0.Passes(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, h, +k => hk => one.made(own9, Nt.State.flat.grow(s, k), w => s2 => Gv9.Leg.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P0.Passes(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, hk, +w => +s2 => l => passes(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      one.word(own9, Nt.Flat.get(Nt.State.flat(s), Gv9.State.exp(own9, s, e, ls)), +w => Gv9.Leg.run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => P0.Passes(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), fs, g, h, +w => hw => passes(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs, g, hw))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      one.word(own9, Gv9.State.exp(own9, s, e, ls), +w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, s, a, ls), w), s), s2 => Gv9.Leg.run(own9, n0, d, ls, s2, fs)), +w => P.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, s, a, ls), w), s), s2 => P0.Passes(own9, n0, d, ls, s2, fs, g)), fs, g, h, +w => hw => one.state(own9, Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, s, a, ls), w), s), s2 => Gv9.Leg.run(own9, n0, d, ls, s2, fs), s2 => P0.Passes(own9, n0, d, ls, s2, fs, g), fs, g, hw, +s2 => l => passes(own9, n0, d, ls, s2, fs, g, l)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      h
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      one.words(own9, Gv9.State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Gv9.Go(own9, p, Nt.Fn.rt{f}, b, ws, s, fs), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => P.In.then(Gv9.Go(own9, p, Nt.Fn.rt{f}, b, ws, s, fs), w => s2 => P0.Passes(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), fs, g, h, +ws => hws => one.code(own9, Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Gv9.Go(own9, p, Nt.Fn.rt{f}, b, ws, s, fs), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => P.In.then(Gv9.Go(own9, p, Nt.Fn.rt{f}, b, ws, s, fs), w => s2 => P0.Passes(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, hws, +b => hb => one.then(own9, Gv9.Go(own9, p, Nt.Fn.rt{f}, b, ws, s, fs), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P0.Passes(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, hb, +w => +s2 => l => passes(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, l))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      one.fix(own9, Gv9.State.test(own9, s, o, x, y, ls), Gv9.State.exp(own9, s, a, ls), w => Gv9.Leg.run(own9, 0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, w => P0.Passes(own9, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty, fs, g, h, +w => k => passes(own9, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k => k)
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      one.fix(own9, Gv9.State.test(own9, s, o, x, y, ls), Gv9.State.exp(own9, s, a, ls), w => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.words(Gv9.State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Me0.need(Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => P0.Passes(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), u => P.In.words(Gv9.State.exps(own9, s, es, ls), +ws => P.In.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => P.In.need(Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => P0.Passes(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), fs, g, h, +w => k => passes(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k0 => one.words(own9, Gv9.State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Me0.need(Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => P.In.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => P.In.need(Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => P0.Passes(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), fs, g, k0, +ws => hws => one.code(own9, Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Me0.need(Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => P.In.need(Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => P0.Passes(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, hws, +b => hb => one.need(own9, Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P0.Passes(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, hb, +w => +s2 => l => passes(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))))
    case 0n Nt.Ins.jump{+f, +es}:
      h
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      one.words(own9, Gv9.State.exps(own9, s, es, ls), +ws => Me0.jump(p, f, ws, s), +ws => P.Enter(p, f, ws, s, fs, g, b => P0.Passes(own9, p, b, ws, s, fs, g)), fs, g, h, +ws => k => k)
    case 0n Nt.Ins.goto{+i, +es}:
      h
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      one.words(own9, Gv9.State.exps(own9, s, es, ls), +ws => Nt.Res.word(Gv9.State.exp(own9, s, i, ls), x => Me0.goto(p, x, ws, s)), +ws => P.In.word(Gv9.State.exp(own9, s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, b => P0.Passes(own9, p, b, ws, s, fs, g)))>), fs, g, h, +ws => k => one.word(own9, Gv9.State.exp(own9, s, i, ls), x => Me0.goto(p, x, ws, s), x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, b => P0.Passes(own9, p, b, ws, s, fs, g)))>, fs, g, k, +x => l => named(own9, p, x, ws, s, fs, g, l)))
    case 0n Nt.Ins.ret{+e}:
      end(own9, Gv9.State.exp(own9, s, e, ls), s, fs, g, h)
    case 0n Nt.Ins.trap{}:
      h
    case 1n+(+p) Nt.Ins.ret{+e}:
      end(own9, Gv9.State.exp(own9, s, e, ls), s, fs, g, h)
    case 1n+(+p) Nt.Ins.trap{}:
      h
