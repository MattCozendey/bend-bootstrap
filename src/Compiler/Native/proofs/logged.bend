# A run up to its first jump, with the frames that it makes
# =========================================================
#
# run is Leg.run of ./leg.bend, and when it ends with a jump, its result begins with the address of each frame that it made, from the first one on (Logs). FACT strip: without them it is Leg.run. So what the lemmas on blocks say of a
# run can also say where its frames are. Made by handover/inside/logged.py

import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt
import ./passes.bend as P
import ./leg.bend as Leg

def Adr(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.ptr{_, _, a, _}:
      a
    case _:
      0n

def Note.at(+n: Nat, +a: Nat, +ws: P.Wds()) -> Nt.Wd:
  match n:
    case 0n:
      Nt.Wd.flat{ws, 0n}
    case 1n+(+p):
      Nt.Wd.flat{Con{Nt.Wd.adr{a}, ws}, 1n+p}

def Note.wd(w: Nt.Wd, +a: Nat) -> Nt.Wd:
  match w:
    case Nt.Wd.flat{+ws, +n}:
      Note.at(n, a, ws)
    case w0:
      w0

# the address a before a jump
def Note(r: Nt.Res, +a: Nat) -> Nt.Res:
  match r:
    case Nt.Res.ret{w, s}:
      Nt.Res.ret{Note.wd(w, a), s}
    case r0:
      r0

def Log(t: Nt.Cell, +w: Nt.Wd, r: Nt.Res) -> Nt.Res:
  match t:
    case Nt.Cell.frame{}:
      Note(r, Adr(w))
    case _:
      r

def Logs(as: List<&2, Nat>, +r: Nt.Res) -> Nt.Res:
  match as:
    case Nil{}:
      r
    case Con{+a, rest}:
      Note(Logs(rest, r), a)

def run(n: Nat, c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match n c:
    case +n0 Nt.Ins.let{e, d}:
      Nt.Res.word(Nt.State.exp(s, e, ls), w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{o, x, y, h, m}:
      Nt.Res.if(Nt.State.test(s, o, x, y, ls), u => run(n0, h, ls, s, fs), u => run(n0, m, ls, s, fs))
    case +n0 Nt.Ins.cell{+t, es, d}:
      Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), +w => s2 => Log(t, w, run(n0, d, Nt.Wds.snoc(ls, w), s2, fs))))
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
          Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{_, _}:
      Nt.Res.more{}
    case 1n+(+p) Nt.Ins.jump{+f, es}:
      Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Leg.jump(p, f, ws, s))
    case 0n Nt.Ins.goto{_, _}:
      Nt.Res.more{}
    case 1n+(+p) Nt.Ins.goto{i, es}:
      Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Leg.goto(p, x, ws, s)))
    case _ Nt.Ins.ret{e}:
      Nt.Res.word(Nt.State.exp(s, e, ls), w => Leg.done(w, s))
    case _ Nt.Ins.trap{}:
      Nt.Res.trap{}

# Without the addresses
# ---------------------

def Strip.ws(ws: P.Wds()) -> P.Wds():
  match ws:
    case Con{Nt.Wd.adr{_}, rest}:
      Strip.ws(rest)
    case ws0:
      ws0

def Strip.at(+n: Nat, +ws: P.Wds()) -> P.Wds():
  match n:
    case 0n:
      ws
    case 1n+_:
      Strip.ws(ws)

def Strip.wd(w: Nt.Wd) -> Nt.Wd:
  match w:
    case Nt.Wd.flat{+ws, +n}:
      Nt.Wd.flat{Strip.at(n, ws), n}
    case w0:
      w0

def Strip(r: Nt.Res) -> Nt.Res:
  match r:
    case Nt.Res.ret{w, s}:
      Nt.Res.ret{Strip.wd(w), s}
    case r0:
      r0

def strip.at(n: Nat, +a: Nat, +ws: P.Wds()) -> {Strip.wd(Note.at(n, a, ws)) == Nt.Wd.flat{Strip.at(n, ws), n} : Nt.Wd}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      {==}

def strip.wd(w: Nt.Wd, +a: Nat) -> {Strip.wd(Note.wd(w, a)) == Strip.wd(w) : Nt.Wd}:
  match w:
    case Nt.Wd.flat{+ws, +n}:
      strip.at(n, a, ws)
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def strip.note(r: Nt.Res, +a: Nat) -> {Strip(Note(r, a)) == Strip(r) : Nt.Res}:
  match r:
    case Nt.Res.ret{+w, +s}:
      Equal.cong(Nt.Wd, Nt.Res, v => Nt.Res.ret{v, s}, Strip.wd(Note.wd(w, a)), Strip.wd(w), strip.wd(w, a))
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def strip.log(t: Nt.Cell, +w: Nt.Wd, +r: Nt.Res) -> {Strip(Log(t, w, r)) == Strip(r) : Nt.Res}:
  match t:
    case Nt.Cell.ctor{_, _}:
      {==}
    case Nt.Cell.pair{_}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.frame{}:
      strip.note(r, Adr(w))

def strip.logs(as: List<&2, Nat>, +r: Nt.Res) -> {Strip(Logs(as, r)) == Strip(r) : Nt.Res}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.trans(Nt.Res, Strip(Note(Logs(rest, r), a)), Strip(Logs(rest, r)), Strip(r), strip.note(Logs(rest, r), a), strip.logs(rest, r))

def Ends(-fs: P.Fs(), a: Nt.Res, r: Nt.Res) -> Data:
  {a == Strip(r) : Nt.Res}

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

def two.need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: Ends(fs, f(w)(s), g(w)(s))) -> Ends(fs, Leg.need.if(b, w, s, f), Leg.need.if(b, w, s, g)):
  match b:
    case Some{True{}}:
      {==}
    case Some{False{}}:
      next
    case None{}:
      {==}

def two.need(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: @+w: Nt.Wd -> @+s: Nt.State -> Ends(fs, f(w)(s), g(w)(s))) -> Ends(fs, Leg.need(r, f), Leg.need(r, g)):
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

# FACT: without the addresses this is the run up to its first jump
def strip(n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Ends(fs, Leg.run(n, c, ls, s, fs), run(n, c, ls, s, fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      two.word(Nt.State.exp(s, e, ls), w => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs), fs, +w => strip(n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      two.if(Nt.State.test(s, o, x, y, ls), _ => Leg.run(n0, a, ls, s, fs), _ => Leg.run(n0, b, ls, s, fs), _ => run(n0, a, ls, s, fs), _ => run(n0, b, ls, s, fs), fs, strip(n0, a, ls, s, fs), strip(n0, b, ls, s, fs))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      two.words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), +w => s2 => Log(t, w, run(n0, d, Nt.Wds.snoc(ls, w), s2, fs))), fs, +ws => two.made(Nt.State.cell(s, t, ws), w => s2 => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => s2 => Log(t, w, run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +w => +s2 => (%Equal.sym(Nt.Res, Strip(Log(t, w, run(n0, d, Nt.Wds.snoc(ls, w), s2, fs))), Strip(run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), strip.log(t, w, run(n0, d, Nt.Wds.snoc(ls, w), s2, fs))) : {Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs) == _ : Nt.Res}; strip(n0, d, Nt.Wds.snoc(ls, w), s2, fs))))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      two.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Leg.run(n0, d, ls, s2, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => run(n0, d, ls, s2, fs))), fs, +b => two.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Leg.run(n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => run(n0, d, ls, s2, fs)), fs, +w => two.state(Nt.State.store(s, b, w), s2 => Leg.run(n0, d, ls, s2, fs), s2 => run(n0, d, ls, s2, fs), fs, +s2 => strip(n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      two.word(Nt.State.exp(s, e, ls), w => Leg.run(n0, d, ls, Nt.State.set(s, i, w), fs), w => run(n0, d, ls, Nt.State.set(s, i, w), fs), fs, +w => strip(n0, d, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      two.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Leg.run(n0, d, ls, s2, fs))), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => run(n0, d, ls, s2, fs))), fs, +q => two.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Leg.run(n0, d, ls, s2, fs)), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => run(n0, d, ls, s2, fs)), fs, +b => two.state(Nt.State.put(s, q, b), s2 => Leg.run(n0, d, ls, s2, fs), s2 => run(n0, d, ls, s2, fs), fs, +s2 => strip(n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.grow{+e, +d}:
      two.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +k => two.made(Nt.State.grow(s, k), w => s2 => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => strip(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      two.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +k => two.made(Nt.State.flat.grow(s, k), w => s2 => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => strip(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      two.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs), fs, +w => strip(n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      two.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Leg.run(n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => run(n0, d, ls, s2, fs)), fs, +w => two.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Leg.run(n0, d, ls, s2, fs), s2 => run(n0, d, ls, s2, fs), fs, +s2 => strip(n0, d, ls, s2, fs)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      two.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), fs, +ws => two.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +b => two.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => strip(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      two.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Leg.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.more{}, w => run(0n, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.more{}, fs, +w => strip(0n, d, Nt.Wds.snoc(ls, w), s, fs), {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      two.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), fs, +w => strip(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), two.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), fs, +ws => two.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +b => two.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => strip(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{+f, +es}:
      {==}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      two.words(Nt.State.exps(s, es, ls), +ws => Leg.jump(p, f, ws, s), +ws => Leg.jump(p, f, ws, s), fs, +ws => {==})
    case 0n Nt.Ins.goto{+i, +es}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      two.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Leg.goto(p, x, ws, s)), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Leg.goto(p, x, ws, s)), fs, +ws => two.word(Nt.State.exp(s, i, ls), x => Leg.goto(p, x, ws, s), x => Leg.goto(p, x, ws, s), fs, +x => {==}))
    case 0n Nt.Ins.ret{+e}:
      two.word(Nt.State.exp(s, e, ls), w => Leg.done(w, s), w => Leg.done(w, s), fs, +w => {==})
    case 0n Nt.Ins.trap{}:
      {==}
    case 1n+_ Nt.Ins.ret{+e}:
      two.word(Nt.State.exp(s, e, ls), w => Leg.done(w, s), w => Leg.done(w, s), fs, +w => {==})
    case 1n+_ Nt.Ins.trap{}:
      {==}

# The whole run
# -------------

def Last(r: Nt.Res, +fs: P.Fs()) -> Nt.Res:
  Leg.Last(Strip(r), fs)

def last(+n: Nat, +c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> {Nt.Ins.run(n, c, ls, s, fs) == Last(run(n, c, ls, s, fs), fs) : Nt.Res}:
  %strip(n, c, ls, s, fs) : {Nt.Ins.run(n, c, ls, s, fs) == Leg.Last(_, fs) : Nt.Res}
  Leg.last(n, c, ls, s, fs)
