# The way to the first jump, for a code that makes no frame
# ========================================================
#
# FACT passes: when a run comes to its first jump at the stop g, and the code makes no frame and calls only functions that make none (mute), it comes there under the rule that allows only the frames as. FACT hopped: the run of
# ../../../../Compiler/Native/proofs/hop.bend, without a rule, is Leg.run with the function that comes. Made by handover/inside/mute.py

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Runtime/proofs/lane_marked.bend as Mk
import ./lanes_last.bend as La
import ./lane_ruled.bend as Ru

def Adrs() -> Data:
  List<&2, Nat>

def Funs() -> Data:
  List<&2, Nt.Fun>

def Words() -> Data:
  List<&2, Nt.Wd>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Stills(+us: Adrs(), +fs: Funs()) -> Data:
  Ru.Stills(us, fs)

# the code c makes no frame before its last jump
def mute(c: Nt.Ins, +us: Adrs()) -> Bool:
  match c:
    case Nt.Ins.let{_, d}:
      mute(d, us)
    case Nt.Ins.if{_, _, _, h, m}:
      mute(h, us) && mute(m, us)
    case Nt.Ins.cell{t, _, d}:
      Bool.not(Mk.is_frame(t)) && mute(d, us)
    case Nt.Ins.call{u, _, d}:
      Ck.Among(us, u) && mute(d, us)
    case Nt.Ins.fix{_, _, _, _, u, _, d}:
      Ck.Among(us, u) && mute(d, us)
    case Nt.Ins.store{_, _, _, d}:
      mute(d, us)
    case Nt.Ins.set{_, _, d}:
      mute(d, us)
    case Nt.Ins.put{_, _, _, _}:
      False{}
    case Nt.Ins.grow{_, d}:
      mute(d, us)
    case Nt.Ins.flat_get{_, d}:
      mute(d, us)
    case Nt.Ins.flat_set{_, _, d}:
      mute(d, us)
    case Nt.Ins.flat_grow{_, d}:
      mute(d, us)
    case Nt.Ins.jump{_, _}:
      True{}
    case Nt.Ins.goto{_, _}:
      True{}
    case Nt.Ins.ret{_}:
      True{}
    case Nt.Ins.trap{}:
      True{}

# the run stops at the function f
def Now.found(+p: Nat, +f: Nt.Fn, +ws: Words(), +s: Nt.State, +fs: Funs(), +g: P.Stop) -> Data:
  Sigma<&2, &2, Nt.Ins, c => P.And({Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>}, {P.Stop{p, f, ws, s} == g : P.Stop})>

def Now.goto(+p: Nat, us: Words(), +s: Nt.State, +fs: Funs(), +g: P.Stop) -> Data:
  match us:
    case Con{x, +ws}:
      Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Now.found(p, f, ws, s, fs, g))>
    case Nil{}:
      Empty

def Now.head(w: Nt.Wd, +p: Nat, +us: Words(), +s: Nt.State, +fs: Funs(), +g: P.Stop) -> Data:
  match w:
    case Nt.Wd.fun{+f}:
      Now.found(p, f, us, s, fs, g)
    case Nt.Wd.none{}:
      Now.goto(p, us, s, fs, g)
    case _:
      Empty

def Now.fun(+p: Nat, ws: Words(), +s: Nt.State, +fs: Funs(), +g: P.Stop) -> Data:
  match ws:
    case Con{w, +us}:
      Now.head(w, p, us, s, fs, g)
    case Nil{}:
      Empty

def Now.at(n: Nat, +ws: Words(), +s: Nt.State, +fs: Funs(), +g: P.Stop) -> Data:
  match n:
    case 0n:
      Empty
    case 1n+(+p):
      Now.fun(p, ws, s, fs, g)

def Now.wd(w: Nt.Wd, +s: Nt.State, +fs: Funs(), +g: P.Stop) -> Data:
  match w:
    case Nt.Wd.flat{+ws, n}:
      Now.at(n, ws, s, fs, g)
    case _:
      Empty

def Now(r: Nt.Res, +fs: Funs(), +g: P.Stop) -> Data:
  match r:
    case Nt.Res.ret{w, +s}:
      Now.wd(w, s, fs, g)
    case Nt.Res.trap{}:
      Empty
    case Nt.Res.more{}:
      Empty
    case Nt.Res.wrong{}:
      Empty

def enter.of(+p: Nat, +f: Nt.Fn, +ws: Words(), +s: Nt.State, +fs: Funs(), +g: P.Stop, -P0: Nt.Ins -> Data, h: Now.found(p, f, ws, s, fs, g)) -> P.Enter(p, f, ws, s, fs, g, P0):
  (+c, (a, e)) = h
  (c, (a, (True{}, e)))

def goto.of(+p: Nat, x: Nt.Wd, +ws: Words(), +s: Nt.State, +fs: Funs(), +g: P.Stop, -P0: Nt.Ins -> Data, h: Now(Leg.goto(p, x, ws, s), fs, g)) -> Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, P0))>:
  (+f, (a, b)) = h
  (f, (a, enter.of(p, f, ws, s, fs, g, P0, b)))

# The steps
# ---------

def one.word(w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -G: Nt.Wd -> Data, +fs: P.Fs(), +g: P.Stop, h: Now(Nt.Res.word(w, f), fs, g), next: @+x: Nt.Wd -> Now(f(x), fs, g) -> G(x)) -> P.In.word(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.words(w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -G: List<&2, Nt.Wd> -> Data, +fs: P.Fs(), +g: P.Stop, h: Now(Nt.Res.words(w, f), fs, g), next: @+x: List<&2, Nt.Wd> -> Now(f(x), fs, g) -> G(x)) -> P.In.words(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.state(w: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -G: Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, h: Now(Nt.Res.state(w, f), fs, g), next: @+x: Nt.State -> Now(f(x), fs, g) -> G(x)) -> P.In.state(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.place(w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -G: Nt.Place -> Data, +fs: P.Fs(), +g: P.Stop, h: Now(Nt.Res.place(w, f), fs, g), next: @+x: Nt.Place -> Now(f(x), fs, g) -> G(x)) -> P.In.place(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.adr(w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -G: Nat -> Data, +fs: P.Fs(), +g: P.Stop, h: Now(Nt.Res.adr(w, f), fs, g), next: @+x: Nat -> Now(f(x), fs, g) -> G(x)) -> P.In.adr(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.code(w: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -G: Nt.Ins -> Data, +fs: P.Fs(), +g: P.Stop, h: Now(Nt.Res.code(w, f), fs, g), next: @+x: Nt.Ins -> Now(f(x), fs, g) -> G(x)) -> P.In.code(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.made(r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, h: Now(Nt.Res.made(r, f), fs, g), next: @+w: Nt.Wd -> @+s: Nt.State -> Now(f(w)(s), fs, g) -> G(w)(s)) -> P.In.made(r, G):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)(h)
    case Nt.Made.wrong{}:
      h

def one.then(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, h: Now(Nt.Res.then(r, f), fs, g), next: @+w: Nt.Wd -> @+s: Nt.State -> Now(f(w)(s), fs, g) -> G(w)(s)) -> P.In.then(r, G):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)(h)
    case Nt.Res.trap{}:
      h
    case Nt.Res.wrong{}:
      h
    case Nt.Res.more{}:
      h

def one.need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, +e: {Nt.Test.run(Nt.Test.none{}, w, w) == b : Maybe<&2, Bool>}, h: Now(Leg.need.if(b, w, s, f), fs, g), next: @+w: Nt.Wd -> @+s: Nt.State -> Now(f(w)(s), fs, g) -> G(w)(s)) -> P.In.need(Nt.Res.ret{w, s}, G):
  match b:
    case Some{True{}}:
      Empty.absurd(P.In.need(Nt.Res.ret{w, s}, G), h)
    case Some{False{}}:
      (w, (s, ({==}, (e, next(w)(s)(h)))))
    case None{}:
      Empty.absurd(P.In.need(Nt.Res.ret{w, s}, G), h)

def one.need(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: P.Fs(), +g: P.Stop, h: Now(Leg.need(r, f), fs, g), next: @+w: Nt.Wd -> @+s: Nt.State -> Now(f(w)(s), fs, g) -> G(w)(s)) -> P.In.need(r, G):
  match r:
    case Nt.Res.ret{+w, +s}:
      one.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, G, fs, g, {==}, h, next)
    case Nt.Res.trap{}:
      Empty.absurd(P.In.need(Nt.Res.trap{}, G), h)
    case Nt.Res.wrong{}:
      Empty.absurd(P.In.need(Nt.Res.wrong{}, G), h)
    case Nt.Res.more{}:
      Empty.absurd(P.In.need(Nt.Res.more{}, G), h)

def one.if(b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -k: Unit -> Nt.Res, -F: Unit -> Data, -G: Unit -> Data, +fs: P.Fs(), +g: P.Stop, h: Now(Nt.Res.if(b, f, k), fs, g), yes: Now(f(Unit{}), fs, g) -> F(Unit{}), no: Now(k(Unit{}), fs, g) -> G(Unit{})) -> P.In.if(b, F, G):
  match b:
    case Some{True{}}:
      yes(h)
    case Some{False{}}:
      no(h)
    case None{}:
      h

def one.fix(b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -k: Unit -> Nt.Res, -F: Nt.Wd -> Data, -G: Unit -> Data, +fs: P.Fs(), +g: P.Stop, h: Now(Nt.Res.fix(b, w, f, k), fs, g), yes: @+x: Nt.Wd -> Now(f(x), fs, g) -> F(x), no: Now(k(Unit{}), fs, g) -> G(Unit{})) -> P.In.fix(b, w, F, G):
  match b:
    case Some{True{}}:
      one.word(w, f, F, fs, g, h, yes)
    case Some{False{}}:
      no(h)
    case None{}:
      h

def one.num(w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -G: Nat -> Data, +fs: P.Fs(), +g: P.Stop, h: Now(Nt.Res.num(w, f), fs, g), next: @+x: Nat -> Now(f(x), fs, g) -> G(x)) -> P.In.num(w, G):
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

def one.byte.n(n: Nat, +b: Word(n), -f: Word(8n) -> Nt.Res, -G: Word(8n) -> Data, +fs: P.Fs(), +g: P.Stop, h: Now(Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f), fs, g), next: @+x: Word(8n) -> Now(f(x), fs, g) -> G(x)) -> P.In.byte(Some{Nt.Wd.word{n, b}}, G):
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

def one.byte(w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -G: Word(8n) -> Data, +fs: P.Fs(), +g: P.Stop, h: Now(Nt.Res.byte(w, f), fs, g), next: @+x: Word(8n) -> Now(f(x), fs, g) -> G(x)) -> P.In.byte(w, G):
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

def end(w: Maybe<&2, Nt.Wd>, +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: Now(Nt.Res.word(w, x => Leg.done(x, s)), fs, g)) -> Empty:
  match w:
    case Some{_}:
      h
    case None{}:
      h

def t.word(-w: Maybe<&2, Nt.Wd>, +v: Maybe<&2, Nt.Wd>, e: {w == v : Maybe<&2, Nt.Wd>}, -f: Nt.Wd -> Nt.Res, -G: Nt.Wd -> Data, +fs: Funs(), +g: P.Stop, h: Now(Nt.Res.word(v, f), fs, g), next: @+x: Nt.Wd -> Now(f(x), fs, g) -> G(x)) -> P.In.word(w, G):
  %Equal.sym(Maybe<&2, Nt.Wd>, w, v, e) : P.In.word(_, G)
  one.word(v, f, G, fs, g, h, next)

def t.words(-w: Maybe<&2, List<&2, Nt.Wd>>, +v: Maybe<&2, List<&2, Nt.Wd>>, e: {w == v : Maybe<&2, List<&2, Nt.Wd>>}, -f: List<&2, Nt.Wd> -> Nt.Res, -G: List<&2, Nt.Wd> -> Data, +fs: Funs(), +g: P.Stop, h: Now(Nt.Res.words(v, f), fs, g), next: @+x: List<&2, Nt.Wd> -> Now(f(x), fs, g) -> G(x)) -> P.In.words(w, G):
  %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, w, v, e) : P.In.words(_, G)
  one.words(v, f, G, fs, g, h, next)

def t.state(-w: Maybe<&2, Nt.State>, +v: Maybe<&2, Nt.State>, e: {w == v : Maybe<&2, Nt.State>}, -f: Nt.State -> Nt.Res, -G: Nt.State -> Data, +fs: Funs(), +g: P.Stop, h: Now(Nt.Res.state(v, f), fs, g), next: @+x: Nt.State -> Now(f(x), fs, g) -> G(x)) -> P.In.state(w, G):
  %Equal.sym(Maybe<&2, Nt.State>, w, v, e) : P.In.state(_, G)
  one.state(v, f, G, fs, g, h, next)

def t.place(-w: Maybe<&2, Nt.Place>, +v: Maybe<&2, Nt.Place>, e: {w == v : Maybe<&2, Nt.Place>}, -f: Nt.Place -> Nt.Res, -G: Nt.Place -> Data, +fs: Funs(), +g: P.Stop, h: Now(Nt.Res.place(v, f), fs, g), next: @+x: Nt.Place -> Now(f(x), fs, g) -> G(x)) -> P.In.place(w, G):
  %Equal.sym(Maybe<&2, Nt.Place>, w, v, e) : P.In.place(_, G)
  one.place(v, f, G, fs, g, h, next)

def t.adr(-w: Maybe<&2, Nat>, +v: Maybe<&2, Nat>, e: {w == v : Maybe<&2, Nat>}, -f: Nat -> Nt.Res, -G: Nat -> Data, +fs: Funs(), +g: P.Stop, h: Now(Nt.Res.adr(v, f), fs, g), next: @+x: Nat -> Now(f(x), fs, g) -> G(x)) -> P.In.adr(w, G):
  %Equal.sym(Maybe<&2, Nat>, w, v, e) : P.In.adr(_, G)
  one.adr(v, f, G, fs, g, h, next)

def t.num(-w: Maybe<&2, Nt.Wd>, +v: Maybe<&2, Nt.Wd>, e: {w == v : Maybe<&2, Nt.Wd>}, -f: Nat -> Nt.Res, -G: Nat -> Data, +fs: Funs(), +g: P.Stop, h: Now(Nt.Res.num(v, f), fs, g), next: @+x: Nat -> Now(f(x), fs, g) -> G(x)) -> P.In.num(w, G):
  %Equal.sym(Maybe<&2, Nt.Wd>, w, v, e) : P.In.num(_, G)
  one.num(v, f, G, fs, g, h, next)

def t.byte(-w: Maybe<&2, Nt.Wd>, +v: Maybe<&2, Nt.Wd>, e: {w == v : Maybe<&2, Nt.Wd>}, -f: Word(8n) -> Nt.Res, -G: Word(8n) -> Data, +fs: Funs(), +g: P.Stop, h: Now(Nt.Res.byte(v, f), fs, g), next: @+x: Word(8n) -> Now(f(x), fs, g) -> G(x)) -> P.In.byte(w, G):
  %Equal.sym(Maybe<&2, Nt.Wd>, w, v, e) : P.In.byte(_, G)
  one.byte(v, f, G, fs, g, h, next)

def t.made(-w: Nt.Made, +v: Nt.Made, e: {w == v : Nt.Made}, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: Funs(), +g: P.Stop, h: Now(Nt.Res.made(v, f), fs, g), next: @+x: Nt.Wd -> @+s: Nt.State -> Now(f(x)(s), fs, g) -> G(x)(s)) -> P.In.made(w, G):
  %Equal.sym(Nt.Made, w, v, e) : P.In.made(_, G)
  one.made(v, f, G, fs, g, h, next)

def t.then(-w: Nt.Res, +v: Nt.Res, e: {w == v : Nt.Res}, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: Funs(), +g: P.Stop, h: Now(Nt.Res.then(v, f), fs, g), next: @+x: Nt.Wd -> @+s: Nt.State -> Now(f(x)(s), fs, g) -> G(x)(s)) -> P.In.then(w, G):
  %Equal.sym(Nt.Res, w, v, e) : P.In.then(_, G)
  one.then(v, f, G, fs, g, h, next)

def t.need(-w: Nt.Res, +v: Nt.Res, e: {w == v : Nt.Res}, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: Funs(), +g: P.Stop, h: Now(Leg.need(v, f), fs, g), next: @+x: Nt.Wd -> @+s: Nt.State -> Now(f(x)(s), fs, g) -> G(x)(s)) -> P.In.need(w, G):
  %Equal.sym(Nt.Res, w, v, e) : P.In.need(_, G)
  one.need(v, f, G, fs, g, h, next)

def t.code(m: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -G: Nt.Ins -> Data, +fs: Funs(), +g: P.Stop, h: Now(Nt.Res.code(m, f), fs, g), next: @+b: Nt.Ins -> @+e: {m == Some{b} : Maybe<&2, Nt.Ins>} -> Now(f(b), fs, g) -> G(b)) -> P.In.code(m, G):
  match m:
    case Some{+b}:
      next(b)({==})(h)
    case None{}:
      h

def t.if(-w: Maybe<&2, Bool>, +v: Maybe<&2, Bool>, e: {w == v : Maybe<&2, Bool>}, -f: Unit -> Nt.Res, -k: Unit -> Nt.Res, -F: Unit -> Data, -G: Unit -> Data, +fs: Funs(), +g: P.Stop, h: Now(Nt.Res.if(v, f, k), fs, g), yes: Now(f(Unit{}), fs, g) -> F(Unit{}), no: Now(k(Unit{}), fs, g) -> G(Unit{})) -> P.In.if(w, F, G):
  %Equal.sym(Maybe<&2, Bool>, w, v, e) : P.In.if(_, F, G)
  one.if(v, f, k, F, G, fs, g, h, yes, no)

def t.fix(-b: Maybe<&2, Bool>, +c: Maybe<&2, Bool>, e: {b == c : Maybe<&2, Bool>}, -w: Maybe<&2, Nt.Wd>, +v: Maybe<&2, Nt.Wd>, e2: {w == v : Maybe<&2, Nt.Wd>}, -f: Nt.Wd -> Nt.Res, -k: Unit -> Nt.Res, -F: Nt.Wd -> Data, -G: Unit -> Data, +fs: Funs(), +g: P.Stop, h: Now(Nt.Res.fix(c, v, f, k), fs, g), yes: @+x: Nt.Wd -> Now(f(x), fs, g) -> F(x), no: Now(k(Unit{}), fs, g) -> G(Unit{})) -> P.In.fix(b, w, F, G):
  %Equal.sym(Maybe<&2, Bool>, b, c, e) : P.In.fix(_, w, F, G)
  %Equal.sym(Maybe<&2, Nt.Wd>, w, v, e2) : P.In.fix(c, _, F, G)
  one.fix(c, v, f, k, F, G, fs, g, h, yes, no)

# FACT
def passes(n: Nat, c: Nt.Ins, +as: Adrs(), +fs: Funs(), +g: P.Stop, +hs: Adrs(), +all: Stills(hs, fs), +ls: Words(), +s: Nt.State, +hc: Yes(mute(c, hs)), h: Now(Leg.run(n, c, ls, s, fs), fs, g)) -> Pc.Passes(La.Frames.only(as), n, c, ls, s, fs, g):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      t.word(Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), Ru.state.exp(as, s, e, ls), w => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Pc.Passes(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s, fs, g), fs, g, h, +w => h0 => passes(n0, d, as, fs, g, hs, all, Nt.Wds.snoc(ls, w), s, hc, h0))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      +no = K.and.l(Bool.not(Mk.is_frame(t)), mute(d, hs), hc)
      t.words(Ck.State.exps(La.Frames.only(as), s, es, ls), Nt.State.exps(s, es, ls), Ru.state.exps(as, s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => P.In.made(Ck.State.cell(La.Frames.only(as), s, t, ws), w => s2 => Pc.Passes(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, h, +ws => h0 => t.made(Ck.State.cell(La.Frames.only(as), s, t, ws), Nt.State.cell(s, t, ws), Ru.cell.still(as, s, t, ws, no), w => s2 => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, h0, +w => +s2 => h00 => passes(n0, d, as, fs, g, hs, all, Nt.Wds.snoc(ls, w), s2, K.and.r(Bool.not(Mk.is_frame(t)), mute(d, hs), hc), h00)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      t.adr(Nt.Wd.plus(Ck.State.exp(La.Frames.only(as), s, a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i), Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), Ck.State.exp(La.Frames.only(as), s, a, ls), Nt.State.exp(s, a, ls), Ru.state.exp(as, s, a, ls)), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Leg.run(n0, d, ls, s2, fs))), b => P.In.word(Ck.State.exp(La.Frames.only(as), s, e, ls), w => P.In.state(Ck.State.store(La.Frames.only(as), s, b, w), s2 => Pc.Passes(La.Frames.only(as), n0, d, ls, s2, fs, g))), fs, g, h, +b => h0 => t.word(Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), Ru.state.exp(as, s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Leg.run(n0, d, ls, s2, fs)), w => P.In.state(Ck.State.store(La.Frames.only(as), s, b, w), s2 => Pc.Passes(La.Frames.only(as), n0, d, ls, s2, fs, g)), fs, g, h0, +w => h00 => t.state(Ck.State.store(La.Frames.only(as), s, b, w), Nt.State.store(s, b, w), Ru.state.store(as, s, b, w), s2 => Leg.run(n0, d, ls, s2, fs), s2 => Pc.Passes(La.Frames.only(as), n0, d, ls, s2, fs, g), fs, g, h00, +s2 => h000 => passes(n0, d, as, fs, g, hs, all, ls, s2, hc, h000))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      t.word(Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), Ru.state.exp(as, s, e, ls), w => Leg.run(n0, d, ls, Nt.State.set(s, i, w), fs), w => Pc.Passes(La.Frames.only(as), n0, d, ls, Nt.State.set(s, i, w), fs, g), fs, g, h, +w => h0 => passes(n0, d, as, fs, g, hs, all, ls, Nt.State.set(s, i, w), hc, h0))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      K.ff(Pc.Passes(La.Frames.only(as), n0, Nt.Ins.put{a, x, e, d}, ls, s, fs, g), hc)
    case +n0 Nt.Ins.grow{+e, +d}:
      t.num(Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), Ru.state.exp(as, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => P.In.made(Nt.State.grow(s, k), w => s2 => Pc.Passes(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, h, +k => h0 => t.made(Nt.State.grow(s, k), Nt.State.grow(s, k), {==}, w => s2 => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, h0, +w => +s2 => h00 => passes(n0, d, as, fs, g, hs, all, Nt.Wds.snoc(ls, w), s2, hc, h00)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      t.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(La.Frames.only(as), s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, z => Nt.Flat.get(Nt.State.flat(s), z), Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), Ru.state.exp(as, s, e, ls)), w => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Pc.Passes(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s, fs, g), fs, g, h, +w => h0 => passes(n0, d, as, fs, g, hs, all, Nt.Wds.snoc(ls, w), s, hc, h0))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      t.word(Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), Ru.state.exp(as, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Leg.run(n0, d, ls, s2, fs)), w => P.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(La.Frames.only(as), s, a, ls), w), s), s2 => Pc.Passes(La.Frames.only(as), n0, d, ls, s2, fs, g)), fs, g, h, +w => h0 => t.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(La.Frames.only(as), s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.State>, z => Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), z, w), s), Ck.State.exp(La.Frames.only(as), s, a, ls), Nt.State.exp(s, a, ls), Ru.state.exp(as, s, a, ls)), s2 => Leg.run(n0, d, ls, s2, fs), s2 => Pc.Passes(La.Frames.only(as), n0, d, ls, s2, fs, g), fs, g, h0, +s2 => h00 => passes(n0, d, as, fs, g, hs, all, ls, s2, hc, h00)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      t.num(Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), Ru.state.exp(as, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => P.In.made(Nt.State.flat.grow(s, k), w => s2 => Pc.Passes(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, h, +k => h0 => t.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), {==}, w => s2 => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, h0, +w => +s2 => h00 => passes(n0, d, as, fs, g, hs, all, Nt.Wds.snoc(ls, w), s2, hc, h00)))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      t.if(Ck.State.test(La.Frames.only(as), s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), Ru.state.test(as, s, o, x, y, ls), u => Leg.run(n0, a, ls, s, fs), u => Leg.run(n0, b, ls, s, fs), u => Pc.Passes(La.Frames.only(as), n0, a, ls, s, fs, g), u => Pc.Passes(La.Frames.only(as), n0, b, ls, s, fs, g), fs, g, h, h1 => passes(n0, a, as, fs, g, hs, all, ls, s, K.and.l(mute(a, hs), mute(b, hs), hc), h1), h1 => passes(n0, b, as, fs, g, hs, all, ls, s, K.and.r(mute(a, hs), mute(b, hs), hc), h1))
    case 0n Nt.Ins.call{_, _, _}:
      h
    case 1n+(+p) Nt.Ins.call{+u, +es, +d}:
      +hu = K.and.l(Ck.Among(hs, u), mute(d, hs), hc)
      +hd = K.and.r(Ck.Among(hs, u), mute(d, hs), hc)
      t.words(Ck.State.exps(La.Frames.only(as), s, es, ls), Nt.State.exps(s, es, ls), Ru.state.exps(as, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => P.In.then(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), w => s2 => Pc.Passes(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), fs, g, h, +ws => h2 => t.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => P.In.then(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), w => s2 => Pc.Passes(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, h2, +b => +eb => h3 => t.then(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, fs), Ru.quiet(p, b, as, fs, hs, all, ws, s, Ru.helper.code(fs, u, List.length(&2, Nt.Wd, ws), b, hs, all, hu, eb)), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, h3, +w => +s2 => h4 => passes(1n+p, d, as, fs, g, hs, all, Nt.Wds.snoc(ls, w), s2, hd, h4))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d}:
      +hu = K.and.l(Ck.Among(hs, u), mute(d, hs), hc)
      +hd = K.and.r(Ck.Among(hs, u), mute(d, hs), hc)
      t.fix(Ck.State.test(La.Frames.only(as), s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), Ru.state.test(as, s, o, x, y, ls), Ck.State.exp(La.Frames.only(as), s, a, ls), Nt.State.exp(s, a, ls), Ru.state.exp(as, s, a, ls), w => Leg.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), u9 => Nt.Res.more{}, w => Pc.Passes(La.Frames.only(as), 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u9 => Empty, fs, g, h, +w => h1 => passes(0n, d, as, fs, g, hs, all, Nt.Wds.snoc(ls, w), s, hd, h1), h1 => h1)
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d}:
      +hu = K.and.l(Ck.Among(hs, u), mute(d, hs), hc)
      +hd = K.and.r(Ck.Among(hs, u), mute(d, hs), hc)
      t.fix(Ck.State.test(La.Frames.only(as), s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), Ru.state.test(as, s, o, x, y, ls), Ck.State.exp(La.Frames.only(as), s, a, ls), Nt.State.exp(s, a, ls), Ru.state.exp(as, s, a, ls), w => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), u9 => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => Pc.Passes(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), u9 => P.In.words(Ck.State.exps(La.Frames.only(as), s, es, ls), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), w => s2 => Pc.Passes(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), fs, g, h, +w => h1 => passes(1n+p, d, as, fs, g, hs, all, Nt.Wds.snoc(ls, w), s, hd, h1), h1 => t.words(Ck.State.exps(La.Frames.only(as), s, es, ls), Nt.State.exps(s, es, ls), Ru.state.exps(as, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), w => s2 => Pc.Passes(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), fs, g, h1, +ws => h2 => t.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => P.In.need(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), w => s2 => Pc.Passes(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), fs, g, h2, +b => +eb => h3 => t.need(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, fs), Ru.quiet(p, b, as, fs, hs, all, ws, s, Ru.helper.code(fs, u, List.length(&2, Nt.Wd, ws), b, hs, all, hu, eb)), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), fs, g, h3, +w => +s2 => h4 => passes(1n+p, d, as, fs, g, hs, all, Nt.Wds.snoc(ls, w), s2, hd, h4)))))
    case 0n Nt.Ins.jump{_, _}:
      h
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      t.words(Ck.State.exps(La.Frames.only(as), s, es, ls), Nt.State.exps(s, es, ls), Ru.state.exps(as, s, es, ls), ws => Leg.jump(p, f, ws, s), +ws => P.Enter(p, f, ws, s, fs, g, b => Pc.Passes(La.Frames.only(as), p, b, ws, s, fs, g)), fs, g, h, +ws => h1 => enter.of(p, f, ws, s, fs, g, b => Pc.Passes(La.Frames.only(as), p, b, ws, s, fs, g), h1))
    case 0n Nt.Ins.goto{_, _}:
      h
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      t.words(Ck.State.exps(La.Frames.only(as), s, es, ls), Nt.State.exps(s, es, ls), Ru.state.exps(as, s, es, ls), ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Leg.goto(p, x, ws, s)), +ws => P.In.word(Ck.State.exp(La.Frames.only(as), s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, b => Pc.Passes(La.Frames.only(as), p, b, ws, s, fs, g)))>), fs, g, h, +ws => h1 => t.word(Ck.State.exp(La.Frames.only(as), s, i, ls), Nt.State.exp(s, i, ls), Ru.state.exp(as, s, i, ls), x => Leg.goto(p, x, ws, s), x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, b => Pc.Passes(La.Frames.only(as), p, b, ws, s, fs, g)))>, fs, g, h1, +x => h2 => goto.of(p, x, ws, s, fs, g, b => Pc.Passes(La.Frames.only(as), p, b, ws, s, fs, g), h2)))
    case 0n Nt.Ins.ret{+e}:
      end(Nt.State.exp(s, e, ls), s, fs, g, h)
    case 1n+_ Nt.Ins.ret{+e}:
      end(Nt.State.exp(s, e, ls), s, fs, g, h)
    case 0n Nt.Ins.trap{}:
      h
    case 1n+_ Nt.Ins.trap{}:
      h

# Without a rule
# --------------

def Ends(+fs: Funs(), +a: Nt.Res, +r: Nt.Res) -> Data:
  {a == Ru.Hop(r, fs) : Nt.Res}

def two.word(w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, +fs: Funs(), next: @+x: Nt.Wd -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.word(w, f), Nt.Res.word(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.words(w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, +fs: Funs(), next: @+x: List<&2, Nt.Wd> -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.words(w, f), Nt.Res.words(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.state(w: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, +fs: Funs(), next: @+x: Nt.State -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.state(w, f), Nt.Res.state(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.place(w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, +fs: Funs(), next: @+x: Nt.Place -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.place(w, f), Nt.Res.place(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.adr(w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, +fs: Funs(), next: @+x: Nat -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.adr(w, f), Nt.Res.adr(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.code(w: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, +fs: Funs(), next: @+x: Nt.Ins -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.code(w, f), Nt.Res.code(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.made(r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: Funs(), next: @+w: Nt.Wd -> @+s: Nt.State -> Ends(fs, f(w)(s), g(w)(s))) -> Ends(fs, Nt.Res.made(r, f), Nt.Res.made(r, g)):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)
    case Nt.Made.wrong{}:
      {==}

def two.then(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: Funs(), next: @+w: Nt.Wd -> @+s: Nt.State -> Ends(fs, f(w)(s), g(w)(s))) -> Ends(fs, Nt.Res.then(r, f), Nt.Res.then(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def two.need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: Funs(), next: Ends(fs, f(w)(s), g(w)(s))) -> Ends(fs, Ho.need.if(b, w, s, f), Leg.need.if(b, w, s, g)):
  match b:
    case Some{True{}}:
      {==}
    case Some{False{}}:
      next
    case None{}:
      {==}

def two.need(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: Funs(), next: @+w: Nt.Wd -> @+s: Nt.State -> Ends(fs, f(w)(s), g(w)(s))) -> Ends(fs, Ho.need(r, f), Leg.need(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      two.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, g, fs, next(w)(s))
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def two.if(b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -F: Unit -> Nt.Res, -G: Unit -> Nt.Res, +fs: Funs(), yes: Ends(fs, f(Unit{}), F(Unit{})), no: Ends(fs, g(Unit{}), G(Unit{}))) -> Ends(fs, Nt.Res.if(b, f, g), Nt.Res.if(b, F, G)):
  match b:
    case Some{True{}}:
      yes
    case Some{False{}}:
      no
    case None{}:
      {==}

def two.fix(b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -F: Nt.Wd -> Nt.Res, -G: Unit -> Nt.Res, +fs: Funs(), yes: @+x: Nt.Wd -> Ends(fs, f(x), F(x)), no: Ends(fs, g(Unit{}), G(Unit{}))) -> Ends(fs, Nt.Res.fix(b, w, f, g), Nt.Res.fix(b, w, F, G)):
  match b:
    case Some{True{}}:
      two.word(w, f, F, fs, yes)
    case Some{False{}}:
      no
    case None{}:
      {==}

def two.num(w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, +fs: Funs(), next: @+x: Nat -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.num(w, f), Nt.Res.num(w, g)):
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

def two.byte.n(n: Nat, +b: Word(n), -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, +fs: Funs(), next: @+x: Word(8n) -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f), Nt.Res.byte(Some{Nt.Wd.word{n, b}}, g)):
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

def two.byte(w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, +fs: Funs(), next: @+x: Word(8n) -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.byte(w, f), Nt.Res.byte(w, g)):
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

# FACT
def hopped(n: Nat, c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: Funs()) -> Ends(fs, Ho.run(n, c, ls, s, fs), Leg.run(n, c, ls, s, fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      two.word(Nt.State.exp(s, e, ls), w => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), fs, +w => hopped(n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      two.words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +ws => two.made(Nt.State.cell(s, t, ws), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => hopped(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      two.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Ho.run(n0, d, ls, s2, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Leg.run(n0, d, ls, s2, fs))), fs, +b => two.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Ho.run(n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Leg.run(n0, d, ls, s2, fs)), fs, +w => two.state(Nt.State.store(s, b, w), s2 => Ho.run(n0, d, ls, s2, fs), s2 => Leg.run(n0, d, ls, s2, fs), fs, +s2 => hopped(n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      two.word(Nt.State.exp(s, e, ls), w => Ho.run(n0, d, ls, Nt.State.set(s, i, w), fs), w => Leg.run(n0, d, ls, Nt.State.set(s, i, w), fs), fs, +w => hopped(n0, d, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      two.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Ho.run(n0, d, ls, s2, fs))), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Leg.run(n0, d, ls, s2, fs))), fs, +q => two.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Ho.run(n0, d, ls, s2, fs)), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Leg.run(n0, d, ls, s2, fs)), fs, +b => two.state(Nt.State.put(s, q, b), s2 => Ho.run(n0, d, ls, s2, fs), s2 => Leg.run(n0, d, ls, s2, fs), fs, +s2 => hopped(n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.grow{+e, +d}:
      two.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +k => two.made(Nt.State.grow(s, k), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => hopped(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      two.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), fs, +w => hopped(n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      two.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Ho.run(n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Leg.run(n0, d, ls, s2, fs)), fs, +w => two.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Ho.run(n0, d, ls, s2, fs), s2 => Leg.run(n0, d, ls, s2, fs), fs, +s2 => hopped(n0, d, ls, s2, fs)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      two.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +k => two.made(Nt.State.flat.grow(s, k), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Leg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => hopped(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      two.if(Nt.State.test(s, o, x, y, ls), u => Ho.run(n0, a, ls, s, fs), u => Ho.run(n0, b, ls, s, fs), u => Leg.run(n0, a, ls, s, fs), u => Leg.run(n0, b, ls, s, fs), fs, hopped(n0, a, ls, s, fs), hopped(n0, b, ls, s, fs))
    case 0n Nt.Ins.call{_, _, _}:
      {==}
    case 1n+(+p) Nt.Ins.call{+u, +es, +d}:
      two.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), fs, +ws => two.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +b => two.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => hopped(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d}:
      two.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Ho.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), u9 => Nt.Res.more{}, w => Leg.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), u9 => Nt.Res.more{}, fs, +w => hopped(0n, d, Nt.Wds.snoc(ls, w), s, fs), {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d}:
      two.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), u9 => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), u9 => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), fs, +w => hopped(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), two.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), fs, +ws => two.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +b => two.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => hopped(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      two.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Ho.tail(p, f, ws, s)), ws => Leg.jump(p, f, ws, s), fs, +ws => {==})
    case 0n Nt.Ins.goto{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      two.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), +x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s))), ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Leg.goto(p, x, ws, s)), fs, +ws => two.word(Nt.State.exp(s, i, ls), +x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s)), x => Leg.goto(p, x, ws, s), fs, +x => {==}))
    case 0n Nt.Ins.ret{+e}:
      two.word(Nt.State.exp(s, e, ls), w => Ho.done(w, s), w => Leg.done(w, s), fs, +w => {==})
    case 1n+_ Nt.Ins.ret{+e}:
      two.word(Nt.State.exp(s, e, ls), w => Ho.done(w, s), w => Leg.done(w, s), fs, +w => {==})
    case 0n Nt.Ins.trap{}:
      {==}
    case 1n+_ Nt.Ins.trap{}:
      {==}
