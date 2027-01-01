# A function without a jump ends in itself
# ========================================
#
# For the calls in Turn.out: Rt.alloc goes on with no other function, so no turn on the way through it is a jump between functions (Hops of ./lanes_hops.bend). LEMMA stays: the run of a code without a jump (Calm) does not say that another function comes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/hop.bend as Own
import ../../../../Compiler/Native/proofs/tagged_hop.bend as Tg

def Calm(c: Nt.Ins) -> Bool:
  match c:
    case Nt.Ins.let{_, d}:
      Calm(d)
    case Nt.Ins.if{_, _, _, a, b}:
      Calm(a) && Calm(b)
    case Nt.Ins.cell{_, _, d}:
      Calm(d)
    case Nt.Ins.call{_, _, d}:
      Calm(d)
    case Nt.Ins.fix{_, _, _, _, _, _, d}:
      Calm(d)
    case Nt.Ins.store{_, _, _, d}:
      Calm(d)
    case Nt.Ins.set{_, _, d}:
      Calm(d)
    case Nt.Ins.put{_, _, _, d}:
      Calm(d)
    case Nt.Ins.grow{_, d}:
      Calm(d)
    case Nt.Ins.flat_get{_, d}:
      Calm(d)
    case Nt.Ins.flat_set{_, _, d}:
      Calm(d)
    case Nt.Ins.flat_grow{_, d}:
      Calm(d)
    case Nt.Ins.jump{_, _}:
      False{}
    case Nt.Ins.goto{_, _}:
      False{}
    case Nt.Ins.ret{_}:
      True{}
    case Nt.Ins.trap{}:
      True{}

# r does not say that another function comes, and if it is the end, there is one word (tail of ../../../../Compiler/Native/proofs/hop.bend, gone of ../../../../Compiler/Native/proofs/tagged_hop.bend)
def Nils(ws: P.Wds()) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{_, _}:
      Empty

def Single(ws: P.Wds()) -> Data:
  match ws:
    case Nil{}:
      Empty
    case Con{_, rest}:
      Nils(rest)

def Still.at(n: Nat, +ws: P.Wds()) -> Data:
  match n:
    case 0n:
      Single(ws)
    case 1n+_:
      Empty

def Still(r: Nt.Res) -> Data:
  match r:
    case Nt.Res.ret{Nt.Wd.flat{+ws, n}, _}:
      Still.at(n, ws)
    case _:
      Unit

def in.word(w: Maybe<&2, Nt.Wd>, -g: Nt.Wd -> Nt.Res, next: @+x: Nt.Wd -> Still(g(x))) -> Still(Nt.Res.word(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      Unit{}

def in.words(w: Maybe<&2, List<&2, Nt.Wd>>, -g: List<&2, Nt.Wd> -> Nt.Res, next: @+x: List<&2, Nt.Wd> -> Still(g(x))) -> Still(Nt.Res.words(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      Unit{}

def in.state(w: Maybe<&2, Nt.State>, -g: Nt.State -> Nt.Res, next: @+x: Nt.State -> Still(g(x))) -> Still(Nt.Res.state(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      Unit{}

def in.place(w: Maybe<&2, Nt.Place>, -g: Nt.Place -> Nt.Res, next: @+x: Nt.Place -> Still(g(x))) -> Still(Nt.Res.place(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      Unit{}

def in.adr(w: Maybe<&2, Nat>, -g: Nat -> Nt.Res, next: @+x: Nat -> Still(g(x))) -> Still(Nt.Res.adr(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      Unit{}

def in.code(w: Maybe<&2, Nt.Ins>, -g: Nt.Ins -> Nt.Res, next: @+x: Nt.Ins -> Still(g(x))) -> Still(Nt.Res.code(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      Unit{}

def in.made(r: Nt.Made, -g: Nt.Wd -> Nt.State -> Nt.Res, next: @+w: Nt.Wd -> @+s: Nt.State -> Still(g(w)(s))) -> Still(Nt.Res.made(r, g)):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)
    case Nt.Made.wrong{}:
      Unit{}

def in.then(r: Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, next: @+w: Nt.Wd -> @+s: Nt.State -> Still(g(w)(s))) -> Still(Nt.Res.then(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)
    case Nt.Res.trap{}:
      Unit{}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      Unit{}

def in.need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -g: Nt.Wd -> Nt.State -> Nt.Res, next: Still(g(w)(s))) -> Still(Own.need.if(b, w, s, g)):
  match b:
    case Some{True{}}:
      Unit{}
    case Some{False{}}:
      next
    case None{}:
      Unit{}

def in.need(r: Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, next: @+w: Nt.Wd -> @+s: Nt.State -> Still(g(w)(s))) -> Still(Own.need(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      in.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, g, next(w)(s))
    case Nt.Res.trap{}:
      Unit{}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      Unit{}

def in.if(b: Maybe<&2, Bool>, -F: Unit -> Nt.Res, -G: Unit -> Nt.Res, yes: Still(F(Unit{})), no: Still(G(Unit{}))) -> Still(Nt.Res.if(b, F, G)):
  match b:
    case Some{True{}}:
      yes
    case Some{False{}}:
      no
    case None{}:
      Unit{}

def in.fix(b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, -F: Nt.Wd -> Nt.Res, -G: Unit -> Nt.Res, yes: @+x: Nt.Wd -> Still(F(x)), no: Still(G(Unit{}))) -> Still(Nt.Res.fix(b, w, F, G)):
  match b:
    case Some{True{}}:
      in.word(w, F, yes)
    case Some{False{}}:
      no
    case None{}:
      Unit{}

def in.num(w: Maybe<&2, Nt.Wd>, -g: Nat -> Nt.Res, next: @+x: Nat -> Still(g(x))) -> Still(Nt.Res.num(w, g)):
  match w:
    case Some{Nt.Wd.num{+x}}:
      next(x)
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.ctor{_}}:
      Unit{}
    case Some{Nt.Wd.odd{_}}:
      Unit{}
    case Some{Nt.Wd.lab{_}}:
      Unit{}
    case Some{Nt.Wd.rfl{}}:
      Unit{}
    case Some{Nt.Wd.opq{}}:
      Unit{}
    case Some{Nt.Wd.nil{}}:
      Unit{}
    case Some{Nt.Wd.nat{_}}:
      Unit{}
    case Some{Nt.Wd.word{_, _}}:
      Unit{}
    case Some{Nt.Wd.u32{_}}:
      Unit{}
    case Some{Nt.Wd.fun{_}}:
      Unit{}
    case Some{Nt.Wd.exp{_}}:
      Unit{}
    case Some{Nt.Wd.none{}}:
      Unit{}
    case Some{Nt.Wd.hdr{_, _}}:
      Unit{}
    case Some{Nt.Wd.fwd{_}}:
      Unit{}
    case Some{Nt.Wd.adr{_}}:
      Unit{}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.flat{_, _}}:
      Unit{}
    case Some{Nt.Wd.slot{_, _}}:
      Unit{}
    case Some{Nt.Wd.raw{_}}:
      Unit{}
    case None{}:
      Unit{}

def in.byte.n(n: Nat, +b: Word(n), -g: Word(8n) -> Nt.Res, next: @+x: Word(8n) -> Still(g(x))) -> Still(Nt.Res.byte(Some{Nt.Wd.word{n, b}}, g)):
  match n b:
    case 0n _:
      Unit{}
    case 1n _:
      Unit{}
    case 2n _:
      Unit{}
    case 3n _:
      Unit{}
    case 4n _:
      Unit{}
    case 5n _:
      Unit{}
    case 6n _:
      Unit{}
    case 7n _:
      Unit{}
    case 8n +b0:
      next(b0)
    case 9n+_ _:
      Unit{}

def in.byte(w: Maybe<&2, Nt.Wd>, -g: Word(8n) -> Nt.Res, next: @+x: Word(8n) -> Still(g(x))) -> Still(Nt.Res.byte(w, g)):
  match w:
    case Some{Nt.Wd.word{+n, +b}}:
      in.byte.n(n, b, g, next)
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.ctor{_}}:
      Unit{}
    case Some{Nt.Wd.odd{_}}:
      Unit{}
    case Some{Nt.Wd.lab{_}}:
      Unit{}
    case Some{Nt.Wd.rfl{}}:
      Unit{}
    case Some{Nt.Wd.opq{}}:
      Unit{}
    case Some{Nt.Wd.nil{}}:
      Unit{}
    case Some{Nt.Wd.nat{_}}:
      Unit{}
    case Some{Nt.Wd.u32{_}}:
      Unit{}
    case Some{Nt.Wd.fun{_}}:
      Unit{}
    case Some{Nt.Wd.exp{_}}:
      Unit{}
    case Some{Nt.Wd.none{}}:
      Unit{}
    case Some{Nt.Wd.hdr{_, _}}:
      Unit{}
    case Some{Nt.Wd.fwd{_}}:
      Unit{}
    case Some{Nt.Wd.adr{_}}:
      Unit{}
    case Some{Nt.Wd.num{_}}:
      Unit{}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.flat{_, _}}:
      Unit{}
    case Some{Nt.Wd.slot{_, _}}:
      Unit{}
    case Some{Nt.Wd.raw{_}}:
      Unit{}
    case None{}:
      Unit{}

# LEMMA
def stays(+nr: Ck.Rule, n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs(), +h: {Calm(c) == True{} : Bool}) -> Still(Tg.run(nr, n, c, ls, s, fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      in.word(Ck.State.exp(nr, s, e, ls), w => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => stays(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, h))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      in.if(Ck.State.test(nr, s, o, x, y, ls), _ => Tg.run(nr, n0, a, ls, s, fs), _ => Tg.run(nr, n0, b, ls, s, fs), stays(nr, n0, a, ls, s, fs, K.and.l(Calm(a), Calm(b), h)), stays(nr, n0, b, ls, s, fs, K.and.r(Calm(a), Calm(b), h)))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      in.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +ws => in.made(Ck.State.cell(nr, s, t, ws), w => s2 => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => stays(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, h)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      in.adr(Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Tg.run(nr, n0, d, ls, s2, fs))), +b => in.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Tg.run(nr, n0, d, ls, s2, fs)), +w => in.state(Ck.State.store(nr, s, b, w), s2 => Tg.run(nr, n0, d, ls, s2, fs), +s2 => stays(nr, n0, d, ls, s2, fs, h))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      in.word(Ck.State.exp(nr, s, e, ls), w => Tg.run(nr, n0, d, ls, Nt.State.set(s, i, w), fs), +w => stays(nr, n0, d, ls, Nt.State.set(s, i, w), fs, h))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      in.place(Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), q => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Tg.run(nr, n0, d, ls, s2, fs))), +q => in.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Tg.run(nr, n0, d, ls, s2, fs)), +b => in.state(Ck.State.put(nr, s, q, b), s2 => Tg.run(nr, n0, d, ls, s2, fs), +s2 => stays(nr, n0, d, ls, s2, fs, h))))
    case +n0 Nt.Ins.grow{+e, +d}:
      in.num(Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => in.made(Nt.State.grow(s, k), w => s2 => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => stays(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, h)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      in.num(Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => in.made(Nt.State.flat.grow(s, k), w => s2 => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => stays(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, h)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      in.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => stays(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, h))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      in.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Tg.run(nr, n0, d, ls, s2, fs)), +w => in.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Tg.run(nr, n0, d, ls, s2, fs), +s2 => stays(nr, n0, d, ls, s2, fs, h)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      Unit{}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      in.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => in.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => in.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => stays(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, h))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      in.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Tg.run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.more{}, +w => stays(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, h), Unit{})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      in.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Own.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), +w => stays(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, h), in.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Own.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => in.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Own.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => in.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => stays(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, h)))))
    case 0n Nt.Ins.jump{+f, +es}:
      K.ff(Still(Tg.run(nr, 0n, Nt.Ins.jump{f, es}, ls, s, fs)), h)
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      K.ff(Still(Tg.run(nr, 1n+p, Nt.Ins.jump{f, es}, ls, s, fs)), h)
    case 0n Nt.Ins.goto{+i, +es}:
      K.ff(Still(Tg.run(nr, 0n, Nt.Ins.goto{i, es}, ls, s, fs)), h)
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      K.ff(Still(Tg.run(nr, 1n+p, Nt.Ins.goto{i, es}, ls, s, fs)), h)
    case 0n Nt.Ins.ret{+e}:
      in.word(Ck.State.exp(nr, s, e, ls), w => Own.done(w, s), +w => Unit{})
    case 0n Nt.Ins.trap{}:
      Unit{}
    case 1n+_ Nt.Ins.ret{+e}:
      in.word(Ck.State.exp(nr, s, e, ls), w => Own.done(w, s), +w => Unit{})
    case 1n+_ Nt.Ins.trap{}:
      Unit{}
