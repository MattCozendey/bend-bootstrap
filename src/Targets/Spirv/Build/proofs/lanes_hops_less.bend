# A hop takes a step of Native
# ============================
#
# LEMMA less: where the run of a function goes on at the stop g, g has fewer steps left than the run had. So a way to another start has a hop (./lanes_hops_part_far.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hc
import ../../../../Compiler/Native/proofs/hop.bend as Ho

def Left(g: P.Stop) -> Nat:
  match g:
    case P.Stop{+j, _, _, _}:
      j

def Lt(a: Nat, b: Nat) -> Data:
  {Nat.is_le(1n+a, b) == True{} : Bool}

# the run r goes to g only when T
def Fine(+nr: Ck.Rule, +fs: P.Fs(), +g: P.Stop, -T: Data, r: Nt.Res) -> Type:
  Hc.Goes(nr, r, fs, g) -> T

def word(+nr: Ck.Rule, +fs: P.Fs(), +g: P.Stop, -T: Data, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, next: @+x: Nt.Wd -> Fine(nr, fs, g, T, f(x))) -> Fine(nr, fs, g, T, Nt.Res.word(w, f)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      h => Empty.absurd(T, h)

def words(+nr: Ck.Rule, +fs: P.Fs(), +g: P.Stop, -T: Data, w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, next: @+x: List<&2, Nt.Wd> -> Fine(nr, fs, g, T, f(x))) -> Fine(nr, fs, g, T, Nt.Res.words(w, f)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      h => Empty.absurd(T, h)

def state(+nr: Ck.Rule, +fs: P.Fs(), +g: P.Stop, -T: Data, w: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, next: @+x: Nt.State -> Fine(nr, fs, g, T, f(x))) -> Fine(nr, fs, g, T, Nt.Res.state(w, f)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      h => Empty.absurd(T, h)

def place(+nr: Ck.Rule, +fs: P.Fs(), +g: P.Stop, -T: Data, w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, next: @+x: Nt.Place -> Fine(nr, fs, g, T, f(x))) -> Fine(nr, fs, g, T, Nt.Res.place(w, f)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      h => Empty.absurd(T, h)

def adr(+nr: Ck.Rule, +fs: P.Fs(), +g: P.Stop, -T: Data, w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, next: @+x: Nat -> Fine(nr, fs, g, T, f(x))) -> Fine(nr, fs, g, T, Nt.Res.adr(w, f)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      h => Empty.absurd(T, h)

def code(+nr: Ck.Rule, +fs: P.Fs(), +g: P.Stop, -T: Data, w: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, next: @+x: Nt.Ins -> Fine(nr, fs, g, T, f(x))) -> Fine(nr, fs, g, T, Nt.Res.code(w, f)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      h => Empty.absurd(T, h)

def made(+nr: Ck.Rule, +fs: P.Fs(), +g: P.Stop, -T: Data, r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, next: @+w: Nt.Wd -> @+s: Nt.State -> Fine(nr, fs, g, T, f(w)(s))) -> Fine(nr, fs, g, T, Nt.Res.made(r, f)):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)
    case Nt.Made.wrong{}:
      h => Empty.absurd(T, h)

def then(+nr: Ck.Rule, +fs: P.Fs(), +g: P.Stop, -T: Data, r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, next: @+w: Nt.Wd -> @+s: Nt.State -> Fine(nr, fs, g, T, f(w)(s))) -> Fine(nr, fs, g, T, Nt.Res.then(r, f)):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)
    case Nt.Res.trap{}:
      h => Empty.absurd(T, h)
    case Nt.Res.more{}:
      h => Empty.absurd(T, h)
    case Nt.Res.wrong{}:
      h => Empty.absurd(T, h)

def need.if(+nr: Ck.Rule, +fs: P.Fs(), +g: P.Stop, -T: Data, b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, next: Fine(nr, fs, g, T, f(w)(s))) -> Fine(nr, fs, g, T, Ho.need.if(b, w, s, f)):
  match b:
    case Some{True{}}:
      h => Empty.absurd(T, h)
    case Some{False{}}:
      next
    case None{}:
      h => Empty.absurd(T, h)

def need(+nr: Ck.Rule, +fs: P.Fs(), +g: P.Stop, -T: Data, r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, next: @+w: Nt.Wd -> @+s: Nt.State -> Fine(nr, fs, g, T, f(w)(s))) -> Fine(nr, fs, g, T, Ho.need(r, f)):
  match r:
    case Nt.Res.ret{+w, +s}:
      need.if(nr, fs, g, T, Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, next(w)(s))
    case Nt.Res.trap{}:
      h => Empty.absurd(T, h)
    case Nt.Res.more{}:
      h => Empty.absurd(T, h)
    case Nt.Res.wrong{}:
      h => Empty.absurd(T, h)

def if(+nr: Ck.Rule, +fs: P.Fs(), +g: P.Stop, -T: Data, b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -e: Unit -> Nt.Res, yes: Fine(nr, fs, g, T, f(Unit{})), no: Fine(nr, fs, g, T, e(Unit{}))) -> Fine(nr, fs, g, T, Nt.Res.if(b, f, e)):
  match b:
    case Some{True{}}:
      yes
    case Some{False{}}:
      no
    case None{}:
      h => Empty.absurd(T, h)

def fix(+nr: Ck.Rule, +fs: P.Fs(), +g: P.Stop, -T: Data, b: Maybe<&2, Bool>, +w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -e: Unit -> Nt.Res, yes: @+x: Nt.Wd -> Fine(nr, fs, g, T, f(x)), no: Fine(nr, fs, g, T, e(Unit{}))) -> Fine(nr, fs, g, T, Nt.Res.fix(b, w, f, e)):
  match b:
    case Some{True{}}:
      word(nr, fs, g, T, w, f, yes)
    case Some{False{}}:
      no
    case None{}:
      h => Empty.absurd(T, h)

def num(+nr: Ck.Rule, +fs: P.Fs(), +g: P.Stop, -T: Data, w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, next: @+x: Nat -> Fine(nr, fs, g, T, f(x))) -> Fine(nr, fs, g, T, Nt.Res.num(w, f)):
  match w:
    case Some{Nt.Wd.num{+x}}:
      next(x)
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.ctor{_}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.odd{_}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.lab{_}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.rfl{}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.opq{}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.nil{}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.nat{_}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.word{_, _}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.u32{_}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.fun{_}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.exp{_}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.none{}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.hdr{_, _}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.fwd{_}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.adr{_}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.arr{_, _, _, _}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.flat{_, _}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.slot{_, _}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.raw{_}}:
      h => Empty.absurd(T, h)
    case None{}:
      h => Empty.absurd(T, h)

def byte.n(+nr: Ck.Rule, +fs: P.Fs(), +g: P.Stop, -T: Data, n: Nat, +b: Word(n), -f: Word(8n) -> Nt.Res, next: @+x: Word(8n) -> Fine(nr, fs, g, T, f(x))) -> Fine(nr, fs, g, T, Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f)):
  match n b:
    case 0n _:
      h => Empty.absurd(T, h)
    case 1n _:
      h => Empty.absurd(T, h)
    case 2n _:
      h => Empty.absurd(T, h)
    case 3n _:
      h => Empty.absurd(T, h)
    case 4n _:
      h => Empty.absurd(T, h)
    case 5n _:
      h => Empty.absurd(T, h)
    case 6n _:
      h => Empty.absurd(T, h)
    case 7n _:
      h => Empty.absurd(T, h)
    case 8n +b0:
      next(b0)
    case 9n+_ _:
      h => Empty.absurd(T, h)

def byte(+nr: Ck.Rule, +fs: P.Fs(), +g: P.Stop, -T: Data, w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, next: @+x: Word(8n) -> Fine(nr, fs, g, T, f(x))) -> Fine(nr, fs, g, T, Nt.Res.byte(w, f)):
  match w:
    case Some{Nt.Wd.word{+n, +b}}:
      byte.n(nr, fs, g, T, n, b, f, next)
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.ctor{_}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.odd{_}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.lab{_}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.rfl{}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.opq{}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.nil{}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.nat{_}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.u32{_}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.fun{_}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.exp{_}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.none{}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.hdr{_, _}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.fwd{_}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.adr{_}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.num{_}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.arr{_, _, _, _}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.flat{_, _}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.slot{_, _}}:
      h => Empty.absurd(T, h)
    case Some{Nt.Wd.raw{_}}:
      h => Empty.absurd(T, h)
    case None{}:
      h => Empty.absurd(T, h)

# a tail is a stop, or the run goes on from it
def enter.if(b: Bool, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +g: P.Stop, -T: Data, h: P.Pick(b, {P.Stop{p, f, ws, s} == g : P.Stop}, T), next: T -> Lt(Left(g), p)) -> Lt(Left(g), 1n+p):
  match b:
    case True{}:
      %h : Lt(Left(_), 1n+p)
      K.le.refl(1n+p)
    case False{}:
      K.le.succ(1n+Left(g), p, next(h))

def enter(+nr: Ck.Rule, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: Hc.Enter(nr, p, f, ws, s, fs, g), next: @+c: Nt.Ins -> Hc.Goes(nr, Hc.run(nr, p, c, ws, s, fs), fs, g) -> Lt(Left(g), p)) -> Lt(Left(g), 1n+p):
  (+c, (_, (+b, i))) = h
  enter.if(b, p, f, ws, s, g, Pc.Passes(nr, p, c, ws, s, fs, g), i, j => next(c)(Hc.comes(nr, p, c, ws, s, fs, g, j)))

def goto.if(+nr: Ck.Rule, +fs: P.Fs(), +g: P.Stop, -T: Data, ok: Bool, +c: Nt.Ins, -f: Nt.Ins -> Nt.Res, next: Fine(nr, fs, g, T, f(c))) -> Fine(nr, fs, g, T, Nt.Res.goto.if(ok, c, f)):
  match ok:
    case True{}:
      next
    case False{}:
      h => Empty.absurd(T, h)

def goto(+nr: Ck.Rule, +fs: P.Fs(), +g: P.Stop, -T: Data, d: Maybe<&2, Nt.Fun>, +n: Nat, -f: Nt.Ins -> Nt.Res, next: @+c: Nt.Ins -> Fine(nr, fs, g, T, f(c))) -> Fine(nr, fs, g, T, Nt.Res.goto(d, n, f)):
  match d:
    case Some{Nt.Fun{+k, +m, +c}}:
      goto.if(nr, fs, g, T, Nat.is_eq(m, n), c, f, next(c))
    case None{}:
      h => Empty.absurd(T, h)

# LEMMA
def less(+nr: Ck.Rule, n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Fine(nr, fs, g, Lt(Left(g), n), Hc.run(nr, n, c, ls, s, fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      word(nr, fs, g, Lt(Left(g), n0), Ck.State.exp(nr, s, e, ls), w => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => less(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g))
    case +n0 Nt.Ins.if{+o, +x, +y, +h, +m}:
      if(nr, fs, g, Lt(Left(g), n0), Ck.State.test(nr, s, o, x, y, ls), u => Hc.run(nr, n0, h, ls, s, fs), u => Hc.run(nr, n0, m, ls, s, fs), less(nr, n0, h, ls, s, fs, g), less(nr, n0, m, ls, s, fs, g))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      words(nr, fs, g, Lt(Left(g), n0), Ck.State.exps(nr, s, es, ls), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +ws => made(nr, fs, g, Lt(Left(g), n0), Ck.State.cell(nr, s, t, ws), w => s2 => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => less(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      adr(nr, fs, g, Lt(Left(g), n0), Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Hc.run(nr, n0, d, ls, s2, fs))), +b => word(nr, fs, g, Lt(Left(g), n0), Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Hc.run(nr, n0, d, ls, s2, fs)), +w => state(nr, fs, g, Lt(Left(g), n0), Ck.State.store(nr, s, b, w), s2 => Hc.run(nr, n0, d, ls, s2, fs), +s2 => less(nr, n0, d, ls, s2, fs, g))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      word(nr, fs, g, Lt(Left(g), n0), Ck.State.exp(nr, s, e, ls), w => Hc.run(nr, n0, d, ls, Nt.State.set(s, i, w), fs), +w => less(nr, n0, d, ls, Nt.State.set(s, i, w), fs, g))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      place(nr, fs, g, Lt(Left(g), n0), Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), p => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, p, b), s2 => Hc.run(nr, n0, d, ls, s2, fs))), +p => byte(nr, fs, g, Lt(Left(g), n0), Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, p, b), s2 => Hc.run(nr, n0, d, ls, s2, fs)), +b => state(nr, fs, g, Lt(Left(g), n0), Ck.State.put(nr, s, p, b), s2 => Hc.run(nr, n0, d, ls, s2, fs), +s2 => less(nr, n0, d, ls, s2, fs, g))))
    case +n0 Nt.Ins.grow{+e, +d}:
      num(nr, fs, g, Lt(Left(g), n0), Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => made(nr, fs, g, Lt(Left(g), n0), Nt.State.grow(s, k), w => s2 => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => less(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      word(nr, fs, g, Lt(Left(g), n0), Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => less(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      word(nr, fs, g, Lt(Left(g), n0), Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Hc.run(nr, n0, d, ls, s2, fs)), +w => state(nr, fs, g, Lt(Left(g), n0), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Hc.run(nr, n0, d, ls, s2, fs), +s2 => less(nr, n0, d, ls, s2, fs, g)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      num(nr, fs, g, Lt(Left(g), n0), Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => made(nr, fs, g, Lt(Left(g), n0), Nt.State.flat.grow(s, k), w => s2 => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => less(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)))
    case 0n Nt.Ins.call{_, _, _}:
      h => Empty.absurd(Lt(Left(g), 0n), h)
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      words(nr, fs, g, Lt(Left(g), 1n+p), Ck.State.exps(nr, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), ws2 => s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => code(nr, fs, g, Lt(Left(g), 1n+p), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), ws2 => s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => then(nr, fs, g, Lt(Left(g), 1n+p), Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), ws2 => s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => less(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d}:
      fix(nr, fs, g, Lt(Left(g), 0n), Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Hc.run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, +w => less(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), h => Empty.absurd(Lt(Left(g), 0n), h))
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      fix(nr, fs, g, Lt(Left(g), 1n+p), Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), +w => less(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), words(nr, fs, g, Lt(Left(g), 1n+p), Ck.State.exps(nr, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => code(nr, fs, g, Lt(Left(g), 1n+p), Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => need(nr, fs, g, Lt(Left(g), 1n+p), Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => less(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))))
    case 0n Nt.Ins.jump{_, _}:
      h => Empty.absurd(Lt(Left(g), 0n), h)
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      words(nr, fs, g, Lt(Left(g), 1n+p), Ck.State.exps(nr, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Ho.tail(p, f, ws, s)), +ws => code(nr, fs, g, Lt(Left(g), 1n+p), Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Ho.tail(p, f, ws, s), +c9 => h => enter(nr, p, f, ws, s, fs, g, h, +c => j => less(nr, p, c, ws, s, fs, g)(j))))
    case 0n Nt.Ins.goto{_, _}:
      h => Empty.absurd(Lt(Left(g), 0n), h)
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      words(nr, fs, g, Lt(Left(g), 1n+p), Ck.State.exps(nr, s, es, ls), ws => Nt.Res.word(Ck.State.exp(nr, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s))), +ws => word(nr, fs, g, Lt(Left(g), 1n+p), Ck.State.exp(nr, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s)), +x => goto(nr, fs, g, Lt(Left(g), 1n+p), Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s), +c9 => h => enter(nr, p, Ho.Name(Nt.Wd.fn(x)), ws, s, fs, g, h, +c => j => less(nr, p, c, ws, s, fs, g)(j)))))
    case +n9 Nt.Ins.ret{+e}:
      word(nr, fs, g, Lt(Left(g), n9), Ck.State.exp(nr, s, e, ls), w => Ho.done(w, s), +w => h => Empty.absurd(Lt(Left(g), n9), h))
    case +n9 Nt.Ins.trap{}:
      h => Empty.absurd(Lt(Left(g), n9), h)
