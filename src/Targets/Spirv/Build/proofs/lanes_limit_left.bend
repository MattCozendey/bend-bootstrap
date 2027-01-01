# The steps of one hop
# ====================
#
# Made by handover/inside/lanes_limit_left.py from ../../../../Compiler/Native/proofs/hop.bend. LEMMA left: a run that goes over to a function has one step less.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc

def At(+m: Nat, w: Nt.Wd) -> Data:
  match w:
    case Nt.Wd.flat{_, 1n+(+p)}:
      {m == 1n+p : Nat}
    case _:
      Unit

def Left(+m: Nat, r: Nt.Res) -> Data:
  match r:
    case Nt.Res.ret{w, _}:
      At(m, w)
    case _:
      Unit

def word(w: Maybe<&2, Nt.Wd>, +m: Nat, -f: Nt.Wd -> Nt.Res, next: @+x: Nt.Wd -> Left(m, f(x))) -> Left(m, Nt.Res.word(w, f)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      Unit{}

def words(w: Maybe<&2, List<&2, Nt.Wd>>, +m: Nat, -f: List<&2, Nt.Wd> -> Nt.Res, next: @+x: List<&2, Nt.Wd> -> Left(m, f(x))) -> Left(m, Nt.Res.words(w, f)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      Unit{}

def state(w: Maybe<&2, Nt.State>, +m: Nat, -f: Nt.State -> Nt.Res, next: @+x: Nt.State -> Left(m, f(x))) -> Left(m, Nt.Res.state(w, f)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      Unit{}

def place(w: Maybe<&2, Nt.Place>, +m: Nat, -f: Nt.Place -> Nt.Res, next: @+x: Nt.Place -> Left(m, f(x))) -> Left(m, Nt.Res.place(w, f)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      Unit{}

def adr(w: Maybe<&2, Nat>, +m: Nat, -f: Nat -> Nt.Res, next: @+x: Nat -> Left(m, f(x))) -> Left(m, Nt.Res.adr(w, f)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      Unit{}

def code(w: Maybe<&2, Nt.Ins>, +m: Nat, -f: Nt.Ins -> Nt.Res, next: @+x: Nt.Ins -> Left(m, f(x))) -> Left(m, Nt.Res.code(w, f)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      Unit{}

def made(r: Nt.Made, +m: Nat, -f: Nt.Wd -> Nt.State -> Nt.Res, next: @+w: Nt.Wd -> @+s: Nt.State -> Left(m, f(w)(s))) -> Left(m, Nt.Res.made(r, f)):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)
    case Nt.Made.wrong{}:
      Unit{}

def then(r: Nt.Res, +m: Nat, -f: Nt.Wd -> Nt.State -> Nt.Res, next: @+w: Nt.Wd -> @+s: Nt.State -> Left(m, f(w)(s))) -> Left(m, Nt.Res.then(r, f)):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)
    case Nt.Res.trap{}:
      Unit{}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      Unit{}

def need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, +m: Nat, -f: Nt.Wd -> Nt.State -> Nt.Res, next: Left(m, f(w)(s))) -> Left(m, Ho.need.if(b, w, s, f)):
  match b:
    case Some{True{}}:
      Unit{}
    case Some{False{}}:
      next
    case None{}:
      Unit{}

def need(r: Nt.Res, +m: Nat, -f: Nt.Wd -> Nt.State -> Nt.Res, next: @+w: Nt.Wd -> @+s: Nt.State -> Left(m, f(w)(s))) -> Left(m, Ho.need(r, f)):
  match r:
    case Nt.Res.ret{+w, +s}:
      need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, m, f, next(w)(s))
    case Nt.Res.trap{}:
      Unit{}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      Unit{}

def if(b: Maybe<&2, Bool>, +m: Nat, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, yes: Left(m, f(Unit{})), no: Left(m, g(Unit{}))) -> Left(m, Nt.Res.if(b, f, g)):
  match b:
    case Some{True{}}:
      yes
    case Some{False{}}:
      no
    case None{}:
      Unit{}

def fix(b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, +m: Nat, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, yes: @+x: Nt.Wd -> Left(m, f(x)), no: Left(m, g(Unit{}))) -> Left(m, Nt.Res.fix(b, w, f, g)):
  match b:
    case Some{True{}}:
      word(w, m, f, yes)
    case Some{False{}}:
      no
    case None{}:
      Unit{}

def goto.if(ok: Bool, +c: Nt.Ins, +m: Nat, -f: Nt.Ins -> Nt.Res, next: @+x: Nt.Ins -> Left(m, f(x))) -> Left(m, Nt.Res.goto.if(ok, c, f)):
  match ok:
    case True{}:
      next(c)
    case False{}:
      Unit{}

def goto(d: Maybe<&2, Nt.Fun>, +n: Nat, +m: Nat, -f: Nt.Ins -> Nt.Res, next: @+x: Nt.Ins -> Left(m, f(x))) -> Left(m, Nt.Res.goto(d, n, f)):
  match d:
    case Some{Nt.Fun{_, +k, +c}}:
      goto.if(Nat.is_eq(k, n), c, m, f, next)
    case None{}:
      Unit{}

def num(w: Maybe<&2, Nt.Wd>, +m: Nat, -f: Nat -> Nt.Res, next: @+x: Nat -> Left(m, f(x))) -> Left(m, Nt.Res.num(w, f)):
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

def byte.n(n: Nat, +b: Word(n), +m: Nat, -f: Word(8n) -> Nt.Res, next: @+x: Word(8n) -> Left(m, f(x))) -> Left(m, Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f)):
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

def byte(w: Maybe<&2, Nt.Wd>, +m: Nat, -f: Word(8n) -> Nt.Res, next: @+x: Word(8n) -> Left(m, f(x))) -> Left(m, Nt.Res.byte(w, f)):
  match w:
    case Some{Nt.Wd.word{+n, +b}}:
      byte.n(n, b, m, f, next)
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
def left(n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Left(n, Ho.run(n, c, ls, s, fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      word(Nt.State.exp(s, e, ls), n0, w => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => left(n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{+o, +x, +y, +h, +k}:
      if(Nt.State.test(s, o, x, y, ls), n0, u => Ho.run(n0, h, ls, s, fs), u => Ho.run(n0, k, ls, s, fs), left(n0, h, ls, s, fs), left(n0, k, ls, s, fs))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      words(Nt.State.exps(s, es, ls), n0, ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +ws => made(Nt.State.cell(s, t, ws), n0, w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => left(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), n0, b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Ho.run(n0, d, ls, s2, fs))), +b => word(Nt.State.exp(s, e, ls), n0, w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Ho.run(n0, d, ls, s2, fs)), +w => state(Nt.State.store(s, b, w), n0, s2 => Ho.run(n0, d, ls, s2, fs), +s2 => left(n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      word(Nt.State.exp(s, e, ls), n0, w => Ho.run(n0, d, ls, Nt.State.set(s, i, w), fs), +w => left(n0, d, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), n0, q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Ho.run(n0, d, ls, s2, fs))), +q => byte(Nt.State.exp(s, e, ls), n0, b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Ho.run(n0, d, ls, s2, fs)), +b => state(Nt.State.put(s, q, b), n0, s2 => Ho.run(n0, d, ls, s2, fs), +s2 => left(n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.grow{+e, +d}:
      num(Nt.State.exp(s, e, ls), n0, k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => made(Nt.State.grow(s, k), n0, w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => left(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), n0, w => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => left(n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      word(Nt.State.exp(s, e, ls), n0, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Ho.run(n0, d, ls, s2, fs)), +w => state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), n0, s2 => Ho.run(n0, d, ls, s2, fs), +s2 => left(n0, d, ls, s2, fs)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      num(Nt.State.exp(s, e, ls), n0, k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => made(Nt.State.flat.grow(s, k), n0, w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => left(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case 0n Nt.Ins.call{_, _, _}:
      Unit{}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      words(Nt.State.exps(s, es, ls), 1n+p, ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), 1n+p, b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => then(Nt.Ins.run(p, b, ws, s, fs), 1n+p, w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => left(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d}:
      fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), 0n, w => Ho.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, +w => left(0n, d, Nt.Wds.snoc(ls, w), s, fs), Unit{})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), 1n+p, w => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), +w => left(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), words(Nt.State.exps(s, es, ls), 1n+p, ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), 1n+p, b => Ho.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => need(Nt.Ins.run(p, b, ws, s, fs), 1n+p, w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => left(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{_, _}:
      Unit{}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      words(Nt.State.exps(s, es, ls), 1n+p, ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Ho.tail(p, f, ws, s)), +ws => code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), 1n+p, _ => Ho.tail(p, f, ws, s), +b => {==}))
    case 0n Nt.Ins.goto{_, _}:
      Unit{}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      words(Nt.State.exps(s, es, ls), 1n+p, ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s))), +ws => word(Nt.State.exp(s, i, ls), 1n+p, x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s)), +x => goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), 1n+p, _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s), +b => {==})))
    case 0n Nt.Ins.ret{+e}:
      word(Nt.State.exp(s, e, ls), 0n, w => Ho.done(w, s), +w => Unit{})
    case 0n Nt.Ins.trap{}:
      Unit{}
    case 1n+(+k) Nt.Ins.ret{+e}:
      word(Nt.State.exp(s, e, ls), 1n+k, w => Ho.done(w, s), +w => Unit{})
    case 1n+_ Nt.Ins.trap{}:
      Unit{}

# LEMMA
def less(+n: Nat, +c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs(), +p: Nat, +f: Nt.Fn, +us: P.Wds(), +t: Nt.State, e: {Ho.run(n, c, ls, s, fs) == Ho.tail(p, f, us, t) : Nt.Res}) -> {n == 1n+p : Nat}:
  (%e : Left(n, _); left(n, c, ls, s, fs))
