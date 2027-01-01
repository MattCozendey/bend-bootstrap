# A run loses no page
# ===================
#
# The memory only grows. This is so for any code and any list of functions.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss

def Wds() -> Data:
  List<&2, Nt.Wd>

# the state s has k pages, or more
def Up(+k: Nat, s: Nt.State) -> Data:
  match s:
    case Nt.State{_, _, +pages, _, _}:
      Gc.Le(k, pages)

def P(+k: Nat, r: Nt.Res) -> Data:
  match r:
    case Nt.Res.ret{_, +s}:
      Up(k, s)
    case _:
      Unit

# One step
# --------

def word(+k: Nat, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, h: @+x: Nt.Wd -> P(k, f(x))) -> P(k, Nt.Res.word(w, x => f(x))):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def words(+k: Nat, w: Maybe<&2, Wds()>, -f: Wds() -> Nt.Res, h: @+x: Wds() -> P(k, f(x))) -> P(k, Nt.Res.words(w, x => f(x))):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def test(+k: Nat, b: Maybe<&2, Bool>, -f: Nt.Res, -g: Nt.Res, h: P(k, f), i: P(k, g)) -> P(k, Nt.Res.if(b, u => f, u => g)):
  match b:
    case Some{True{}}:
      h
    case Some{False{}}:
      i
    case None{}:
      Unit{}

def Q(+k: Nat, r: Nt.Made) -> Data:
  match r:
    case Nt.Made{_, +s}:
      Up(k, s)
    case Nt.Made.wrong{}:
      Unit

def made(+k: Nat, r: Nt.Made, q: Q(k, r), -f: Nt.Wd -> Nt.State -> Nt.Res, h: @+x: Nt.Wd -> @+s: Nt.State -> Up(k, s) -> P(k, f(x)(s))) -> P(k, Nt.Res.made(r, x => s => f(x)(s))):
  match r:
    case Nt.Made{+w, +s}:
      h(w)(s)(q)
    case Nt.Made.wrong{}:
      Unit{}

def S(+k: Nat, r: Maybe<&2, Nt.State>) -> Data:
  match r:
    case Some{+s}:
      Up(k, s)
    case None{}:
      Unit

def state(+k: Nat, r: Maybe<&2, Nt.State>, q: S(k, r), -f: Nt.State -> Nt.Res, h: @+s: Nt.State -> Up(k, s) -> P(k, f(s))) -> P(k, Nt.Res.state(r, s => f(s))):
  match r:
    case Some{+s}:
      h(s)(q)
    case None{}:
      Unit{}

def num(+k: Nat, w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, h: @+x: Nat -> P(k, f(x))) -> P(k, Nt.Res.num(w, x => f(x))):
  match w:
    case None{}:
      Unit{}
    case Some{Nt.Wd.num{+n}}:
      h(n)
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

def then(+k: Nat, r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, p: P(k, r), h: @+x: Nt.Wd -> @+s: Nt.State -> Up(k, s) -> P(k, f(x)(s))) -> P(k, Nt.Res.then(r, x => s => f(x)(s))):
  match r:
    case Nt.Res.ret{+w, +s}:
      h(w)(s)(p)
    case Nt.Res.trap{}:
      Unit{}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      Unit{}

def need.if(+k: Nat, z: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, +p: Up(k, s), h: P(k, f(w)(s))) -> P(k, Nt.Res.need.if(z, w, s, x => t => f(x)(t))):
  match z:
    case Some{True{}}:
      p
    case Some{False{}}:
      h
    case None{}:
      Unit{}

def need(+k: Nat, r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, +p: P(k, r), h: @+x: Nt.Wd -> @+s: Nt.State -> Up(k, s) -> P(k, f(x)(s))) -> P(k, Nt.Res.need(r, x => s => f(x)(s))):
  match r:
    case Nt.Res.ret{+w, +s}:
      need.if(k, Nt.Test.run(Nt.Test.none{}, w, w), w, s, x => t => f(x)(t), p, h(w)(s)(p))
    case Nt.Res.trap{}:
      Unit{}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      Unit{}

def fix(+k: Nat, b: Maybe<&2, Bool>, +w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Res, h: @+x: Nt.Wd -> P(k, f(x)), e: P(k, g)) -> P(k, Nt.Res.fix(b, w, x => f(x), u => g)):
  match b:
    case Some{True{}}:
      word(k, w, x => f(x), h)
    case Some{False{}}:
      e
    case None{}:
      Unit{}

def code(+k: Nat, c: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, h: @+a: Nt.Ins -> @e: {c == Some{a} : Maybe<&2, Nt.Ins>} -> P(k, f(a))) -> P(k, Nt.Res.code(c, a => f(a))):
  match c:
    case Some{+a}:
      h(a)({==})
    case None{}:
      Unit{}

def byte.n(n: Nat, +b: Word(n), +k: Nat, -f: Word(8n) -> Nt.Res, h: @+x: Word(8n) -> P(k, f(x))) -> P(k, Nt.Res.byte(Some{Nt.Wd.word{n, b}}, x => f(x))):
  match n:
    case 0n:
      Unit{}
    case 1n:
      Unit{}
    case 2n:
      Unit{}
    case 3n:
      Unit{}
    case 4n:
      Unit{}
    case 5n:
      Unit{}
    case 6n:
      Unit{}
    case 7n:
      Unit{}
    case 8n:
      h(b)
    case 9n+_:
      Unit{}

def byte(w: Maybe<&2, Nt.Wd>, +k: Nat, -f: Word(8n) -> Nt.Res, h: @+x: Word(8n) -> P(k, f(x))) -> P(k, Nt.Res.byte(w, x => f(x))):
  match w:
    case None{}:
      Unit{}
    case Some{Nt.Wd.num{_}}:
      Unit{}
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
    case Some{Nt.Wd.word{+n, +b}}:
      byte.n(n, b, k, x => f(x), h)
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

def adr(+k: Nat, w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, h: @+x: Nat -> P(k, f(x))) -> P(k, Nt.Res.adr(w, x => f(x))):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def place(+k: Nat, w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, h: @+x: Nt.Place -> P(k, f(x))) -> P(k, Nt.Res.place(w, x => f(x))):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def goto.if(ok: Bool, +k: Nat, +c: Nt.Ins, -f: Nt.Ins -> Nt.Res, h: @+a: Nt.Ins -> P(k, f(a))) -> P(k, Nt.Res.goto.if(ok, c, a => f(a))):
  match ok:
    case True{}:
      h(c)
    case False{}:
      Unit{}

def goto(d: Maybe<&2, Nt.Fun>, +k: Nat, +n: Nat, -f: Nt.Ins -> Nt.Res, h: @+a: Nt.Ins -> P(k, f(a))) -> P(k, Nt.Res.goto(d, n, a => f(a))):
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      goto.if(Nat.is_eq(m, n), k, c, a => f(a), h)
    case None{}:
      Unit{}

# One write
# ---------

def store.if(ok: Bool, +k: Nat, +m: Wds(), +gs: Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +a: Nat, +w: Nt.Wd, h: Gc.Le(k, pages)) -> S(k, Nt.State.store.if(ok, a, w, m, gs, pages, max, oks)):
  match ok:
    case True{}:
      h
    case False{}:
      Unit{}

def store(+k: Nat, s: Nt.State, +a: Nat, +w: Nt.Wd, h: Up(k, s)) -> S(k, Nt.State.store(s, a, w)):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      store.if(Nt.Mem.has(a, pages) && Bool.not(Nat.is_eq(a, Nt.Flat.at())), k, m, gs, pages, max, oks, a, w, h)

def put.of(w: Maybe<&2, Nt.Wd>, +k: Nat, +s: Nt.State, +a: Nat, h: Up(k, s)) -> S(k, Nt.State.put.of(w, s, a)):
  match w:
    case Some{+x}:
      store(k, s, a, x, h)
    case None{}:
      Unit{}

def put(+k: Nat, +s: Nt.State, p: Nt.Place, +b: Word(8n), h: Up(k, s)) -> S(k, Nt.State.put(s, p, b)):
  match p:
    case Nt.Place{+a, +i}:
      put.of(Nt.Raw.put(i, Nt.State.get(s, a), b), k, s, a, h)

def set(+k: Nat, s: Nt.State, +i: Nat, +w: Nt.Wd, h: Up(k, s)) -> Up(k, Nt.State.set(s, i, w)):
  match s:
    case Nt.State{_, _, _, _, _}:
      h

def cell.if(ok: Bool, +k: Nat, +t: Nt.Cell, +ws: Wds(), +a: Nat, +m: Wds(), +gs: Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, h: Gc.Le(k, pages)) -> Q(k, Nt.State.cell.if(ok, t, ws, a, m, gs, pages, max, oks)):
  match ok:
    case True{}:
      h
    case False{}:
      Unit{}

def flat.of(+k: Nat, w: Maybe<&2, Nt.Wd>, s: Nt.State, h: Up(k, s)) -> S(k, Nt.State.flat.of(w, s)):
  match w s:
    case Some{_} Nt.State{_, _, _, _, _}:
      h
    case None{} _:
      Unit{}

def grow.ok(ok: Bool, +k: Nat, +n: Nat, +m: Wds(), +gs: Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, h: Gc.Le(k, pages)) -> Q(k, Nt.State.grow.ok(ok, n, m, gs, pages, max, oks)):
  match ok:
    case True{}:
      K.le.trans(k, pages, Nat.add(n, pages), h, L.le.up(n, pages))
    case False{}:
      h

def grow.if(in: Bool, oks: List<&2, Bool>, +k: Nat, +n: Nat, +m: Wds(), +gs: Wds(), +pages: Nat, +max: Nat, h: Gc.Le(k, pages)) -> Q(k, Nt.State.grow.if(in, n, m, gs, pages, max, oks)):
  match in oks:
    case True{} Con{+ok, +rest}:
      grow.ok(ok, k, n, m, gs, pages, max, rest, h)
    case True{} Nil{}:
      grow.ok(True{}, k, n, m, gs, pages, max, Nil{}, h)
    case False{} _:
      h

def grow(+k: Nat, s: Nt.State, +n: Nat, h: Up(k, s)) -> Q(k, Nt.State.grow(s, n)):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      grow.if(Nat.is_le(Nat.add(n, pages), max), oks, k, n, m, gs, pages, max, h)

def flat.ok(ok: Bool, +k: Nat, +n: Nat, +f: Nt.Wd, +m: Wds(), +gs: Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, h: Gc.Le(k, pages)) -> Q(k, Nt.State.flat.grow.ok(ok, n, f, m, gs, pages, max, oks)):
  match ok:
    case True{}:
      h
    case False{}:
      h

def flat.if(in: Bool, oks: List<&2, Bool>, +k: Nat, +n: Nat, +f: Nt.Wd, +m: Wds(), +gs: Wds(), +pages: Nat, +max: Nat, h: Gc.Le(k, pages)) -> Q(k, Nt.State.flat.grow.if(in, n, f, m, gs, pages, max, oks)):
  match in oks:
    case True{} Con{+ok, +rest}:
      flat.ok(ok, k, n, f, m, gs, pages, max, rest, h)
    case True{} Nil{}:
      flat.ok(True{}, k, n, f, m, gs, pages, max, Nil{}, h)
    case False{} _:
      h

def flat.grow(+k: Nat, s: Nt.State, +n: Nat, h: Up(k, s)) -> Q(k, Nt.State.flat.grow(s, n)):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +f = Nt.Mem.get(m, Nt.Flat.at())
      flat.if(Nat.is_le(Nat.add(n, Nt.Flat.pages(f)), max), oks, k, n, f, m, gs, pages, max, h)

def cell(+k: Nat, s: Nt.State, +t: Nt.Cell, +ws: Wds(), up: Up(k, s)) -> Q(k, Nt.State.cell(s, t, ws)):
  match s:
    case Nt.State{_, Nil{}, _, _, _}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.num{_}, +gs}, +pages, +max, +oks}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.ptr{_, _, _, _}, +gs}, +pages, +max, +oks}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.ctor{_}, +gs}, +pages, +max, +oks}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.odd{_}, +gs}, +pages, +max, +oks}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.lab{_}, +gs}, +pages, +max, +oks}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.rfl{}, +gs}, +pages, +max, +oks}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.opq{}, +gs}, +pages, +max, +oks}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.nil{}, +gs}, +pages, +max, +oks}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.nat{_}, +gs}, +pages, +max, +oks}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.word{_, _}, +gs}, +pages, +max, +oks}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.u32{_}, +gs}, +pages, +max, +oks}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.fun{_}, +gs}, +pages, +max, +oks}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.exp{_}, +gs}, +pages, +max, +oks}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.none{}, +gs}, +pages, +max, +oks}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.hdr{_, _}, +gs}, +pages, +max, +oks}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.fwd{_}, +gs}, +pages, +max, +oks}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.adr{+h}, +gs}, +pages, +max, +oks}:
      cell.if(Nat.is_lt(Nt.Flat.at(), h) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, ws), h), Nat.mul(pages, Nt.Page.words())) && Nt.Cell.fits(t, List.length(&2, Nt.Wd, ws), ws), k, t, ws, h, m, gs, pages, max, oks, up)
    case Nt.State{+m, Con{Nt.Wd.arr{_, _, _, _}, +gs}, +pages, +max, +oks}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.flat{_, _}, +gs}, +pages, +max, +oks}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.slot{_, _}, +gs}, +pages, +max, +oks}:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.raw{_}, +gs}, +pages, +max, +oks}:
      Unit{}

# FACT: a run of any code, in any list, has no page less at its end
def goes(n: Nat, c: Nt.Ins, +k: Nat, +ls: Wds(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +h: Up(k, s)) -> P(k, Nt.Ins.run(n, c, ls, s, fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      word(k, Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => goes(n0, d, k, Nt.Wds.snoc(ls, w), s, fs, h))
    case +n0 Nt.Ins.if{+o, +x, +y, +t, +m}:
      test(k, Nt.State.test(s, o, x, y, ls), Nt.Ins.run(n0, t, ls, s, fs), Nt.Ins.run(n0, m, ls, s, fs), goes(n0, t, k, ls, s, fs, h), goes(n0, m, k, ls, s, fs, h))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      words(k, Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +ws => made(k, Nt.State.cell(s, t, ws), cell(k, s, t, ws, h), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => +h2 => goes(n0, d, k, Nt.Wds.snoc(ls, w), s2, fs, h2)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      adr(k, Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), +b =>
        word(k, Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), +w => state(k, Nt.State.store(s, b, w), store(k, s, b, w, h), s2 => Nt.Ins.run(n0, d, ls, s2, fs), +s2 => +h2 => goes(n0, d, k, ls, s2, fs, h2))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      word(k, Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, i, w), fs), +w => goes(n0, d, k, ls, Nt.State.set(s, i, w), fs, set(k, s, i, w, h)))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      place(k, Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), +q =>
        byte(Nt.State.exp(s, e, ls), k, b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), +b => state(k, Nt.State.put(s, q, b), put(k, s, q, b, h), s2 => Nt.Ins.run(n0, d, ls, s2, fs), +s2 => +h2 => goes(n0, d, k, ls, s2, fs, h2))))
    case +n0 Nt.Ins.grow{+e, +d}:
      num(k, Nt.State.exp(s, e, ls), j => Nt.Res.made(Nt.State.grow(s, j), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +j => made(k, Nt.State.grow(s, j), grow(k, s, j, h), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => +h2 => goes(n0, d, k, Nt.Wds.snoc(ls, w), s2, fs, h2)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      word(k, Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => goes(n0, d, k, Nt.Wds.snoc(ls, w), s, fs, h))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      word(k, Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), +w =>
        state(k, Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), flat.of(k, Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s, h), s2 => Nt.Ins.run(n0, d, ls, s2, fs), +s2 => +h2 => goes(n0, d, k, ls, s2, fs, h2)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      num(k, Nt.State.exp(s, e, ls), j => Nt.Res.made(Nt.State.flat.grow(s, j), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +j => made(k, Nt.State.flat.grow(s, j), flat.grow(k, s, j, h), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => +h2 => goes(n0, d, k, Nt.Wds.snoc(ls, w), s2, fs, h2)))
    case 0n Nt.Ins.call{_, _, _}:
      Unit{}
    case 1n+(+p) Nt.Ins.call{+u, +es, +d}:
      words(k, Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws =>
        code(k, Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => _ =>
          then(k, Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), goes(p, b, k, ws, s, fs, h), +w => +s2 => +h2 => goes(1n+p, d, k, Nt.Wds.snoc(ls, w), s2, fs, h2))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d}:
      fix(k, Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), Nt.Res.more{}, +w => goes(0n, d, k, Nt.Wds.snoc(ls, w), s, fs, h), Unit{})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d}:
      fix(k, Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs),
        Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), +w => goes(1n+p, d, k, Nt.Wds.snoc(ls, w), s, fs, h),
        words(k, Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws =>
          code(k, Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => _ =>
            need(k, Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), goes(p, b, k, ws, s, fs, h), +w => +s2 => +h2 => goes(1n+p, d, k, Nt.Wds.snoc(ls, w), s2, fs, h2)))))
    case 0n Nt.Ins.jump{_, _}:
      Unit{}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      words(k, Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs)), +ws =>
        code(k, Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs), +b => _ => goes(p, b, k, ws, s, fs, h)))
    case 0n Nt.Ins.goto{_, _}:
      Unit{}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      words(k, Nt.State.exps(s, es, ls), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs))), +ws =>
        word(k, Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs)), +x =>
          goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), k, List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs), +b => goes(p, b, k, ws, s, fs, h))))
    case _ Nt.Ins.ret{+e}:
      word(k, Nt.State.exp(s, e, ls), w => Nt.Res.ret{w, s}, +w => h)
    case _ Nt.Ins.trap{}:
      Unit{}

# FACT: a call of the program too
def call(+k: Nat, +n: Nat, o: Ss.Go, +ws: Wds(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +h: Up(k, s)) -> P(k, Ss.Go.run(n, o, ws, s, fs)):
  match o:
    case Ss.Go.jump{+f}:
      code(k, Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(n, b, ws, s, fs), +b => _ => goes(n, b, k, ws, s, fs, h))
    case Ss.Go.goto{+w}:
      goto(Nt.Fun.named(fs, Nt.Wd.fn(w)), k, List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(n, b, ws, s, fs), +b => goes(n, b, k, ws, s, fs, h))
