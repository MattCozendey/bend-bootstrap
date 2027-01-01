# The runs of a lane in a program with more functions
# ==================================================
#
# As ./alone_more.bend, for the run that keeps a rule and for the runs up to the next function: where they do not go wrong with the functions of Select, they are the same with all functions of the linked program. Generated from
# ../../../../Compiler/Native/proofs/checked.bend, checked_passes.bend, checked_hop.bend and hop.bend.
#
# LEMMA passes: the way to a stop. LEMMA stop, ends: what Ways.law of ./lanes_ways.bend asks of an aim. LEMMA hop: the run of Native up to the next function.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same_res.bend as Sr
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hc
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./alone_more.bend as Mr

def May() -> Data:
  Maybe<&2, Nt.Fun>

def Wds() -> Data:
  List<&2, Nt.Wd>

def yes(a: Nt.Res) -> Mr.Rel(a, a):
  match a:
    case Nt.Res.ret{_, _}:
      {==}
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      {==}

def Wrong(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.wrong{}:
      True{}
    case _:
      False{}

# a result that is not wrong is the same
def same.of(r: Nt.Res, +b: Nt.Res, n: {Wrong(r) == False{} : Bool}, h: Mr.Rel(r, b)) -> {b == r : Nt.Res}:
  match r n h:
    case Nt.Res.ret{+w, +s} _ e:
      Equal.sym(Nt.Res, Nt.Res.ret{w, s}, b, e)
    case Nt.Res.trap{} _ e:
      Equal.sym(Nt.Res, Nt.Res.trap{}, b, e)
    case Nt.Res.wrong{} n _:
      K.ft({b == Nt.Res.wrong{} : Nt.Res}, n)
    case Nt.Res.more{} _ e:
      Equal.sym(Nt.Res, Nt.Res.more{}, b, e)

def same(+r: Nt.Res, +b: Nt.Res, +a: Nt.Res, +e: {a == r : Nt.Res}, +n: {Wrong(r) == False{} : Bool}, +h: Mr.Rel(a, b)) -> {b == r : Nt.Res}:
  same.of(r, b, n, (%e : Mr.Rel(_, b); h))

# the functions that a run with a rule finds
def plain.if(m: Bool, +a: May(), +b: May(), h: Mr.Finds(a, b)) -> Mr.Finds(Bool.pick(May(), m, None{}, a), Bool.pick(May(), m, None{}, b)):
  match m:
    case True{}:
      Inl{{==}}
    case False{}:
      h

def plain(+nr: Ck.Rule, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs), +f: Nt.Fn) -> Mr.Finds(Ck.Plain.find(nr, fs, f), Ck.Plain.find(nr, gs, f)):
  plain.if(Ck.Marked(nr, f), Nt.Fun.find(fs, f), Nt.Fun.find(gs, f), Mr.finds(fs, gs, m, f))

def plain.named(+nr: Ck.Rule, f: Maybe<&2, Nt.Fn>, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs)) -> Mr.Finds(Ck.Plain.named(nr, fs, f), Ck.Plain.named(nr, gs, f)):
  match f:
    case Some{+g}:
      plain(nr, fs, gs, m, g)
    case None{}:
      Inl{{==}}

# A call of a function with a mark
# --------------------------------

def meet.wrong(r: Nt.Res, +y: Nt.Res, +q: Nt.Res, h: Mr.Rel(r, q)) -> Mr.Rel(Ck.Meet(Nt.Res.wrong{}, r), Ck.Meet(y, q)):
  match r h:
    case Nt.Res.ret{_, Nt.State{_, _, _, _, _}} _:
      Unit{}
    case Nt.Res.trap{} _:
      Unit{}
    case Nt.Res.wrong{} _:
      Unit{}
    case Nt.Res.more{} e:
      %e : Mr.Rel(Nt.Res.more{}, Ck.Meet(y, _))
      %Equal.sym(Bool, Bool.or(Ck.Is.more(y), True{}), True{}, K.or.t(Ck.Is.more(y))) : {Nt.Res.more{} == Bool.pick(Nt.Res, _, Nt.Res.more{}, Bool.pick(Nt.Res, Sr.Same(y, Nt.Res.more{}), Nt.Res.more{}, Nt.Res.wrong{})) : Nt.Res}
      {==}

def meet.none(x: Nt.Res, +y: Nt.Res) -> Mr.Rel(Ck.Meet(x, Nt.Res.wrong{}), Ck.Meet(x, y)):
  match x:
    case Nt.Res.ret{_, Nt.State{_, _, _, _, _}}:
      Unit{}
    case Nt.Res.trap{}:
      Unit{}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      {==}

def meet.eq(+x: Nt.Res, r: Nt.Res, +q: Nt.Res, k: Mr.Rel(r, q)) -> Mr.Rel(Ck.Meet(x, r), Ck.Meet(x, q)):
  match r k:
    case Nt.Res.ret{+w, +s} e:
      %e : Mr.Rel(Ck.Meet(x, Nt.Res.ret{w, s}), Ck.Meet(x, _))
      yes(Ck.Meet(x, Nt.Res.ret{w, s}))
    case Nt.Res.trap{} e:
      %e : Mr.Rel(Ck.Meet(x, Nt.Res.trap{}), Ck.Meet(x, _))
      yes(Ck.Meet(x, Nt.Res.trap{}))
    case Nt.Res.wrong{} _:
      meet.none(x, q)
    case Nt.Res.more{} e:
      %e : Mr.Rel(Ck.Meet(x, Nt.Res.more{}), Ck.Meet(x, _))
      yes(Ck.Meet(x, Nt.Res.more{}))

def meet(a: Nt.Res, +b: Nt.Res, +r: Nt.Res, +q: Nt.Res, h: Mr.Rel(a, b), +k: Mr.Rel(r, q)) -> Mr.Rel(Ck.Meet(a, r), Ck.Meet(b, q)):
  match a h:
    case Nt.Res.ret{+w, +s} e:
      %e : Mr.Rel(Ck.Meet(Nt.Res.ret{w, s}, r), Ck.Meet(_, q))
      meet.eq(Nt.Res.ret{w, s}, r, q, k)
    case Nt.Res.trap{} e:
      %e : Mr.Rel(Ck.Meet(Nt.Res.trap{}, r), Ck.Meet(_, q))
      meet.eq(Nt.Res.trap{}, r, q, k)
    case Nt.Res.wrong{} _:
      meet.wrong(r, b, q, k)
    case Nt.Res.more{} e:
      %e : Mr.Rel(Ck.Meet(Nt.Res.more{}, r), Ck.Meet(_, q))
      meet.eq(Nt.Res.more{}, r, q, k)

def mark.ok(ok: Bool, +a: Nt.Res, +b: Nt.Res, +r: Nt.Res, +q: Nt.Res, h: Mr.Rel(a, b), +k: Mr.Rel(r, q)) -> Mr.Rel(Bool.pick(Nt.Res, ok, Ck.Meet(a, r), Nt.Res.wrong{}), Bool.pick(Nt.Res, ok, Ck.Meet(b, q), Nt.Res.wrong{})):
  match ok:
    case True{}:
      meet(a, b, r, q, h, k)
    case False{}:
      Unit{}

def mark(e: Maybe<&2, Bm.Entry>, +ok: Bool, +a: Nt.Res, +b: Nt.Res, f: @+ws: Wds() -> @+s: Nt.State -> Nt.Res, g: @+ws: Wds() -> @+s: Nt.State -> Nt.Res, h: Mr.Rel(a, b), k: @+ws: Wds() -> @+s: Nt.State -> Mr.Rel(f(ws)(s), g(ws)(s))) -> Mr.Rel(Ck.Mark.run(e, ok, a, f), Ck.Mark.run(e, ok, b, g)):
  match e:
    case Some{Bm.Entry{+ws, +s}}:
      mark.ok(ok, a, b, f(ws)(s), g(ws)(s), h, k(ws)(s))
    case None{}:
      Unit{}

def call.if(m: Bool, +nr: Ck.Rule, +f0: Nt.Fn, +ws: Wds(), +s: Nt.State, +a: Nt.Res, +b: Nt.Res, f: @+ws: Wds() -> @+s: Nt.State -> Nt.Res, g: @+ws: Wds() -> @+s: Nt.State -> Nt.Res, h: Mr.Rel(a, b), k: @+ws: Wds() -> @+s: Nt.State -> Mr.Rel(f(ws)(s), g(ws)(s))) -> Mr.Rel(Ck.Call.if(m, nr, f0, ws, s, a, f), Ck.Call.if(m, nr, f0, ws, s, b, g)):
  match m:
    case True{}:
      mark(Bm.Fn.entry(f0, ws, s), Ck.Spots.ok(nr, Bm.Fn.writes(f0, ws, s)), a, b, f, g, h, k)
    case False{}:
      k(ws)(s)

def call(+nr: Ck.Rule, +f0: Nt.Fn, +ws: Wds(), +s: Nt.State, +a: Nt.Res, +b: Nt.Res, f: @+ws: Wds() -> @+s: Nt.State -> Nt.Res, g: @+ws: Wds() -> @+s: Nt.State -> Nt.Res, h: Mr.Rel(a, b), k: @+ws: Wds() -> @+s: Nt.State -> Mr.Rel(f(ws)(s), g(ws)(s))) -> Mr.Rel(Ck.Call.run(nr, f0, ws, s, a, f), Ck.Call.run(nr, f0, ws, s, b, g)):
  call.if(Ck.Marked(nr, f0), nr, f0, ws, s, a, b, f, g, h, k)

# The need of ../../../../Compiler/Native/proofs/hop.bend
def need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: @+x: Nt.Wd -> @+s: Nt.State -> Mr.Rel(f(x)(s), g(x)(s))) -> Mr.Rel(Ho.need.if(b, w, s, f), Ho.need.if(b, w, s, g)):
  match b:
    case Some{True{}}:
      {==}
    case Some{False{}}:
      h(w)(s)
    case None{}:
      Unit{}

def need.same(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: @+x: Nt.Wd -> @+s: Nt.State -> Mr.Rel(f(x)(s), g(x)(s))) -> Mr.Rel(Ho.need(r, f), Ho.need(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, g, h)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      {==}

def need(+r: Nt.Res, +q: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, a: Mr.Rel(r, q), h: @+x: Nt.Wd -> @+s: Nt.State -> Mr.Rel(f(x)(s), g(x)(s))) -> Mr.Rel(Ho.need(r, f), Ho.need(q, g)):
  Mr.both(r, q, a, x => y => Mr.Rel(Ho.need(x, f), Ho.need(y, g)), _ => Unit{}, x => need.same(x, f, g, h))

# The runs
# --------

# LEMMA: the run that keeps a rule
def ins(+nr: Ck.Rule, n: Nat, c: Nt.Ins, +ls: Wds(), +s: Nt.State, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs)) -> Mr.Rel(Ck.Ins.run(nr, n, c, ls, s, fs), Ck.Ins.run(nr, n, c, ls, s, gs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      Mr.word(Ck.State.exp(nr, s, e, ls), w => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => ins(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, gs, m))
    case +n0 Nt.Ins.if{+o, +x, +y, +h1, +m1}:
      Mr.test(Ck.State.test(nr, s, o, x, y, ls), u => Ck.Ins.run(nr, n0, h1, ls, s, fs), u => Ck.Ins.run(nr, n0, h1, ls, s, gs), u => Ck.Ins.run(nr, n0, m1, ls, s, fs), u => Ck.Ins.run(nr, n0, m1, ls, s, gs), ins(nr, n0, h1, ls, s, fs, gs, m), ins(nr, n0, m1, ls, s, fs, gs, m))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      Mr.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +ws => Mr.made(Ck.State.cell(nr, s, t, ws), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => ins(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      Mr.adr(Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs))), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Ck.Ins.run(nr, n0, d, ls, s2, gs))), +b => Mr.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs)), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Ck.Ins.run(nr, n0, d, ls, s2, gs)), +w => Mr.state(Ck.State.store(nr, s, b, w), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs), s2 => Ck.Ins.run(nr, n0, d, ls, s2, gs), +s2 => ins(nr, n0, d, ls, s2, fs, gs, m))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      Mr.word(Ck.State.exp(nr, s, e, ls), w => Ck.Ins.run(nr, n0, d, ls, Nt.State.set(s, i, w), fs), w => Ck.Ins.run(nr, n0, d, ls, Nt.State.set(s, i, w), gs), +w => ins(nr, n0, d, ls, Nt.State.set(s, i, w), fs, gs, m))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      Mr.place(Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), q => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs))), q => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Ck.Ins.run(nr, n0, d, ls, s2, gs))), +q => Mr.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs)), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Ck.Ins.run(nr, n0, d, ls, s2, gs)), +b => Mr.state(Ck.State.put(nr, s, q, b), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs), s2 => Ck.Ins.run(nr, n0, d, ls, s2, gs), +s2 => ins(nr, n0, d, ls, s2, fs, gs, m))))
    case +n0 Nt.Ins.grow{+e, +d}:
      Mr.num(Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +k => Mr.made(Nt.State.grow(s, k), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => ins(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      Mr.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => ins(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, gs, m))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      Mr.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Ck.Ins.run(nr, n0, d, ls, s2, gs)), +w => Mr.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs), s2 => Ck.Ins.run(nr, n0, d, ls, s2, gs), +s2 => ins(nr, n0, d, ls, s2, fs, gs, m)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      Mr.num(Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +k => Mr.made(Nt.State.flat.grow(s, k), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => ins(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))
    case 0n Nt.Ins.call{_, _, _}:
      {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      Mr.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, gs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, gs)), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs))), +ws => Mr.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, gs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, gs)), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)), Mr.finds(fs, gs, m, Nt.Fn.rt{f}), +b => Mr.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, gs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, gs)), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs), call(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, gs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, gs), Mr.ins(p, b, ws, s, fs, gs, m), +ws2 => +s0 => ins(nr, p, b, ws2, s0, fs, gs, m)), +w => +s2 => ins(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d}:
      Mr.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Ck.Ins.run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Ck.Ins.run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, gs), u => Nt.Res.more{}, u => Nt.Res.more{}, +w => ins(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, gs, m), {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      Mr.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, gs), u => Nt.Res.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), u => Nt.Res.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(nr, p, b, ws, s, gs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)))), +w => ins(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, gs, m), Mr.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(nr, p, b, ws, s, gs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs))), +ws => Mr.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), Ck.Plain.find(nr, gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), b => Nt.Res.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.need(Ck.Ins.run(nr, p, b, ws, s, gs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)), plain(nr, fs, gs, m, Nt.Fn.rt{f}), +b => Mr.need(Ck.Ins.run(nr, p, b, ws, s, fs), Ck.Ins.run(nr, p, b, ws, s, gs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs), ins(nr, p, b, ws, s, fs, gs, m), +w => +s2 => ins(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))))
    case 0n Nt.Ins.jump{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      Mr.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(nr, p, b, ws, s, fs)), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, gs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(nr, p, b, ws, s, gs)), +ws => Mr.code(Ck.Plain.find(nr, fs, f), Ck.Plain.find(nr, gs, f), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(nr, p, b, ws, s, fs), b => Ck.Ins.run(nr, p, b, ws, s, gs), plain(nr, fs, gs, m, f), +b => ins(nr, p, b, ws, s, fs, gs, m)))
    case 0n Nt.Ins.goto{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      Mr.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.word(Ck.State.exp(nr, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(nr, p, b, ws, s, fs))), ws => Nt.Res.word(Ck.State.exp(nr, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(nr, gs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(nr, p, b, ws, s, gs))), +ws => Mr.word(Ck.State.exp(nr, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(nr, p, b, ws, s, fs)), x => Nt.Res.goto(Ck.Plain.named(nr, gs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(nr, p, b, ws, s, gs)), +x => Mr.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), Ck.Plain.named(nr, gs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(nr, p, b, ws, s, fs), b => Ck.Ins.run(nr, p, b, ws, s, gs), plain.named(nr, Nt.Wd.fn(x), fs, gs, m), +b => ins(nr, p, b, ws, s, fs, gs, m))))
    case 0n Nt.Ins.ret{+e}:
      Mr.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.ret{w, s}, w => Nt.Res.ret{w, s}, +w => {==})
    case 0n Nt.Ins.trap{}:
      {==}
    case 1n+_ Nt.Ins.ret{+e}:
      Mr.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.ret{w, s}, w => Nt.Res.ret{w, s}, +w => {==})
    case 1n+_ Nt.Ins.trap{}:
      {==}

# up to the next function
def rule.hop(+nr: Ck.Rule, n: Nat, c: Nt.Ins, +ls: Wds(), +s: Nt.State, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs)) -> Mr.Rel(Hc.run(nr, n, c, ls, s, fs), Hc.run(nr, n, c, ls, s, gs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      Mr.word(Ck.State.exp(nr, s, e, ls), w => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => rule.hop(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, gs, m))
    case +n0 Nt.Ins.if{+o, +x, +y, +h1, +m1}:
      Mr.test(Ck.State.test(nr, s, o, x, y, ls), u => Hc.run(nr, n0, h1, ls, s, fs), u => Hc.run(nr, n0, h1, ls, s, gs), u => Hc.run(nr, n0, m1, ls, s, fs), u => Hc.run(nr, n0, m1, ls, s, gs), rule.hop(nr, n0, h1, ls, s, fs, gs, m), rule.hop(nr, n0, m1, ls, s, fs, gs, m))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      Mr.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +ws => Mr.made(Ck.State.cell(nr, s, t, ws), w => s2 => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => rule.hop(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      Mr.adr(Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Hc.run(nr, n0, d, ls, s2, fs))), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Hc.run(nr, n0, d, ls, s2, gs))), +b => Mr.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Hc.run(nr, n0, d, ls, s2, fs)), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Hc.run(nr, n0, d, ls, s2, gs)), +w => Mr.state(Ck.State.store(nr, s, b, w), s2 => Hc.run(nr, n0, d, ls, s2, fs), s2 => Hc.run(nr, n0, d, ls, s2, gs), +s2 => rule.hop(nr, n0, d, ls, s2, fs, gs, m))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      Mr.word(Ck.State.exp(nr, s, e, ls), w => Hc.run(nr, n0, d, ls, Nt.State.set(s, i, w), fs), w => Hc.run(nr, n0, d, ls, Nt.State.set(s, i, w), gs), +w => rule.hop(nr, n0, d, ls, Nt.State.set(s, i, w), fs, gs, m))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      Mr.place(Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), q => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Hc.run(nr, n0, d, ls, s2, fs))), q => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Hc.run(nr, n0, d, ls, s2, gs))), +q => Mr.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Hc.run(nr, n0, d, ls, s2, fs)), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Hc.run(nr, n0, d, ls, s2, gs)), +b => Mr.state(Ck.State.put(nr, s, q, b), s2 => Hc.run(nr, n0, d, ls, s2, fs), s2 => Hc.run(nr, n0, d, ls, s2, gs), +s2 => rule.hop(nr, n0, d, ls, s2, fs, gs, m))))
    case +n0 Nt.Ins.grow{+e, +d}:
      Mr.num(Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +k => Mr.made(Nt.State.grow(s, k), w => s2 => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => rule.hop(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      Mr.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => rule.hop(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, gs, m))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      Mr.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Hc.run(nr, n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Hc.run(nr, n0, d, ls, s2, gs)), +w => Mr.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Hc.run(nr, n0, d, ls, s2, fs), s2 => Hc.run(nr, n0, d, ls, s2, gs), +s2 => rule.hop(nr, n0, d, ls, s2, fs, gs, m)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      Mr.num(Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +k => Mr.made(Nt.State.flat.grow(s, k), w => s2 => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Hc.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => rule.hop(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))
    case 0n Nt.Ins.call{_, _, _}:
      {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      Mr.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, gs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, gs)), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs))), +ws => Mr.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, gs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, gs)), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)), Mr.finds(fs, gs, m, Nt.Fn.rt{f}), +b => Mr.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, gs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, gs)), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs), call(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, gs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, gs), Mr.ins(p, b, ws, s, fs, gs, m), +ws2 => +s0 => ins(nr, p, b, ws2, s0, fs, gs, m)), +w => +s2 => rule.hop(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d}:
      Mr.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Hc.run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Hc.run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, gs), u => Nt.Res.more{}, u => Nt.Res.more{}, +w => rule.hop(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, gs, m), {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      Mr.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, gs), u => Nt.Res.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), u => Nt.Res.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Ck.Ins.run(nr, p, b, ws, s, gs), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)))), +w => rule.hop(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, gs, m), Mr.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Ck.Ins.run(nr, p, b, ws, s, gs), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs))), +ws => Mr.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), Ck.Plain.find(nr, gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), b => Ho.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Ho.need(Ck.Ins.run(nr, p, b, ws, s, gs), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)), plain(nr, fs, gs, m, Nt.Fn.rt{f}), +b => need(Ck.Ins.run(nr, p, b, ws, s, fs), Ck.Ins.run(nr, p, b, ws, s, gs), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Hc.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs), ins(nr, p, b, ws, s, fs, gs, m), +w => +s2 => rule.hop(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))))
    case 0n Nt.Ins.jump{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      Mr.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Ho.tail(p, f, ws, s)), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, f), List.length(&2, Nt.Wd, ws)), b => Ho.tail(p, f, ws, s)), +ws => Mr.code(Nt.Fun.find(fs, f), Nt.Fun.find(gs, f), List.length(&2, Nt.Wd, ws), b => Ho.tail(p, f, ws, s), b => Ho.tail(p, f, ws, s), Mr.finds(fs, gs, m, f), +b => {==}))
    case 0n Nt.Ins.goto{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      Mr.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.word(Ck.State.exp(nr, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s))), ws => Nt.Res.word(Ck.State.exp(nr, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(nr, gs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s))), +ws => Mr.word(Ck.State.exp(nr, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s)), x => Nt.Res.goto(Ck.Plain.named(nr, gs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s)), +x => Mr.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), Ck.Plain.named(nr, gs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s), b => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s), plain.named(nr, Nt.Wd.fn(x), fs, gs, m), +b => {==})))
    case 0n Nt.Ins.ret{+e}:
      Mr.word(Ck.State.exp(nr, s, e, ls), w => Ho.done(w, s), w => Ho.done(w, s), +w => {==})
    case 0n Nt.Ins.trap{}:
      {==}
    case 1n+_ Nt.Ins.ret{+e}:
      Mr.word(Ck.State.exp(nr, s, e, ls), w => Ho.done(w, s), w => Ho.done(w, s), +w => {==})
    case 1n+_ Nt.Ins.trap{}:
      {==}

# LEMMA
def hop(n: Nat, c: Nt.Ins, +ls: Wds(), +s: Nt.State, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs)) -> Mr.Rel(Ho.run(n, c, ls, s, fs), Ho.run(n, c, ls, s, gs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      Mr.word(Nt.State.exp(s, e, ls), w => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => hop(n0, d, Nt.Wds.snoc(ls, w), s, fs, gs, m))
    case +n0 Nt.Ins.if{+o, +x, +y, +h1, +m1}:
      Mr.test(Nt.State.test(s, o, x, y, ls), u => Ho.run(n0, h1, ls, s, fs), u => Ho.run(n0, h1, ls, s, gs), u => Ho.run(n0, m1, ls, s, fs), u => Ho.run(n0, m1, ls, s, gs), hop(n0, h1, ls, s, fs, gs, m), hop(n0, m1, ls, s, fs, gs, m))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      Mr.words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +ws => Mr.made(Nt.State.cell(s, t, ws), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => hop(n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      Mr.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Ho.run(n0, d, ls, s2, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Ho.run(n0, d, ls, s2, gs))), +b => Mr.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Ho.run(n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Ho.run(n0, d, ls, s2, gs)), +w => Mr.state(Nt.State.store(s, b, w), s2 => Ho.run(n0, d, ls, s2, fs), s2 => Ho.run(n0, d, ls, s2, gs), +s2 => hop(n0, d, ls, s2, fs, gs, m))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      Mr.word(Nt.State.exp(s, e, ls), w => Ho.run(n0, d, ls, Nt.State.set(s, i, w), fs), w => Ho.run(n0, d, ls, Nt.State.set(s, i, w), gs), +w => hop(n0, d, ls, Nt.State.set(s, i, w), fs, gs, m))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      Mr.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Ho.run(n0, d, ls, s2, fs))), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Ho.run(n0, d, ls, s2, gs))), +q => Mr.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Ho.run(n0, d, ls, s2, fs)), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Ho.run(n0, d, ls, s2, gs)), +b => Mr.state(Nt.State.put(s, q, b), s2 => Ho.run(n0, d, ls, s2, fs), s2 => Ho.run(n0, d, ls, s2, gs), +s2 => hop(n0, d, ls, s2, fs, gs, m))))
    case +n0 Nt.Ins.grow{+e, +d}:
      Mr.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +k => Mr.made(Nt.State.grow(s, k), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => hop(n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      Mr.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => hop(n0, d, Nt.Wds.snoc(ls, w), s, fs, gs, m))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      Mr.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Ho.run(n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Ho.run(n0, d, ls, s2, gs)), +w => Mr.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Ho.run(n0, d, ls, s2, fs), s2 => Ho.run(n0, d, ls, s2, gs), +s2 => hop(n0, d, ls, s2, fs, gs, m)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      Mr.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +k => Mr.made(Nt.State.flat.grow(s, k), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => hop(n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))
    case 0n Nt.Ins.call{_, _, _}:
      {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      Mr.words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, gs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs))), +ws => Mr.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, gs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)), Mr.finds(fs, gs, m, Nt.Fn.rt{f}), +b => Mr.then(Nt.Ins.run(p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, gs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs), Mr.ins(p, b, ws, s, fs, gs, m), +w => +s2 => hop(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d}:
      Mr.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Ho.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Ho.run(0n, d, Nt.Wds.snoc(ls, w), s, gs), u => Nt.Res.more{}, u => Nt.Res.more{}, +w => hop(0n, d, Nt.Wds.snoc(ls, w), s, fs, gs, m), {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      Mr.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s, gs), u => Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), u => Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Nt.Ins.run(p, b, ws, s, gs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)))), +w => hop(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, gs, m), Mr.words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Nt.Ins.run(p, b, ws, s, gs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs))), +ws => Mr.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), b => Ho.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Ho.need(Nt.Ins.run(p, b, ws, s, gs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)), Mr.finds(fs, gs, m, Nt.Fn.rt{f}), +b => need(Nt.Ins.run(p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, gs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs), Mr.ins(p, b, ws, s, fs, gs, m), +w => +s2 => hop(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))))
    case 0n Nt.Ins.jump{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      Mr.words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Ho.tail(p, f, ws, s)), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, f), List.length(&2, Nt.Wd, ws)), b => Ho.tail(p, f, ws, s)), +ws => Mr.code(Nt.Fun.find(fs, f), Nt.Fun.find(gs, f), List.length(&2, Nt.Wd, ws), b => Ho.tail(p, f, ws, s), b => Ho.tail(p, f, ws, s), Mr.finds(fs, gs, m, f), +b => {==}))
    case 0n Nt.Ins.goto{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      Mr.words(Nt.State.exps(s, es, ls), ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s))), ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(gs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s))), +ws => Mr.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s)), x => Nt.Res.goto(Nt.Fun.named(gs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s)), +x => Mr.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), Nt.Fun.named(gs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s), b => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s), Mr.named(Nt.Wd.fn(x), fs, gs, m), +b => {==})))
    case 0n Nt.Ins.ret{+e}:
      Mr.word(Nt.State.exp(s, e, ls), w => Ho.done(w, s), w => Ho.done(w, s), +w => {==})
    case 0n Nt.Ins.trap{}:
      {==}
    case 1n+_ Nt.Ins.ret{+e}:
      Mr.word(Nt.State.exp(s, e, ls), w => Ho.done(w, s), w => Ho.done(w, s), +w => {==})
    case 1n+_ Nt.Ins.trap{}:
      {==}

# The way to a stop
# -----------------

def d.word(r: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Data, -g: Nt.Wd -> Data, h: P.In.word(r, f), next: @+x0: Nt.Wd -> f(x0) -> g(x0)) -> P.In.word(r, g):
  match r:
    case Some{+a}:
      next(a)(h)
    case None{}:
      h

def d.words(r: Maybe<&2, Wds()>, -f: Wds() -> Data, -g: Wds() -> Data, h: P.In.words(r, f), next: @+x0: Wds() -> f(x0) -> g(x0)) -> P.In.words(r, g):
  match r:
    case Some{+a}:
      next(a)(h)
    case None{}:
      h

def d.made(r: Nt.Made, -f: Nt.Wd -> Nt.State -> Data, -g: Nt.Wd -> Nt.State -> Data, h: P.In.made(r, f), next: @+x0: Nt.Wd -> @+x1: Nt.State -> f(x0)(x1) -> g(x0)(x1)) -> P.In.made(r, g):
  match r:
    case Nt.Made{+a, +b}:
      next(a)(b)(h)
    case Nt.Made.wrong{}:
      h

def d.state(r: Maybe<&2, Nt.State>, -f: Nt.State -> Data, -g: Nt.State -> Data, h: P.In.state(r, f), next: @+x0: Nt.State -> f(x0) -> g(x0)) -> P.In.state(r, g):
  match r:
    case Some{+a}:
      next(a)(h)
    case None{}:
      h

def d.place(r: Maybe<&2, Nt.Place>, -f: Nt.Place -> Data, -g: Nt.Place -> Data, h: P.In.place(r, f), next: @+x0: Nt.Place -> f(x0) -> g(x0)) -> P.In.place(r, g):
  match r:
    case Some{+a}:
      next(a)(h)
    case None{}:
      h

def d.adr(r: Maybe<&2, Nat>, -f: Nat -> Data, -g: Nat -> Data, h: P.In.adr(r, f), next: @+x0: Nat -> f(x0) -> g(x0)) -> P.In.adr(r, g):
  match r:
    case Some{+a}:
      next(a)(h)
    case None{}:
      h

def d.maybe(r: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Data, -g: Nt.Ins -> Data, h: P.In.code(r, f), next: @+x0: Nt.Ins -> f(x0) -> g(x0)) -> P.In.code(r, g):
  match r:
    case Some{+a}:
      next(a)(h)
    case None{}:
      h

def d.then(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Data, -g: Nt.Wd -> Nt.State -> Data, h: P.In.then(r, f), next: @+x0: Nt.Wd -> @+x1: Nt.State -> f(x0)(x1) -> g(x0)(x1)) -> P.In.then(r, g):
  match r:
    case Nt.Res.ret{+a, +b}:
      next(a)(b)(h)
    case Nt.Res.trap{}:
      h
    case Nt.Res.wrong{}:
      h
    case Nt.Res.more{}:
      h

def d.byte(+r: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Data, -g: Word(8n) -> Data, h: P.In.byte(r, f), next: @+x: Word(8n) -> f(x) -> g(x)) -> P.In.byte(r, g):
  (+b, (a, i)) = h
  (b, (a, next(b)(i)))

def d.num(+r: Maybe<&2, Nt.Wd>, -f: Nat -> Data, -g: Nat -> Data, h: P.In.num(r, f), next: @+x: Nat -> f(x) -> g(x)) -> P.In.num(r, g):
  (+b, (a, i)) = h
  (b, (a, next(b)(i)))

def d.if(b: Maybe<&2, Bool>, -f: Unit -> Data, -f2: Unit -> Data, -g: Unit -> Data, -g2: Unit -> Data, h: P.In.if(b, f, g), yes: f(Unit{}) -> f2(Unit{}), no: g(Unit{}) -> g2(Unit{})) -> P.In.if(b, f2, g2):
  match b:
    case Some{True{}}:
      yes(h)
    case Some{False{}}:
      no(h)
    case None{}:
      h

def d.fix(b: Maybe<&2, Bool>, +w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Data, -f2: Nt.Wd -> Data, -g: Unit -> Data, -g2: Unit -> Data, h: P.In.fix(b, w, f, g), yes: @+x: Nt.Wd -> f(x) -> f2(x), no: g(Unit{}) -> g2(Unit{})) -> P.In.fix(b, w, f2, g2):
  match b:
    case Some{True{}}:
      d.word(w, f, f2, h, yes)
    case Some{False{}}:
      no(h)
    case None{}:
      h

# a result of the run with the functions fs, which is no wrong one
def d.res(r: Nt.Res, +q: Nt.Res, -f: Nt.Wd -> Nt.State -> Data, -g: Nt.Wd -> Nt.State -> Data, a: Mr.Rel(r, q), h: P.In.then(r, f), next: @+w: Nt.Wd -> @+s: Nt.State -> f(w)(s) -> g(w)(s)) -> P.In.then(q, g):
  match r a h:
    case Nt.Res.ret{+w, +s} e h:
      %e : P.In.then(_, g)
      next(w)(s)(h)
    case Nt.Res.trap{} _ h:
      Empty.absurd(P.In.then(q, g), h)
    case Nt.Res.wrong{} _ h:
      Empty.absurd(P.In.then(q, g), h)
    case Nt.Res.more{} _ h:
      Empty.absurd(P.In.then(q, g), h)

def d.need(+r: Nt.Res, +q: Nt.Res, -f: Nt.Wd -> Nt.State -> Data, -g: Nt.Wd -> Nt.State -> Data, +a: Mr.Rel(r, q), h: P.In.need(r, f), next: @+w: Nt.Wd -> @+s: Nt.State -> f(w)(s) -> g(w)(s)) -> P.In.need(q, g):
  (+w, (+s, (+e, (+b, i)))) = h
  (w, (s, (same(Nt.Res.ret{w, s}, q, r, e, {==}, a), (b, next(w)(s)(i)))))

def code.up(+d: May(), +e: May(), +n: Nat, +b: Nt.Ins, a: Mr.Finds(d, e), +h: {Nt.Fun.code(d, n) == Some{b} : Maybe<&2, Nt.Ins>}) -> {Nt.Fun.code(e, n) == Some{b} : Maybe<&2, Nt.Ins>}:
  match a:
    case Inl{+z}:
      K.none.some(Nt.Ins, {Nt.Fun.code(e, n) == Some{b} : Maybe<&2, Nt.Ins>}, b, (%z : {Nt.Fun.code(_, n) == Some{b} : Maybe<&2, Nt.Ins>}; h))
    case Inr{+z}:
      %z : {Nt.Fun.code(_, n) == Some{b} : Maybe<&2, Nt.Ins>}
      h

def d.code(+d: May(), +e: May(), +n: Nat, -f: Nt.Ins -> Data, -g: Nt.Ins -> Data, a: Mr.Finds(d, e), h: P.In.code(Nt.Fun.code(d, n), f), next: @+x: Nt.Ins -> f(x) -> g(x)) -> P.In.code(Nt.Fun.code(e, n), g):
  match a:
    case Inl{+z}:
      Empty.absurd(P.In.code(Nt.Fun.code(e, n), g), (%z : P.In.code(Nt.Fun.code(_, n), f); h))
    case Inr{+z}:
      %z : P.In.code(Nt.Fun.code(_, n), g)
      d.maybe(Nt.Fun.code(d, n), f, g, h, next)

def pick(b: Bool, -A: Data, -B: Data, -C: Data, h: P.Pick(b, A, B), next: B -> C) -> P.Pick(b, A, C):
  match b:
    case True{}:
      h
    case False{}:
      next(h)

# the function that comes
def enter(+nr: Ck.Rule, +p: Nat, +f: Nt.Fn, +ws: Wds(), +s: Nt.State, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs), +g: P.Stop, -F: Nt.Ins -> Data, -G: Nt.Ins -> Data, h: Pc.Enter(nr, p, f, ws, s, fs, g, F), next: @+b: Nt.Ins -> F(b) -> G(b)) -> Pc.Enter(nr, p, f, ws, s, gs, g, G):
  (+b, (+e, (+hit, z))) = h
  (b, (code.up(Ck.Plain.find(nr, fs, f), Ck.Plain.find(nr, gs, f), List.length(&2, Nt.Wd, ws), b, plain(nr, fs, gs, m, f), e), (hit, pick(hit, {P.Stop{p, f, ws, s} == g : P.Stop}, F(b), G(b), z, next(b)))))

def d.named(+nr: Ck.Rule, +p: Nat, +x: Nt.Wd, +ws: Wds(), +s: Nt.State, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs), +g: P.Stop, -F: Nt.Ins -> Data, -G: Nt.Ins -> Data, h: Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, fs, g, F))>, next: @+b: Nt.Ins -> F(b) -> G(b)) ->
  Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, gs, g, G))>:
  (+f, (e, i)) = h
  (f, (e, enter(nr, p, f, ws, s, fs, gs, m, g, F, G, i, next)))

# LEMMA
def passes(+nr: Ck.Rule, n: Nat, c: Nt.Ins, +ls: Wds(), +s: Nt.State, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs), +g: P.Stop, h: Pc.Passes(nr, n, c, ls, s, fs, g)) -> Pc.Passes(nr, n, c, ls, s, gs, g):
  match n c h:
    case +n0 Nt.Ins.let{+e, +d} h:
      d.word(Ck.State.exp(nr, s, e, ls), w => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), w => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, gs, g), h, +w => h => passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, gs, m, g, h))
    case +n0 Nt.Ins.if{+o, +x, +y, +h1, +m1} h:
      d.if(Ck.State.test(nr, s, o, x, y, ls), u => Pc.Passes(nr, n0, h1, ls, s, fs, g), u => Pc.Passes(nr, n0, h1, ls, s, gs, g), u => Pc.Passes(nr, n0, m1, ls, s, fs, g), u => Pc.Passes(nr, n0, m1, ls, s, gs, g), h, h => passes(nr, n0, h1, ls, s, fs, gs, m, g, h), h => passes(nr, n0, m1, ls, s, fs, gs, m, g, h))
    case +n0 Nt.Ins.cell{+t, +es, +d} h:
      d.words(Ck.State.exps(nr, s, es, ls), ws => P.In.made(Ck.State.cell(nr, s, t, ws), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), ws => P.In.made(Ck.State.cell(nr, s, t, ws), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs, g)), h, +ws => h => d.made(Ck.State.cell(nr, s, t, ws), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs, g), h, +w => +s2 => h => passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m, g, h)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d} h:
      d.adr(Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => P.In.word(Ck.State.exp(nr, s, e, ls), w => P.In.state(Ck.State.store(nr, s, b, w), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g))), b => P.In.word(Ck.State.exp(nr, s, e, ls), w => P.In.state(Ck.State.store(nr, s, b, w), s2 => Pc.Passes(nr, n0, d, ls, s2, gs, g))), h, +b => h => d.word(Ck.State.exp(nr, s, e, ls), w => P.In.state(Ck.State.store(nr, s, b, w), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g)), w => P.In.state(Ck.State.store(nr, s, b, w), s2 => Pc.Passes(nr, n0, d, ls, s2, gs, g)), h, +w => h => d.state(Ck.State.store(nr, s, b, w), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g), s2 => Pc.Passes(nr, n0, d, ls, s2, gs, g), h, +s2 => h => passes(nr, n0, d, ls, s2, fs, gs, m, g, h))))
    case +n0 Nt.Ins.set{+i, +e, +d} h:
      d.word(Ck.State.exp(nr, s, e, ls), w => Pc.Passes(nr, n0, d, ls, Nt.State.set(s, i, w), fs, g), w => Pc.Passes(nr, n0, d, ls, Nt.State.set(s, i, w), gs, g), h, +w => h => passes(nr, n0, d, ls, Nt.State.set(s, i, w), fs, gs, m, g, h))
    case +n0 Nt.Ins.put{+a, +x, +e, +d} h:
      d.place(Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), q => P.In.byte(Ck.State.exp(nr, s, e, ls), b => P.In.state(Ck.State.put(nr, s, q, b), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g))), q => P.In.byte(Ck.State.exp(nr, s, e, ls), b => P.In.state(Ck.State.put(nr, s, q, b), s2 => Pc.Passes(nr, n0, d, ls, s2, gs, g))), h, +q => h => d.byte(Ck.State.exp(nr, s, e, ls), b => P.In.state(Ck.State.put(nr, s, q, b), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g)), b => P.In.state(Ck.State.put(nr, s, q, b), s2 => Pc.Passes(nr, n0, d, ls, s2, gs, g)), h, +b => h => d.state(Ck.State.put(nr, s, q, b), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g), s2 => Pc.Passes(nr, n0, d, ls, s2, gs, g), h, +s2 => h => passes(nr, n0, d, ls, s2, fs, gs, m, g, h))))
    case +n0 Nt.Ins.grow{+e, +d} h:
      d.num(Ck.State.exp(nr, s, e, ls), k => P.In.made(Nt.State.grow(s, k), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), k => P.In.made(Nt.State.grow(s, k), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs, g)), h, +k => h => d.made(Nt.State.grow(s, k), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs, g), h, +w => +s2 => h => passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m, g, h)))
    case +n0 Nt.Ins.flat_get{+e, +d} h:
      d.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), w => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, gs, g), h, +w => h => passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, gs, m, g, h))
    case +n0 Nt.Ins.flat_set{+a, +e, +d} h:
      d.word(Ck.State.exp(nr, s, e, ls), w => P.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g)), w => P.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Pc.Passes(nr, n0, d, ls, s2, gs, g)), h, +w => h => d.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g), s2 => Pc.Passes(nr, n0, d, ls, s2, gs, g), h, +s2 => h => passes(nr, n0, d, ls, s2, fs, gs, m, g, h)))
    case +n0 Nt.Ins.flat_grow{+e, +d} h:
      d.num(Ck.State.exp(nr, s, e, ls), k => P.In.made(Nt.State.flat.grow(s, k), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), k => P.In.made(Nt.State.flat.grow(s, k), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs, g)), h, +k => h => d.made(Nt.State.flat.grow(s, k), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, gs, g), h, +w => +s2 => h => passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m, g, h)))
    case 0n Nt.Ins.call{_, _, _} h:
      h
    case 1n+(+p) Nt.Ins.call{+f, +es, +d} h:
      d.words(Ck.State.exps(nr, s, es, ls), ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), ws => P.In.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, gs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, gs)), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs, g))), h, +ws => h => d.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), b => P.In.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), b => P.In.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, gs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, gs)), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs, g)), Mr.finds(fs, gs, m, Nt.Fn.rt{f}), h, +b => h => d.res(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, gs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, gs)), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs, g), call(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, gs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, gs), Mr.ins(p, b, ws, s, fs, gs, m), +ws2 => +s0 => ins(nr, p, b, ws2, s0, fs, gs, m)), h, +w => +s2 => h => passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m, g, h))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d} h:
      d.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Pc.Passes(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), w => Pc.Passes(nr, 0n, d, Nt.Wds.snoc(ls, w), s, gs, g), u => Empty, u => Empty, h, +w => h => passes(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, gs, m, g, h), h => h)
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d} h:
      d.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), w => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, gs, g), u => P.In.words(Ck.State.exps(nr, s, es, ls), ws => P.In.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), u => P.In.words(Ck.State.exps(nr, s, es, ls), ws => P.In.code(Nt.Fun.code(Ck.Plain.find(nr, gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Ck.Ins.run(nr, p, b, ws, s, gs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs, g)))), h, +w => h => passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, gs, m, g, h), h => d.words(Ck.State.exps(nr, s, es, ls), ws => P.In.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), ws => P.In.code(Nt.Fun.code(Ck.Plain.find(nr, gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Ck.Ins.run(nr, p, b, ws, s, gs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs, g))), h, +ws => h => d.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), Ck.Plain.find(nr, gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), b => P.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), b => P.In.need(Ck.Ins.run(nr, p, b, ws, s, gs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs, g)), plain(nr, fs, gs, m, Nt.Fn.rt{f}), h, +b => h => d.need(Ck.Ins.run(nr, p, b, ws, s, fs), Ck.Ins.run(nr, p, b, ws, s, gs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs, g), ins(nr, p, b, ws, s, fs, gs, m), h, +w => +s2 => h => passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m, g, h)))))
    case 0n Nt.Ins.jump{_, _} h:
      h
    case 1n+(+p) Nt.Ins.jump{+f, +es} h:
      d.words(Ck.State.exps(nr, s, es, ls), ws => Pc.Enter(nr, p, f, ws, s, fs, g, b => Pc.Passes(nr, p, b, ws, s, fs, g)), ws => Pc.Enter(nr, p, f, ws, s, gs, g, b => Pc.Passes(nr, p, b, ws, s, gs, g)), h, +ws => h => enter(nr, p, f, ws, s, fs, gs, m, g, b => Pc.Passes(nr, p, b, ws, s, fs, g), b => Pc.Passes(nr, p, b, ws, s, gs, g), h, +b => h => passes(nr, p, b, ws, s, fs, gs, m, g, h)))
    case 0n Nt.Ins.goto{_, _} h:
      h
    case 1n+(+p) Nt.Ins.goto{+i, +es} h:
      d.words(Ck.State.exps(nr, s, es, ls), ws => P.In.word(Ck.State.exp(nr, s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, fs, g, b => Pc.Passes(nr, p, b, ws, s, fs, g)))>), ws => P.In.word(Ck.State.exp(nr, s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, gs, g, b => Pc.Passes(nr, p, b, ws, s, gs, g)))>), h, +ws => h => d.word(Ck.State.exp(nr, s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, fs, g, b => Pc.Passes(nr, p, b, ws, s, fs, g)))>, x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, gs, g, b => Pc.Passes(nr, p, b, ws, s, gs, g)))>, h, +x => h => d.named(nr, p, x, ws, s, fs, gs, m, g, b => Pc.Passes(nr, p, b, ws, s, fs, g), b => Pc.Passes(nr, p, b, ws, s, gs, g), h, +b => h => passes(nr, p, b, ws, s, fs, gs, m, g, h))))
    case 0n Nt.Ins.ret{_} h:
      h
    case 0n Nt.Ins.trap{} h:
      h
    case 1n+_ Nt.Ins.ret{_} h:
      h
    case 1n+_ Nt.Ins.trap{} h:
      h

# What Ways.law asks
# ------------------

# LEMMA
def stop(+nr: Ck.Rule, +n: Nat, +c: Nt.Ins, +ls: Wds(), +s: Nt.State, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs), +g: P.Stop, h: Pc.Passes(nr, n, c, ls, s, fs, g)) -> Hc.Goes(nr, Hc.run(nr, n, c, ls, s, gs), gs, g):
  Hc.comes(nr, n, c, ls, s, gs, g, passes(nr, n, c, ls, s, fs, gs, m, g, h))

# LEMMA
def ends(+nr: Ck.Rule, +n: Nat, +c: Nt.Ins, +ls: Wds(), +s: Nt.State, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs), +r: Nt.Res, +w: {Wrong(r) == False{} : Bool}, h: {Ck.Ins.run(nr, n, c, ls, s, fs) == r : Nt.Res}) -> {Hc.Last(nr, Hc.run(nr, n, c, ls, s, gs), gs) == r : Nt.Res}:
  Equal.trans(Nt.Res, Hc.Last(nr, Hc.run(nr, n, c, ls, s, gs), gs), Ck.Ins.run(nr, n, c, ls, s, gs), r, Equal.sym(Nt.Res, Ck.Ins.run(nr, n, c, ls, s, gs), Hc.Last(nr, Hc.run(nr, n, c, ls, s, gs), gs), Hc.last(nr, n, c, ls, s, gs)),
    same(r, Ck.Ins.run(nr, n, c, ls, s, gs), Ck.Ins.run(nr, n, c, ls, s, fs), h, w, ins(nr, n, c, ls, s, fs, gs, m)))
