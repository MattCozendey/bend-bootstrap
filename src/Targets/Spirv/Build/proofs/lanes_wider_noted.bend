# The noted run in a program with more functions
# ==============================================
#
# As ./lanes_wider_runs.bend, for the run that notes its frames (../../../../Compiler/Native/proofs/logged.bend). LEMMA noted. FACT helpers: the functions that it leaves out make no frame in the linked program. Generated from ./lanes_wider_runs.bend and ./lane_quiets.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Compiler/Native/proofs/logged.bend as Lg
import ../../../../Compiler/Native/proofs/passes.bend as P
import ./lane_ruled.bend as Ru
import ./alone_more.bend as Mr
import ./alone_wider.bend as Aw

def Wds() -> Data:
  List<&2, Nt.Wd>

def note.eq(+a: Nt.Res, +b: Nt.Res, -f: Nt.Res -> Nt.Res, h: Mr.Rel(a, b), no: @-y: Nt.Res -> Mr.Rel(f(Nt.Res.wrong{}), f(y)), yes: @x: Nt.Res -> Mr.Rel(f(x), f(x))) -> Mr.Rel(f(a), f(b)):
  Mr.both(a, b, h, x => y => Mr.Rel(f(x), f(y)), no, yes)

def self(r: Nt.Res) -> Mr.Rel(r, r):
  match r:
    case Nt.Res.ret{+w, +s}:
      {==}
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      {==}

def log(t: Nt.Cell, +w: Nt.Wd, +a: Nt.Res, +b: Nt.Res, h: Mr.Rel(a, b)) -> Mr.Rel(Lg.Log(t, w, a), Lg.Log(t, w, b)):
  match t:
    case Nt.Cell.frame{}:
      note.eq(a, b, x => Lg.Note(x, Ck.Adr(w, 0n)), h, _ => Unit{}, x => self(Lg.Note(x, Ck.Adr(w, 0n))))
    case Nt.Cell.ctor{_, _}:
      h
    case Nt.Cell.pair{_}:
      h
    case Nt.Cell.con{}:
      h
    case Nt.Cell.fun{}:
      h
    case Nt.Cell.exp{}:
      h

def guard(q: Bool, +a: Nt.Res, +b: Nt.Res, h: Mr.Rel(a, b)) -> Mr.Rel(Bool.pick(Nt.Res, q, a, Lg.Mark(a)), Bool.pick(Nt.Res, q, b, Lg.Mark(b))):
  match q:
    case True{}:
      h
    case False{}:
      note.eq(a, b, x => Lg.Mark(x), h, _ => Unit{}, x => self(Lg.Mark(x)))

def need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: @+x: Nt.Wd -> @+s: Nt.State -> Mr.Rel(f(x)(s), g(x)(s))) -> Mr.Rel(Leg.need.if(b, w, s, f), Leg.need.if(b, w, s, g)):
  match b:
    case Some{True{}}:
      {==}
    case Some{False{}}:
      h(w)(s)
    case None{}:
      Unit{}

def need.same(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: @+x: Nt.Wd -> @+s: Nt.State -> Mr.Rel(f(x)(s), g(x)(s))) -> Mr.Rel(Leg.need(r, f), Leg.need(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, g, h)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      {==}

def need(+r: Nt.Res, +q: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, a: Mr.Rel(r, q), h: @+x: Nt.Wd -> @+s: Nt.State -> Mr.Rel(f(x)(s), g(x)(s))) -> Mr.Rel(Leg.need(r, f), Leg.need(q, g)):
  Mr.both(r, q, a, x => y => Mr.Rel(Leg.need(x, f), Leg.need(y, g)), _ => Unit{}, x => need.same(x, f, g, h))
# The run
# -------

# LEMMA
def noted(n: Nat, c: Nt.Ins, +ls: Wds(), +s: Nt.State, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs)) -> Mr.Rel(Lg.run(n, c, ls, s, fs), Lg.run(n, c, ls, s, gs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      Mr.word(Nt.State.exp(s, e, ls), w => Lg.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Lg.run(n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => noted(n0, d, Nt.Wds.snoc(ls, w), s, fs, gs, m))
    case +n0 Nt.Ins.if{+o, +x, +y, +h1, +m1}:
      Mr.test(Nt.State.test(s, o, x, y, ls), u => Lg.run(n0, h1, ls, s, fs), u => Lg.run(n0, h1, ls, s, gs), u => Lg.run(n0, m1, ls, s, fs), u => Lg.run(n0, m1, ls, s, gs), noted(n0, h1, ls, s, fs, gs, m), noted(n0, m1, ls, s, fs, gs, m))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      Mr.words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), +w => s2 => Lg.Log(t, w, Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs))), ws => Nt.Res.made(Nt.State.cell(s, t, ws), +w => s2 => Lg.Log(t, w, Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs))), +ws => Mr.made(Nt.State.cell(s, t, ws), +w => s2 => Lg.Log(t, w, Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +w => s2 => Lg.Log(t, w, Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +w => +s2 => log(t, w, Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs), noted(n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m))))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      Mr.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Lg.run(n0, d, ls, s2, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Lg.run(n0, d, ls, s2, gs))), +b => Mr.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Lg.run(n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Lg.run(n0, d, ls, s2, gs)), +w => Mr.state(Nt.State.store(s, b, w), s2 => Lg.run(n0, d, ls, s2, fs), s2 => Lg.run(n0, d, ls, s2, gs), +s2 => noted(n0, d, ls, s2, fs, gs, m))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      Mr.word(Nt.State.exp(s, e, ls), w => Lg.run(n0, d, ls, Nt.State.set(s, i, w), fs), w => Lg.run(n0, d, ls, Nt.State.set(s, i, w), gs), +w => noted(n0, d, ls, Nt.State.set(s, i, w), fs, gs, m))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      Mr.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Lg.run(n0, d, ls, s2, fs))), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Lg.run(n0, d, ls, s2, gs))), +q => Mr.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Lg.run(n0, d, ls, s2, fs)), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Lg.run(n0, d, ls, s2, gs)), +b => Mr.state(Nt.State.put(s, q, b), s2 => Lg.run(n0, d, ls, s2, fs), s2 => Lg.run(n0, d, ls, s2, gs), +s2 => noted(n0, d, ls, s2, fs, gs, m))))
    case +n0 Nt.Ins.grow{+e, +d}:
      Mr.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +k => Mr.made(Nt.State.grow(s, k), w => s2 => Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => noted(n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      Mr.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Lg.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Lg.run(n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => noted(n0, d, Nt.Wds.snoc(ls, w), s, fs, gs, m))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      Mr.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Lg.run(n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Lg.run(n0, d, ls, s2, gs)), +w => Mr.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Lg.run(n0, d, ls, s2, fs), s2 => Lg.run(n0, d, ls, s2, gs), +s2 => noted(n0, d, ls, s2, fs, gs, m)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      Mr.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +k => Mr.made(Nt.State.flat.grow(s, k), w => s2 => Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => noted(n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))
    case 0n Nt.Ins.call{_, _, _}:
      {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      guard(Ck.Among(Lg.Helpers(), f), Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, gs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)))), Mr.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, gs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs))), +ws => Mr.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, gs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)), Mr.finds(fs, gs, m, Nt.Fn.rt{f}), +b => Mr.then(Nt.Ins.run(p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, gs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs), Mr.ins(p, b, ws, s, fs, gs, m), +w => +s2 => noted(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d}:
      Mr.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Lg.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Lg.run(0n, d, Nt.Wds.snoc(ls, w), s, gs), u => Nt.Res.more{}, u => Nt.Res.more{}, +w => noted(0n, d, Nt.Wds.snoc(ls, w), s, fs, gs, m), {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      Mr.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s, gs), u => Lg.Guard(f, Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))), u => Lg.Guard(f, Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, gs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs))))), +w => noted(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, gs, m), guard(Ck.Among(Lg.Helpers(), f), Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, gs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)))), Mr.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, gs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs))), +ws => Mr.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Leg.need(Nt.Ins.run(p, b, ws, s, gs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)), Mr.finds(fs, gs, m, Nt.Fn.rt{f}), +b => need(Nt.Ins.run(p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, gs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs), Mr.ins(p, b, ws, s, fs, gs, m), +w => +s2 => noted(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m))))))
    case 0n Nt.Ins.jump{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      Mr.words(Nt.State.exps(s, es, ls), ws => Leg.jump(p, f, ws, s), ws => Leg.jump(p, f, ws, s), +ws => {==})
    case 0n Nt.Ins.goto{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      Mr.words(Nt.State.exps(s, es, ls), ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Leg.goto(p, x, ws, s)), ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Leg.goto(p, x, ws, s)), +ws => Mr.word(Nt.State.exp(s, i, ls), x => Leg.goto(p, x, ws, s), x => Leg.goto(p, x, ws, s), +x => {==}))
    case 0n Nt.Ins.ret{+e}:
      Mr.word(Nt.State.exp(s, e, ls), w => Leg.done(w, s), w => Leg.done(w, s), +w => {==})
    case 0n Nt.Ins.trap{}:
      {==}
    case 1n+_ Nt.Ins.ret{+e}:
      Mr.word(Nt.State.exp(s, e, ls), w => Leg.done(w, s), w => Leg.done(w, s), +w => {==})
    case 1n+_ Nt.Ins.trap{}:
      {==}

# The functions that the run leaves out
# -------------------------------------

def helpers.u19(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{19n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u1(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{1n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u2(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{2n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u3(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{3n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u18(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{18n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u20(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{20n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u40(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{40n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u41(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{41n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u69(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{69n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u70(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{70n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u71(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{71n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u72(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{72n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u73(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{73n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u74(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{74n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u75(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{75n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u76(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{76n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u77(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{77n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u78(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{78n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u79(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{79n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u80(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{80n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u81(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{81n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u82(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{82n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u83(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{83n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u84(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{84n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u85(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{85n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u86(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{86n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u87(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{87n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u88(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{88n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u89(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{89n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u90(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{90n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u91(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{91n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u96(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{96n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u99(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{99n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u100(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{100n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u102(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{102n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u104(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{104n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u105(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{105n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u106(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{106n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u107(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{107n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u108(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{108n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u109(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{109n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u110(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Aw.All(y, st, ps), Nt.Fn.rt{110n}), Lg.Helpers()) == True{} : Bool}:
  {==}

# FACT
def helpers(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Ru.Stills(Lg.Helpers(), Aw.All(y, st, ps)):
  (helpers.u19(y, st, ps), (helpers.u1(y, st, ps), (helpers.u2(y, st, ps), (helpers.u3(y, st, ps), (helpers.u18(y, st, ps), (helpers.u20(y, st, ps), (helpers.u40(y, st, ps), (helpers.u41(y, st, ps), (helpers.u69(y, st, ps), (helpers.u70(y, st, ps), (helpers.u71(y, st, ps), (helpers.u72(y, st, ps), (helpers.u73(y, st, ps), (helpers.u74(y, st, ps), (helpers.u75(y, st, ps), (helpers.u76(y, st, ps), (helpers.u77(y, st, ps), (helpers.u78(y, st, ps), (helpers.u79(y, st, ps), (helpers.u80(y, st, ps), (helpers.u81(y, st, ps), (helpers.u82(y, st, ps), (helpers.u83(y, st, ps), (helpers.u84(y, st, ps), (helpers.u85(y, st, ps), (helpers.u86(y, st, ps), (helpers.u87(y, st, ps), (helpers.u88(y, st, ps), (helpers.u89(y, st, ps), (helpers.u90(y, st, ps), (helpers.u91(y, st, ps), (helpers.u96(y, st, ps), (helpers.u99(y, st, ps), (helpers.u100(y, st, ps), (helpers.u102(y, st, ps), (helpers.u104(y, st, ps), (helpers.u105(y, st, ps), (helpers.u106(y, st, ps), (helpers.u107(y, st, ps), (helpers.u108(y, st, ps), (helpers.u109(y, st, ps), (helpers.u110(y, st, ps), Unit{}))))))))))))))))))))))))))))))))))))))))))
