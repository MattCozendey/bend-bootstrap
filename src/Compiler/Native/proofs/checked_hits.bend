# A run that passes a function, and its first jump
# ================================================
#
# LEMMA hits: the other way of passes of ./checked_leg.bend: the first jump of a run that passes g is to g or to a function that passes g. LEMMA hops: as leg of ./checked_same.bend, for a hop of ./hop.bend.
# Made from ./checked_lives.bend and ./checked_same.bend

import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt
import ./passes.bend as Own
import ./checked.bend as Ck
import ./checked_passes.bend as Pc
import ./checked_same.bend as Cs
import ./checked_leg.bend as Clg
import ./checked_hop.bend as Hc
import ./leg.bend as Lg
import ./leg.bend as Leg
import ./hop.bend as Ho

def in.need(+r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Data, -P: Nt.Res -> Data, h: Own.In.need(r, g), next: @+w: Nt.Wd -> @+s: Nt.State -> g(w)(s) -> P(f(w)(s))) -> P(Lg.need(r, f)):
  (+w, (+s, (a, (b, i)))) = h
  %Equal.sym(Nt.Res, r, Nt.Res.ret{w, s}, a) : P(Lg.need(_, f))
  %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.none{}, w, w), Some{False{}}, b) : P(Lg.need.if(_, w, s, f))
  next(w)(s)(i)

def hits(+nr: Ck.Rule, n: Nat, c: Nt.Ins, +ls: Own.Wds(), +s: Nt.State, +fs: Own.Fs(), +g: Own.Stop, h: Pc.Passes(nr, n, c, ls, s, fs, g)) -> Clg.Hits(nr, Cs.Run(nr, n, c, ls, s, fs), fs, g):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      Own.in.word(Ck.State.exp(nr, s, e, ls), w => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), r => Clg.Hits(nr, r, fs, g), h, +w => k => hits(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g, k))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      Own.in.if(Ck.State.test(nr, s, o, x, y, ls), u => Cs.Run(nr, n0, a, ls, s, fs), u => Cs.Run(nr, n0, b, ls, s, fs), u => Pc.Passes(nr, n0, a, ls, s, fs, g), u => Pc.Passes(nr, n0, b, ls, s, fs, g), r => Clg.Hits(nr, r, fs, g), h, k => hits(nr, n0, a, ls, s, fs, g, k), k => hits(nr, n0, b, ls, s, fs, g, k))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      Own.in.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Own.In.made(Ck.State.cell(nr, s, t, ws), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Clg.Hits(nr, r, fs, g), h, +ws => k =>
        Own.in.made(Ck.State.cell(nr, s, t, ws), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Clg.Hits(nr, r, fs, g), k, +w => +s2 => l => hits(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      Own.in.adr(Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Cs.Run(nr, n0, d, ls, s2, fs))), b => Own.In.word(Ck.State.exp(nr, s, e, ls), w => Own.In.state(Ck.State.store(nr, s, b, w), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g))), r => Clg.Hits(nr, r, fs, g), h, +b => k =>
        Own.in.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Cs.Run(nr, n0, d, ls, s2, fs)), w => Own.In.state(Ck.State.store(nr, s, b, w), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g)), r => Clg.Hits(nr, r, fs, g), k, +w => l =>
          Own.in.state(Ck.State.store(nr, s, b, w), s2 => Cs.Run(nr, n0, d, ls, s2, fs), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g), r => Clg.Hits(nr, r, fs, g), l, +s2 => m => hits(nr, n0, d, ls, s2, fs, g, m))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      Own.in.word(Ck.State.exp(nr, s, e, ls), w => Cs.Run(nr, n0, d, ls, Nt.State.set(s, i, w), fs), w => Pc.Passes(nr, n0, d, ls, Nt.State.set(s, i, w), fs, g), r => Clg.Hits(nr, r, fs, g), h, +w => k => hits(nr, n0, d, ls, Nt.State.set(s, i, w), fs, g, k))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      Own.in.place(Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), q => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Cs.Run(nr, n0, d, ls, s2, fs))), q => Own.In.byte(Ck.State.exp(nr, s, e, ls), b => Own.In.state(Ck.State.put(nr, s, q, b), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g))), r => Clg.Hits(nr, r, fs, g), h, +q => k =>
        Own.in.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Cs.Run(nr, n0, d, ls, s2, fs)), b => Own.In.state(Ck.State.put(nr, s, q, b), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g)), r => Clg.Hits(nr, r, fs, g), k, +b => l =>
          Own.in.state(Ck.State.put(nr, s, q, b), s2 => Cs.Run(nr, n0, d, ls, s2, fs), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g), r => Clg.Hits(nr, r, fs, g), l, +s2 => m => hits(nr, n0, d, ls, s2, fs, g, m))))
    case +n0 Nt.Ins.grow{+e, +d}:
      Own.in.num(Ck.State.exp(nr, s, e, ls), k0 => Nt.Res.made(Nt.State.grow(s, k0), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k0 => Own.In.made(Nt.State.grow(s, k0), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Clg.Hits(nr, r, fs, g), h, +k0 => k =>
        Own.in.made(Nt.State.grow(s, k0), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Clg.Hits(nr, r, fs, g), k, +w => +s2 => l => hits(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      Own.in.num(Ck.State.exp(nr, s, e, ls), k0 => Nt.Res.made(Nt.State.flat.grow(s, k0), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k0 => Own.In.made(Nt.State.flat.grow(s, k0), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Clg.Hits(nr, r, fs, g), h, +k0 => k =>
        Own.in.made(Nt.State.flat.grow(s, k0), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Clg.Hits(nr, r, fs, g), k, +w => +s2 => l => hits(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      Own.in.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), r => Clg.Hits(nr, r, fs, g), h, +w => k => hits(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g, k))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      Own.in.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Cs.Run(nr, n0, d, ls, s2, fs)), w => Own.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g)), r => Clg.Hits(nr, r, fs, g), h, +w => k =>
        Own.in.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Cs.Run(nr, n0, d, ls, s2, fs), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g), r => Clg.Hits(nr, r, fs, g), k, +s2 => l => hits(nr, n0, d, ls, s2, fs, g, l)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      Empty.absurd(Clg.Hits(nr, Cs.Run(nr, 0n, Nt.Ins.call{f, es, d}, ls, s, fs), fs, g), h)
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      Own.in.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Own.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Own.In.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), r => Clg.Hits(nr, r, fs, g), h, +ws => k =>
        Own.in.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => Own.In.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Clg.Hits(nr, r, fs, g), k, +b => l =>
          Own.in.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Clg.Hits(nr, r, fs, g), l, +w => +s2 => m => hits(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, m))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      Own.in.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Cs.Run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, w => Pc.Passes(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty, r => Clg.Hits(nr, r, fs, g), h, +w => k => hits(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k => Empty.absurd(Empty, k))
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      Own.in.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs),
        u => Nt.Res.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Lg.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g),
        u => Own.In.words(Ck.State.exps(nr, s, es, ls), +ws => Own.In.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Own.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), r => Clg.Hits(nr, r, fs, g), h, +w => k => hits(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k0 =>
        Own.in.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Lg.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Own.In.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Own.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), r => Clg.Hits(nr, r, fs, g), k0, +ws => k =>
          Own.in.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Lg.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Own.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Clg.Hits(nr, r, fs, g), k, +b => l =>
            in.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Clg.Hits(nr, r, fs, g), l, +w => +s2 => m => hits(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, m)))))
    case 0n Nt.Ins.jump{+f, +es}:
      Empty.absurd(Clg.Hits(nr, Cs.Run(nr, 0n, Nt.Ins.jump{f, es}, ls, s, fs), fs, g), h)
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      Own.in.words(Ck.State.exps(nr, s, es, ls), +ws => Lg.jump(p, f, ws, s), +ws => Pc.Enter(nr, p, f, ws, s, fs, g, b => Pc.Passes(nr, p, b, ws, s, fs, g)), r => Clg.Hits(nr, r, fs, g), h, +ws => h9 => h9)
    case 0n Nt.Ins.goto{+i, +es}:
      Empty.absurd(Clg.Hits(nr, Cs.Run(nr, 0n, Nt.Ins.goto{i, es}, ls, s, fs), fs, g), h)
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      Own.in.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.word(Ck.State.exp(nr, s, i, ls), x => Lg.goto(p, x, ws, s)), +ws => Own.In.word(Ck.State.exp(nr, s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => Own.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, fs, g, b => Pc.Passes(nr, p, b, ws, s, fs, g)))>), r => Clg.Hits(nr, r, fs, g), h, +ws => k =>
        Own.in.word(Ck.State.exp(nr, s, i, ls), x => Lg.goto(p, x, ws, s), x => Sigma<&2, &2, Nt.Fn, f => Own.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, fs, g, b => Pc.Passes(nr, p, b, ws, s, fs, g)))>, r => Clg.Hits(nr, r, fs, g), k, +x => h9 => h9))
    case 0n Nt.Ins.ret{+e}:
      Empty.absurd(Clg.Hits(nr, Cs.Run(nr, 0n, Nt.Ins.ret{e}, ls, s, fs), fs, g), h)
    case 1n+(+p) Nt.Ins.ret{+e}:
      Empty.absurd(Clg.Hits(nr, Cs.Run(nr, 1n+p, Nt.Ins.ret{e}, ls, s, fs), fs, g), h)
    case 0n Nt.Ins.trap{}:
      Empty.absurd(Clg.Hits(nr, Cs.Run(nr, 0n, Nt.Ins.trap{}, ls, s, fs), fs, g), h)
    case 1n+(+p) Nt.Ins.trap{}:
      Empty.absurd(Clg.Hits(nr, Cs.Run(nr, 1n+p, Nt.Ins.trap{}, ls, s, fs), fs, g), h)

def l.need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Cs.Sub(f(a, b), g(a, b))) -> Cs.Sub(Ho.need.if(b, w, s, f), Ho.need.if(b, w, s, g)):
  match b:
    case Some{True{}}:
      Inr{{==}}
    case Some{False{}}:
      k(w, s)
    case None{}:
      Inl{{==}}

def l.need.same(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Cs.Sub(f(a, b), g(a, b))) -> Cs.Sub(Ho.need(r, f), Ho.need(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      l.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, g, k)
    case Nt.Res.trap{}:
      Inr{{==}}
    case Nt.Res.wrong{}:
      Inr{{==}}
    case Nt.Res.more{}:
      Inr{{==}}

def l.need.bad(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, e: {Cs.Bad(r) == True{} : Bool}) -> {Cs.Bad(Ho.need(r, f)) == True{} : Bool}:
  match r:
    case Nt.Res.ret{+w, +s}:
      K.ff({Cs.Bad(Ho.need(Nt.Res.ret{w, s}, f)) == True{} : Bool}, e)
    case Nt.Res.trap{}:
      K.ff({Cs.Bad(Ho.need(Nt.Res.trap{}, f)) == True{} : Bool}, e)
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def l.need(+r: Nt.Res, -p: Nt.Res, h: Cs.Sub(r, p), -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+a: Nt.Wd -> @+b: Nt.State -> Cs.Sub(f(a, b), g(a, b))) -> Cs.Sub(Ho.need(r, f), Ho.need(p, g)):
  match h:
    case Inl{e}:
      Inl{l.need.bad(r, f, e)}
    case Inr{e}:
      %e : Cs.Sub(Ho.need(r, f), Ho.need(_, g))
      l.need.same(r, f, g, k)

def hops(+o: Ck.Rule, n: Nat, c: Nt.Ins, +ls: Ck.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Cs.Sub(Hc.run(o, n, c, ls, s, fs), Ho.run(n, c, ls, s, fs)):
  match n c:
    case 0n Nt.Ins.let{+e, +d}:
      Cs.r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(o, s, e, ls), w => Hc.run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Ho.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), +w => hops(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs))
    case 1n+(+p) Nt.Ins.let{+e, +d}:
      Cs.r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(o, s, e, ls), w => Hc.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), +w => hops(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs))
    case 0n Nt.Ins.if{+t, +x, +y, +h, +m}:
      Cs.r.if(Ck.State.test(o, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), Cs.s.test(o, s, t, x, y, ls), z => Hc.run(o, 0n, h, ls, s, fs), z => Hc.run(o, 0n, m, ls, s, fs), z => Ho.run(0n, h, ls, s, fs), z => Ho.run(0n, m, ls, s, fs), hops(o, 0n, h, ls, s, fs), hops(o, 0n, m, ls, s, fs))
    case 1n+(+p) Nt.Ins.if{+t, +x, +y, +h, +m}:
      Cs.r.if(Ck.State.test(o, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), Cs.s.test(o, s, t, x, y, ls), z => Hc.run(o, 1n+p, h, ls, s, fs), z => Hc.run(o, 1n+p, m, ls, s, fs), z => Ho.run(1n+p, h, ls, s, fs), z => Ho.run(1n+p, m, ls, s, fs), hops(o, 1n+p, h, ls, s, fs), hops(o, 1n+p, m, ls, s, fs))
    case 0n Nt.Ins.cell{+t, +es, +d}:
      Cs.r.words(Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls), Cs.s.exps(o, s, es, ls), ws => Nt.Res.made(Ck.State.cell(o, s, t, ws), w => u => Hc.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => u => Ho.run(0n, d, Nt.Wds.snoc(ls, w), u, fs)), +ws => Cs.r.made(Ck.State.cell(o, s, t, ws), Nt.State.cell(s, t, ws), Cs.s.cell(o, s, t, ws), w => u => Hc.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ho.run(0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => hops(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 1n+(+p) Nt.Ins.cell{+t, +es, +d}:
      Cs.r.words(Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls), Cs.s.exps(o, s, es, ls), ws => Nt.Res.made(Ck.State.cell(o, s, t, ws), w => u => Hc.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => u => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +ws => Cs.r.made(Ck.State.cell(o, s, t, ws), Nt.State.cell(s, t, ws), Cs.s.cell(o, s, t, ws), w => u => Hc.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => hops(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 0n Nt.Ins.store{+a, +i, +e, +d}:
      Cs.r.adr(Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i), Cs.s.adr(o, s, a, ls, i), b => Nt.Res.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Hc.run(o, 0n, d, ls, u, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), u => Ho.run(0n, d, ls, u, fs))), +b => Cs.r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Hc.run(o, 0n, d, ls, u, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), u => Ho.run(0n, d, ls, u, fs)), +w => Cs.r.state(Ck.State.store(o, s, b, w), Nt.State.store(s, b, w), Cs.s.store(o, s, b, w), u => Hc.run(o, 0n, d, ls, u, fs), u => Ho.run(0n, d, ls, u, fs), +u => hops(o, 0n, d, ls, u, fs))))
    case 1n+(+p) Nt.Ins.store{+a, +i, +e, +d}:
      Cs.r.adr(Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i), Cs.s.adr(o, s, a, ls, i), b => Nt.Res.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Hc.run(o, 1n+p, d, ls, u, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), u => Ho.run(1n+p, d, ls, u, fs))), +b => Cs.r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Hc.run(o, 1n+p, d, ls, u, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), u => Ho.run(1n+p, d, ls, u, fs)), +w => Cs.r.state(Ck.State.store(o, s, b, w), Nt.State.store(s, b, w), Cs.s.store(o, s, b, w), u => Hc.run(o, 1n+p, d, ls, u, fs), u => Ho.run(1n+p, d, ls, u, fs), +u => hops(o, 1n+p, d, ls, u, fs))))
    case 0n Nt.Ins.set{+i, +e, +d}:
      Cs.r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(o, s, e, ls), w => Hc.run(o, 0n, d, ls, Nt.State.set(s, i, w), fs), w => Ho.run(0n, d, ls, Nt.State.set(s, i, w), fs), +w => hops(o, 0n, d, ls, Nt.State.set(s, i, w), fs))
    case 1n+(+p) Nt.Ins.set{+i, +e, +d}:
      Cs.r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(o, s, e, ls), w => Hc.run(o, 1n+p, d, ls, Nt.State.set(s, i, w), fs), w => Ho.run(1n+p, d, ls, Nt.State.set(s, i, w), fs), +w => hops(o, 1n+p, d, ls, Nt.State.set(s, i, w), fs))
    case 0n Nt.Ins.put{+a, +x, +e, +d}:
      Cs.r.place(Nt.Wd.place(Ck.State.exp(o, s, a, ls), Ck.State.exp(o, s, x, ls)), Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), Cs.place.un(Ck.State.exp(o, s, a, ls), Nt.State.exp(s, a, ls), Ck.State.exp(o, s, x, ls), Nt.State.exp(s, x, ls), Cs.s.exp(o, s, a, ls), Cs.s.exp(o, s, x, ls)), p9 => Nt.Res.byte(Ck.State.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Hc.run(o, 0n, d, ls, u, fs))), p9 => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, p9, b), u => Ho.run(0n, d, ls, u, fs))), +p9 => Cs.r.byte(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Hc.run(o, 0n, d, ls, u, fs)), b => Nt.Res.state(Nt.State.put(s, p9, b), u => Ho.run(0n, d, ls, u, fs)), +b => Cs.r.state(Ck.State.put(o, s, p9, b), Nt.State.put(s, p9, b), Cs.s.put(o, s, p9, b), u => Hc.run(o, 0n, d, ls, u, fs), u => Ho.run(0n, d, ls, u, fs), +u => hops(o, 0n, d, ls, u, fs))))
    case 1n+(+p) Nt.Ins.put{+a, +x, +e, +d}:
      Cs.r.place(Nt.Wd.place(Ck.State.exp(o, s, a, ls), Ck.State.exp(o, s, x, ls)), Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), Cs.place.un(Ck.State.exp(o, s, a, ls), Nt.State.exp(s, a, ls), Ck.State.exp(o, s, x, ls), Nt.State.exp(s, x, ls), Cs.s.exp(o, s, a, ls), Cs.s.exp(o, s, x, ls)), p9 => Nt.Res.byte(Ck.State.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Hc.run(o, 1n+p, d, ls, u, fs))), p9 => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, p9, b), u => Ho.run(1n+p, d, ls, u, fs))), +p9 => Cs.r.byte(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Hc.run(o, 1n+p, d, ls, u, fs)), b => Nt.Res.state(Nt.State.put(s, p9, b), u => Ho.run(1n+p, d, ls, u, fs)), +b => Cs.r.state(Ck.State.put(o, s, p9, b), Nt.State.put(s, p9, b), Cs.s.put(o, s, p9, b), u => Hc.run(o, 1n+p, d, ls, u, fs), u => Ho.run(1n+p, d, ls, u, fs), +u => hops(o, 1n+p, d, ls, u, fs))))
    case 0n Nt.Ins.grow{+e, +d}:
      Cs.r.num(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(o, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Hc.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ho.run(0n, d, Nt.Wds.snoc(ls, w), u, fs)), +k => Cs.r.made(Nt.State.grow(s, k), Nt.State.grow(s, k), Inr{{==}}, w => u => Hc.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ho.run(0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => hops(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 1n+(+p) Nt.Ins.grow{+e, +d}:
      Cs.r.num(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(o, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Hc.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +k => Cs.r.made(Nt.State.grow(s, k), Nt.State.grow(s, k), Inr{{==}}, w => u => Hc.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => hops(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 0n Nt.Ins.flat_grow{+e, +d}:
      Cs.r.num(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(o, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Hc.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ho.run(0n, d, Nt.Wds.snoc(ls, w), u, fs)), +k => Cs.r.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), Inr{{==}}, w => u => Hc.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ho.run(0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => hops(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 1n+(+p) Nt.Ins.flat_grow{+e, +d}:
      Cs.r.num(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(o, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Hc.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +k => Cs.r.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), Inr{{==}}, w => u => Hc.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => hops(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))
    case 0n Nt.Ins.flat_get{+e, +d}:
      Cs.r.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), Cs.s.flat(o, s, e, ls), w => Hc.run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Ho.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), +w => hops(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs))
    case 1n+(+p) Nt.Ins.flat_get{+e, +d}:
      Cs.r.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), Cs.s.flat(o, s, e, ls), w => Hc.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), +w => hops(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs))
    case 0n Nt.Ins.flat_set{+a, +e, +d}:
      Cs.r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(o, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), u => Hc.run(o, 0n, d, ls, u, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), u => Ho.run(0n, d, ls, u, fs)), +w => Cs.r.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), Cs.s.set(o, s, a, ls, w), u => Hc.run(o, 0n, d, ls, u, fs), u => Ho.run(0n, d, ls, u, fs), +u => hops(o, 0n, d, ls, u, fs)))
    case 1n+(+p) Nt.Ins.flat_set{+a, +e, +d}:
      Cs.r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(o, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), u => Hc.run(o, 1n+p, d, ls, u, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), u => Ho.run(1n+p, d, ls, u, fs)), +w => Cs.r.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), Cs.s.set(o, s, a, ls, w), u => Hc.run(o, 1n+p, d, ls, u, fs), u => Ho.run(1n+p, d, ls, u, fs), +u => hops(o, 1n+p, d, ls, u, fs)))
    case 0n Nt.Ins.call{_, _, _}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      Cs.r.words(Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls), Cs.s.exps(o, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => u => Hc.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => u => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), +ws => Cs.r.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Inr{{==}}, b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => u => Hc.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => u => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +b => Cs.r.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), Nt.Ins.run(p, b, ws, s, fs), Cs.call(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs), Cs.ins(o, p, b, ws, s, fs)), w => u => Hc.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => hops(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))))
    case 0n Nt.Ins.fix{+t, +x, +y, +a, _, _, +d}:
      Cs.r.fix(Ck.State.test(o, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), Cs.s.test(o, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), Nt.State.exp(s, a, ls), Cs.s.exp(o, s, a, ls), w => Hc.run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{}, w => Ho.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{}, +w => hops(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), Inr{{==}})
    case 1n+(+p) Nt.Ins.fix{+t, +x, +y, +a, +f, +es, +d}:
      Cs.r.fix(Ck.State.test(o, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), Cs.s.test(o, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), Nt.State.exp(s, a, ls), Cs.s.exp(o, s, a, ls), w => Hc.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(o, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Hc.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))), w => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Nt.Ins.run(p, b, ws, s, fs), w => u => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))), +w => hops(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), Cs.r.words(Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls), Cs.s.exps(o, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Hc.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Nt.Ins.run(p, b, ws, s, fs), w => u => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), +ws => Cs.r.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Cs.s.code(o, fs, Nt.Fn.rt{f}, List.length(&2, Nt.Wd, ws)), b => Ho.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Hc.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), b => Ho.need(Nt.Ins.run(p, b, ws, s, fs), w => u => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +b => l.need(Ck.Ins.run(o, p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, fs), Cs.ins(o, p, b, ws, s, fs), w => u => Hc.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => hops(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))))
    case 0n Nt.Ins.jump{_, _}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      Cs.r.words(Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls), Cs.s.exps(o, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Ho.tail(p, f, ws, s)), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Ho.tail(p, f, ws, s)), +ws => Inr{{==}})
    case 0n Nt.Ins.goto{_, _}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      Cs.r.words(Ck.State.exps(o, s, es, ls), Nt.State.exps(s, es, ls), Cs.s.exps(o, s, es, ls), +ws => Nt.Res.word(Ck.State.exp(o, s, i, ls), +x => Nt.Res.goto(Ck.Plain.named(o, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s))), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), +x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s))), +ws => Cs.r.word(Ck.State.exp(o, s, i, ls), Nt.State.exp(s, i, ls), Cs.s.exp(o, s, i, ls), +x => Nt.Res.goto(Ck.Plain.named(o, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s)), +x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s)), +x =>
        Cs.r.goto.at(Ck.Plain.named(o, fs, Nt.Wd.fn(x)), Nt.Fun.named(fs, Nt.Wd.fn(x)), Cs.s.named(o, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s), _ => Inr{{==}})))
    case 0n Nt.Ins.ret{+e}:
      Cs.r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(o, s, e, ls), w => Ho.done(w, s), w => Ho.done(w, s), +w => Inr{{==}})
    case 1n+(+p) Nt.Ins.ret{+e}:
      Cs.r.word(Ck.State.exp(o, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(o, s, e, ls), w => Ho.done(w, s), w => Ho.done(w, s), +w => Inr{{==}})
    case 0n Nt.Ins.trap{}:
      Inr{{==}}
    case 1n+(+p) Nt.Ins.trap{}:
      Inr{{==}}
