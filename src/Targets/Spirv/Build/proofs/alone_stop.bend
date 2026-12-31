# The function where a run stops has a code
# =========================================
#
# Passes of ../../../../Compiler/Native/proofs/passes.bend says that a run comes to a function with its words. FACT code: this function has a code for them, so a call by its word is a call by its name (FACT same).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss

def Has(g: P.Stop, +fs: P.Fs()) -> Data:
  match g:
    case P.Stop{_, f, +ws, _}:
      Sigma<&2, &2, Nt.Ins, b => {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>}>

def enter.if(b: Bool, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, +c: Nt.Ins, -T: Data, +e: {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>}, h: P.Pick(b, {P.Stop{p, f, ws, s} == g : P.Stop}, T), next: T -> Has(g, fs)) -> Has(g, fs):
  match b:
    case True{}:
      %h : Has(_, fs)
      (c, e)
    case False{}:
      next(h)

def enter(+p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, -T: Nt.Ins -> Data, h: P.Enter(p, f, ws, s, fs, g, T), next: @+c: Nt.Ins -> T(c) -> Has(g, fs)) -> Has(g, fs):
  (+c, (+e, (+b, i))) = h
  enter.if(b, p, f, ws, s, fs, g, c, T(c), e, i, next(c))

def named(+p: Nat, +x: Nt.Wd, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, -T: Nt.Ins -> Data, h: Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, T))>, next: @+c: Nt.Ins -> T(c) -> Has(g, fs)) -> Has(g, fs):
  (+f, (_, (+c, (+e, i)))) = h
  enter(p, f, ws, s, fs, g, T, (c, (e, i)), next)

# FACT
def code(n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: P.Passes(n, c, ls, s, fs, g)) -> Has(g, fs):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      P.in.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g), r => Has(g, fs), h, +w => k => code(n0, d, Nt.Wds.snoc(ls, w), s, fs, g, k))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      P.in.if(Nt.State.test(s, o, x, y, ls), u => Nt.Ins.run(n0, a, ls, s, fs), u => Nt.Ins.run(n0, b, ls, s, fs), u => P.Passes(n0, a, ls, s, fs, g), u => P.Passes(n0, b, ls, s, fs, g), r => Has(g, fs), h, k => code(n0, a, ls, s, fs, g, k), k => code(n0, b, ls, s, fs, g, k))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      P.in.words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => P.In.made(Nt.State.cell(s, t, ws), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Has(g, fs), h, +ws => k =>
        P.in.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Has(g, fs), k, +w => +s2 => l => code(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      P.in.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), b => P.In.word(Nt.State.exp(s, e, ls), w => P.In.state(Nt.State.store(s, b, w), s2 => P.Passes(n0, d, ls, s2, fs, g))), r => Has(g, fs), h, +b => k =>
        P.in.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), w => P.In.state(Nt.State.store(s, b, w), s2 => P.Passes(n0, d, ls, s2, fs, g)), r => Has(g, fs), k, +w => l =>
          P.in.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => P.Passes(n0, d, ls, s2, fs, g), r => Has(g, fs), l, +s2 => m => code(n0, d, ls, s2, fs, g, m))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      P.in.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, i, w), fs), w => P.Passes(n0, d, ls, Nt.State.set(s, i, w), fs, g), r => Has(g, fs), h, +w => k => code(n0, d, ls, Nt.State.set(s, i, w), fs, g, k))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      P.in.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), q => P.In.byte(Nt.State.exp(s, e, ls), b => P.In.state(Nt.State.put(s, q, b), s2 => P.Passes(n0, d, ls, s2, fs, g))), r => Has(g, fs), h, +q => k =>
        P.in.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), b => P.In.state(Nt.State.put(s, q, b), s2 => P.Passes(n0, d, ls, s2, fs, g)), r => Has(g, fs), k, +b => l =>
          P.in.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => P.Passes(n0, d, ls, s2, fs, g), r => Has(g, fs), l, +s2 => m => code(n0, d, ls, s2, fs, g, m))))
    case +n0 Nt.Ins.grow{+e, +d}:
      P.in.num(Nt.State.exp(s, e, ls), k0 => Nt.Res.made(Nt.State.grow(s, k0), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k0 => P.In.made(Nt.State.grow(s, k0), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Has(g, fs), h, +k0 => k =>
        P.in.made(Nt.State.grow(s, k0), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Has(g, fs), k, +w => +s2 => l => code(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      P.in.num(Nt.State.exp(s, e, ls), k0 => Nt.Res.made(Nt.State.flat.grow(s, k0), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k0 => P.In.made(Nt.State.flat.grow(s, k0), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Has(g, fs), h, +k0 => k =>
        P.in.made(Nt.State.flat.grow(s, k0), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Has(g, fs), k, +w => +s2 => l => code(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      P.in.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g), r => Has(g, fs), h, +w => k => code(n0, d, Nt.Wds.snoc(ls, w), s, fs, g, k))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      P.in.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), w => P.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => P.Passes(n0, d, ls, s2, fs, g)), r => Has(g, fs), h, +w => k =>
        P.in.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => P.Passes(n0, d, ls, s2, fs, g), r => Has(g, fs), k, +s2 => l => code(n0, d, ls, s2, fs, g, l)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      Empty.absurd(Has(g, fs), h)
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      P.in.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), r => Has(g, fs), h, +ws => k =>
        P.in.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => P.In.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Has(g, fs), k, +b => l =>
          P.in.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Has(g, fs), l, +w => +s2 => m => code(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, m))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      P.in.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, w => P.Passes(0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty, r => Has(g, fs), h, +w => k => code(0n, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k => Empty.absurd(Has(g, fs), k))
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      P.in.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs),
        u => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g),
        u => P.In.words(Nt.State.exps(s, es, ls), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), r => Has(g, fs), h, +w => k => code(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k0 =>
        P.in.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), r => Has(g, fs), k0, +ws => k =>
          P.in.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => P.In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Has(g, fs), k, +b => l =>
            P.in.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Has(g, fs), l, +w => +s2 => m => code(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, m)))))
    case 0n Nt.Ins.jump{+f, +es}:
      Empty.absurd(Has(g, fs), h)
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      P.in.words(Nt.State.exps(s, es, ls), +ws => P.Fn.run(p, f, ws, s, fs), +ws => P.Enter(p, f, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g)), r => Has(g, fs), h, +ws => k => enter(p, f, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g), k, +b => l => code(p, b, ws, s, fs, g, l)))
    case 0n Nt.Ins.goto{+i, +es}:
      Empty.absurd(Has(g, fs), h)
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      P.in.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs))), +ws => P.In.word(Nt.State.exp(s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g)))>), r => Has(g, fs), h, +ws => k =>
        P.in.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs)), x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g)))>, r => Has(g, fs), k, +x => l => named(p, x, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g), l, +b => m => code(p, b, ws, s, fs, g, m))))
    case 0n Nt.Ins.ret{+e}:
      Empty.absurd(Has(g, fs), h)
    case 1n+(+p) Nt.Ins.ret{+e}:
      Empty.absurd(Has(g, fs), h)
    case 0n Nt.Ins.trap{}:
      Empty.absurd(Has(g, fs), h)
    case 1n+(+p) Nt.Ins.trap{}:
      Empty.absurd(Has(g, fs), h)

# FACT
def same(o: Ss.Go, +n: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +b: Nt.Ins, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +has: {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>}) -> {Ss.Go.run(n, o, ws, s, fs) == P.Fn.run(n, f, ws, s, fs) : Nt.Res}:
  match o:
    case Ss.Go.jump{+f1}:
      %K.some.inj(Nt.Fn, f1, f, names) : {Ss.Go.run(n, Ss.Go.jump{f1}, ws, s, fs) == P.Fn.run(n, _, ws, s, fs) : Nt.Res}
      {==}
    case Ss.Go.goto{+w}:
      %Equal.sym(Maybe<&2, Nt.Fn>, Nt.Wd.fn(w), Some{f}, names) : {Nt.Res.goto(Nt.Fun.named(fs, _), List.length(&2, Nt.Wd, ws), c => Nt.Ins.run(n, c, ws, s, fs)) == P.Fn.run(n, f, ws, s, fs) : Nt.Res}
      P.goto(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws), c => Nt.Ins.run(n, c, ws, s, fs), b, has)
