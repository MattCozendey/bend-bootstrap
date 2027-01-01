# passes.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Native/proofs/passes.bend as Me0
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/checked.bend as Ck

def Fn.run(+own9: Gv9.Low, +p: Nat, +f: Nt.Fn, +ws: Me0.Wds(), +s: Nt.State, +fs: Me0.Fs()) -> Nt.Res:
  Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), +c => Gv9.Go(own9, p, f, c, ws, s, fs))

# the same where no mark may be
def Fn.at(+own9: Gv9.Low, +p: Nat, f: Nt.Fn, +ws: Me0.Wds(), +s: Nt.State, +fs: Me0.Fs()) -> Nt.Res:
  Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, f), List.length(&2, Nt.Wd, ws)), c => Gv9.Ins.run(own9, p, c, ws, s, fs))

def Passes(+own9: Gv9.Low, n: Nat, c: Nt.Ins, +ls: Me0.Wds(), +s: Nt.State, +fs: Me0.Fs(), +g: Me0.Stop) -> Data:
  match n c:
    case +n0 Nt.Ins.let{e, d}:
      Me0.In.word(Gv9.State.exp(own9, s, e, ls), w => Passes(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs, g))
    case +n0 Nt.Ins.if{o, x, y, h, m}:
      Me0.In.if(Gv9.State.test(own9, s, o, x, y, ls), u => Passes(own9, n0, h, ls, s, fs, g), u => Passes(own9, n0, m, ls, s, fs, g))
    case +n0 Nt.Ins.cell{t, es, d}:
      Me0.In.words(Gv9.State.exps(own9, s, es, ls), ws => Me0.In.made(Gv9.State.cell(own9, s, t, ws), w => s2 => Passes(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)))
    case +n0 Nt.Ins.store{a, i, e, d}:
      Me0.In.adr(Nt.Wd.plus(Gv9.State.exp(own9, s, a, ls), i), b => Me0.In.word(Gv9.State.exp(own9, s, e, ls), w => Me0.In.state(Gv9.State.store(own9, s, b, w), s2 => Passes(own9, n0, d, ls, s2, fs, g))))
    case +n0 Nt.Ins.set{i, e, d}:
      Me0.In.word(Gv9.State.exp(own9, s, e, ls), w => Passes(own9, n0, d, ls, Nt.State.set(s, i, w), fs, g))
    case +n0 Nt.Ins.put{a, x, e, d}:
      Me0.In.place(Nt.Wd.place(Gv9.State.exp(own9, s, a, ls), Gv9.State.exp(own9, s, x, ls)), q => Me0.In.byte(Gv9.State.exp(own9, s, e, ls), b => Me0.In.state(Gv9.State.put(own9, s, q, b), s2 => Passes(own9, n0, d, ls, s2, fs, g))))
    case +n0 Nt.Ins.grow{e, d}:
      Me0.In.num(Gv9.State.exp(own9, s, e, ls), k => Me0.In.made(Nt.State.grow(s, k), w => s2 => Passes(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)))
    case +n0 Nt.Ins.flat_get{e, d}:
      Me0.In.word(Nt.Flat.get(Nt.State.flat(s), Gv9.State.exp(own9, s, e, ls)), w => Passes(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs, g))
    case +n0 Nt.Ins.flat_set{a, e, d}:
      Me0.In.word(Gv9.State.exp(own9, s, e, ls), w => Me0.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, s, a, ls), w), s), s2 => Passes(own9, n0, d, ls, s2, fs, g)))
    case +n0 Nt.Ins.flat_grow{e, d}:
      Me0.In.num(Gv9.State.exp(own9, s, e, ls), k => Me0.In.made(Nt.State.flat.grow(s, k), w => s2 => Passes(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)))
    case 0n Nt.Ins.call{_, _, _}:
      Empty
    case 1n+(+p) Nt.Ins.call{+f, es, +d}:
      Me0.In.words(Gv9.State.exps(own9, s, es, ls), +ws => Me0.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Me0.In.then(Gv9.Go(own9, p, Nt.Fn.rt{f}, b, ws, s, fs), w => s2 => Passes(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))))
    case 0n Nt.Ins.fix{o, x, y, a, _, _, d}:
      Me0.In.fix(Gv9.State.test(own9, s, o, x, y, ls), Gv9.State.exp(own9, s, a, ls), w => Passes(own9, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty)
    case 1n+(+p) Nt.Ins.fix{o, x, y, a, f, es, +d}:
      Me0.In.fix(Gv9.State.test(own9, s, o, x, y, ls), Gv9.State.exp(own9, s, a, ls), w => Passes(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), u =>
        Me0.In.words(Gv9.State.exps(own9, s, es, ls), +ws => Me0.In.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Me0.In.need(Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => Passes(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))))
    case 0n Nt.Ins.jump{_, _}:
      Empty
    case 1n+(+p) Nt.Ins.jump{+f, es}:
      Me0.In.words(Gv9.State.exps(own9, s, es, ls), +ws => Me0.Enter(p, f, ws, s, fs, g, b => Passes(own9, p, b, ws, s, fs, g)))
    case 0n Nt.Ins.goto{_, _}:
      Empty
    case 1n+(+p) Nt.Ins.goto{i, es}:
      Me0.In.words(Gv9.State.exps(own9, s, es, ls), +ws => Me0.In.word(Gv9.State.exp(own9, s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => Me0.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Me0.Enter(p, f, ws, s, fs, g, b => Passes(own9, p, b, ws, s, fs, g)))>))
    case _ Nt.Ins.ret{_}:
      Empty
    case _ Nt.Ins.trap{}:
      Empty
