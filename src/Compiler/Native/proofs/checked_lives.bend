import Base
import ../impl.bend as Nt
import ./passes.bend as Own
import ./checked.bend as Ck
import ./checked_passes.bend as Pc
import ./checked_same.bend as Cs
import ./leg.bend as Lg

# A run that passes a function keeps the rule up to its first jump
# ================================================================
#
# The same as FACT run of ./checked_passes.bend, for Run of ./checked_same.bend: it is not wrong and has steps enough. With leg of ./checked_same.bend it is then the run without the rule

def in.need(+r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Data, -P: Nt.Res -> Data, h: Own.In.need(r, g), next: @+w: Nt.Wd -> @+s: Nt.State -> g(w)(s) -> P(f(w)(s))) -> P(Lg.need(r, f)):
  (+w, (+s, (a, (b, i)))) = h
  %Equal.sym(Nt.Res, r, Nt.Res.ret{w, s}, a) : P(Lg.need(_, f))
  %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.none{}, w, w), Some{False{}}, b) : P(Lg.need.if(_, w, s, f))
  next(w)(s)(i)

def lives(+nr: Ck.Rule, n: Nat, c: Nt.Ins, +ls: Own.Wds(), +s: Nt.State, +fs: Own.Fs(), +g: Own.Stop, h: Pc.Passes(nr, n, c, ls, s, fs, g)) -> {Cs.Bad(Cs.Run(nr, n, c, ls, s, fs)) == False{} : Bool}:
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      Own.in.word(Ck.State.exp(nr, s, e, ls), w => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), r => {Cs.Bad(r) == False{} : Bool}, h, +w => k => lives(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g, k))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      Own.in.if(Ck.State.test(nr, s, o, x, y, ls), u => Cs.Run(nr, n0, a, ls, s, fs), u => Cs.Run(nr, n0, b, ls, s, fs), u => Pc.Passes(nr, n0, a, ls, s, fs, g), u => Pc.Passes(nr, n0, b, ls, s, fs, g), r => {Cs.Bad(r) == False{} : Bool}, h, k => lives(nr, n0, a, ls, s, fs, g, k), k => lives(nr, n0, b, ls, s, fs, g, k))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      Own.in.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Own.In.made(Ck.State.cell(nr, s, t, ws), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => {Cs.Bad(r) == False{} : Bool}, h, +ws => k =>
        Own.in.made(Ck.State.cell(nr, s, t, ws), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => {Cs.Bad(r) == False{} : Bool}, k, +w => +s2 => l => lives(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      Own.in.adr(Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Cs.Run(nr, n0, d, ls, s2, fs))), b => Own.In.word(Ck.State.exp(nr, s, e, ls), w => Own.In.state(Ck.State.store(nr, s, b, w), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g))), r => {Cs.Bad(r) == False{} : Bool}, h, +b => k =>
        Own.in.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Cs.Run(nr, n0, d, ls, s2, fs)), w => Own.In.state(Ck.State.store(nr, s, b, w), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g)), r => {Cs.Bad(r) == False{} : Bool}, k, +w => l =>
          Own.in.state(Ck.State.store(nr, s, b, w), s2 => Cs.Run(nr, n0, d, ls, s2, fs), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g), r => {Cs.Bad(r) == False{} : Bool}, l, +s2 => m => lives(nr, n0, d, ls, s2, fs, g, m))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      Own.in.word(Ck.State.exp(nr, s, e, ls), w => Cs.Run(nr, n0, d, ls, Nt.State.set(s, i, w), fs), w => Pc.Passes(nr, n0, d, ls, Nt.State.set(s, i, w), fs, g), r => {Cs.Bad(r) == False{} : Bool}, h, +w => k => lives(nr, n0, d, ls, Nt.State.set(s, i, w), fs, g, k))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      Own.in.place(Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), q => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Cs.Run(nr, n0, d, ls, s2, fs))), q => Own.In.byte(Ck.State.exp(nr, s, e, ls), b => Own.In.state(Ck.State.put(nr, s, q, b), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g))), r => {Cs.Bad(r) == False{} : Bool}, h, +q => k =>
        Own.in.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Cs.Run(nr, n0, d, ls, s2, fs)), b => Own.In.state(Ck.State.put(nr, s, q, b), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g)), r => {Cs.Bad(r) == False{} : Bool}, k, +b => l =>
          Own.in.state(Ck.State.put(nr, s, q, b), s2 => Cs.Run(nr, n0, d, ls, s2, fs), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g), r => {Cs.Bad(r) == False{} : Bool}, l, +s2 => m => lives(nr, n0, d, ls, s2, fs, g, m))))
    case +n0 Nt.Ins.grow{+e, +d}:
      Own.in.num(Ck.State.exp(nr, s, e, ls), k0 => Nt.Res.made(Nt.State.grow(s, k0), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k0 => Own.In.made(Nt.State.grow(s, k0), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => {Cs.Bad(r) == False{} : Bool}, h, +k0 => k =>
        Own.in.made(Nt.State.grow(s, k0), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => {Cs.Bad(r) == False{} : Bool}, k, +w => +s2 => l => lives(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      Own.in.num(Ck.State.exp(nr, s, e, ls), k0 => Nt.Res.made(Nt.State.flat.grow(s, k0), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k0 => Own.In.made(Nt.State.flat.grow(s, k0), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => {Cs.Bad(r) == False{} : Bool}, h, +k0 => k =>
        Own.in.made(Nt.State.flat.grow(s, k0), w => s2 => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => {Cs.Bad(r) == False{} : Bool}, k, +w => +s2 => l => lives(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      Own.in.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Cs.Run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), r => {Cs.Bad(r) == False{} : Bool}, h, +w => k => lives(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g, k))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      Own.in.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Cs.Run(nr, n0, d, ls, s2, fs)), w => Own.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g)), r => {Cs.Bad(r) == False{} : Bool}, h, +w => k =>
        Own.in.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Cs.Run(nr, n0, d, ls, s2, fs), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g), r => {Cs.Bad(r) == False{} : Bool}, k, +s2 => l => lives(nr, n0, d, ls, s2, fs, g, l)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      Empty.absurd({Cs.Bad(Cs.Run(nr, 0n, Nt.Ins.call{f, es, d}, ls, s, fs)) == False{} : Bool}, h)
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      Own.in.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Own.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Own.In.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), r => {Cs.Bad(r) == False{} : Bool}, h, +ws => k =>
        Own.in.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => Own.In.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => {Cs.Bad(r) == False{} : Bool}, k, +b => l =>
          Own.in.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => {Cs.Bad(r) == False{} : Bool}, l, +w => +s2 => m => lives(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, m))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      Own.in.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Cs.Run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, w => Pc.Passes(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty, r => {Cs.Bad(r) == False{} : Bool}, h, +w => k => lives(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k => Empty.absurd({Cs.Bad(Nt.Res.more{}) == False{} : Bool}, k))
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      Own.in.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs),
        u => Nt.Res.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Lg.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g),
        u => Own.In.words(Ck.State.exps(nr, s, es, ls), +ws => Own.In.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Own.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), r => {Cs.Bad(r) == False{} : Bool}, h, +w => k => lives(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k0 =>
        Own.in.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Lg.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Own.In.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Own.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), r => {Cs.Bad(r) == False{} : Bool}, k0, +ws => k =>
          Own.in.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Lg.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Own.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => {Cs.Bad(r) == False{} : Bool}, k, +b => l =>
            in.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Cs.Run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => {Cs.Bad(r) == False{} : Bool}, l, +w => +s2 => m => lives(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, m)))))
    case 0n Nt.Ins.jump{+f, +es}:
      Empty.absurd({Cs.Bad(Cs.Run(nr, 0n, Nt.Ins.jump{f, es}, ls, s, fs)) == False{} : Bool}, h)
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      Own.in.words(Ck.State.exps(nr, s, es, ls), +ws => Lg.jump(p, f, ws, s), +ws => Pc.Enter(nr, p, f, ws, s, fs, g, b => Pc.Passes(nr, p, b, ws, s, fs, g)), r => {Cs.Bad(r) == False{} : Bool}, h, +ws => _ => {==})
    case 0n Nt.Ins.goto{+i, +es}:
      Empty.absurd({Cs.Bad(Cs.Run(nr, 0n, Nt.Ins.goto{i, es}, ls, s, fs)) == False{} : Bool}, h)
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      Own.in.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.word(Ck.State.exp(nr, s, i, ls), x => Lg.goto(p, x, ws, s)), +ws => Own.In.word(Ck.State.exp(nr, s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => Own.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, fs, g, b => Pc.Passes(nr, p, b, ws, s, fs, g)))>), r => {Cs.Bad(r) == False{} : Bool}, h, +ws => k =>
        Own.in.word(Ck.State.exp(nr, s, i, ls), x => Lg.goto(p, x, ws, s), x => Sigma<&2, &2, Nt.Fn, f => Own.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, fs, g, b => Pc.Passes(nr, p, b, ws, s, fs, g)))>, r => {Cs.Bad(r) == False{} : Bool}, k, +x => _ => {==}))
    case 0n Nt.Ins.ret{+e}:
      Empty.absurd({Cs.Bad(Cs.Run(nr, 0n, Nt.Ins.ret{e}, ls, s, fs)) == False{} : Bool}, h)
    case 1n+(+p) Nt.Ins.ret{+e}:
      Empty.absurd({Cs.Bad(Cs.Run(nr, 1n+p, Nt.Ins.ret{e}, ls, s, fs)) == False{} : Bool}, h)
    case 0n Nt.Ins.trap{}:
      Empty.absurd({Cs.Bad(Cs.Run(nr, 0n, Nt.Ins.trap{}, ls, s, fs)) == False{} : Bool}, h)
    case 1n+(+p) Nt.Ins.trap{}:
      Empty.absurd({Cs.Bad(Cs.Run(nr, 1n+p, Nt.Ins.trap{}, ls, s, fs)) == False{} : Bool}, h)
