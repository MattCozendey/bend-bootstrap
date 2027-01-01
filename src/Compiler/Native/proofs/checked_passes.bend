import Base
import ../impl.bend as Nt
import ./checked.bend as Ck
import ./passes.bend as Own

# Generated from passes.bend by handover/tools/ruled/native.py: the same for the run that keeps the rule nr (checked.bend)

def Fn.run(+nr: Ck.Rule, +p: Nat, f: Nt.Fn, +ws: Own.Wds(), +s: Nt.State, +fs: Own.Fs()) -> Nt.Res:
  Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws)), c => Ck.Ins.run(nr, p, c, ws, s, fs))

def Stop.run(+nr: Ck.Rule, g: Own.Stop, +fs: Own.Fs()) -> Nt.Res:
  match g:
    case Own.Stop{+j, f, +ws, +s}:
      Fn.run(nr, j, f, ws, s, fs)

def Enter(+nr: Ck.Rule, +p: Nat, +f: Nt.Fn, +ws: Own.Wds(), +s: Nt.State, +fs: Own.Fs(), +g: Own.Stop, -P: Nt.Ins -> Data) -> Data:
  Sigma<&2, &2, Nt.Ins, b => Own.And({Nt.Fun.code(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>}, Own.Alt({Own.Stop{p, f, ws, s} == g : Own.Stop}, P(b)))>

def Passes(+nr: Ck.Rule, n: Nat, c: Nt.Ins, +ls: Own.Wds(), +s: Nt.State, +fs: Own.Fs(), +g: Own.Stop) -> Data:
  match n c:
    case +n0 Nt.Ins.let{e, d}:
      Own.In.word(Ck.State.exp(nr, s, e, ls), w => Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g))
    case +n0 Nt.Ins.if{o, x, y, h, m}:
      Own.In.if(Ck.State.test(nr, s, o, x, y, ls), u => Passes(nr, n0, h, ls, s, fs, g), u => Passes(nr, n0, m, ls, s, fs, g))
    case +n0 Nt.Ins.cell{t, es, d}:
      Own.In.words(Ck.State.exps(nr, s, es, ls), ws => Own.In.made(Ck.State.cell(nr, s, t, ws), w => s2 => Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)))
    case +n0 Nt.Ins.store{a, i, e, d}:
      Own.In.adr(Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => Own.In.word(Ck.State.exp(nr, s, e, ls), w => Own.In.state(Ck.State.store(nr, s, b, w), s2 => Passes(nr, n0, d, ls, s2, fs, g))))
    case +n0 Nt.Ins.set{i, e, d}:
      Own.In.word(Ck.State.exp(nr, s, e, ls), w => Passes(nr, n0, d, ls, Nt.State.set(s, i, w), fs, g))
    case +n0 Nt.Ins.put{a, x, e, d}:
      Own.In.place(Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), q => Own.In.byte(Ck.State.exp(nr, s, e, ls), b => Own.In.state(Ck.State.put(nr, s, q, b), s2 => Passes(nr, n0, d, ls, s2, fs, g))))
    case +n0 Nt.Ins.grow{e, d}:
      Own.In.num(Ck.State.exp(nr, s, e, ls), k => Own.In.made(Nt.State.grow(s, k), w => s2 => Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)))
    case +n0 Nt.Ins.flat_get{e, d}:
      Own.In.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g))
    case +n0 Nt.Ins.flat_set{a, e, d}:
      Own.In.word(Ck.State.exp(nr, s, e, ls), w => Own.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Passes(nr, n0, d, ls, s2, fs, g)))
    case +n0 Nt.Ins.flat_grow{e, d}:
      Own.In.num(Ck.State.exp(nr, s, e, ls), k => Own.In.made(Nt.State.flat.grow(s, k), w => s2 => Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)))
    case 0n Nt.Ins.call{_, _, _}:
      Empty
    case 1n+(+p) Nt.Ins.call{+f, es, +d}:
      Own.In.words(Ck.State.exps(nr, s, es, ls), +ws => Own.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Own.In.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))))
    case 0n Nt.Ins.fix{o, x, y, a, _, _, d}:
      Own.In.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Passes(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty)
    case 1n+(+p) Nt.Ins.fix{o, x, y, a, f, es, +d}:
      Own.In.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), u =>
        Own.In.words(Ck.State.exps(nr, s, es, ls), +ws => Own.In.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Own.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))))
    case 0n Nt.Ins.jump{_, _}:
      Empty
    case 1n+(+p) Nt.Ins.jump{+f, es}:
      Own.In.words(Ck.State.exps(nr, s, es, ls), +ws => Enter(nr, p, f, ws, s, fs, g, b => Passes(nr, p, b, ws, s, fs, g)))
    case 0n Nt.Ins.goto{_, _}:
      Empty
    case 1n+(+p) Nt.Ins.goto{i, es}:
      Own.In.words(Ck.State.exps(nr, s, es, ls), +ws => Own.In.word(Ck.State.exp(nr, s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => Own.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Enter(nr, p, f, ws, s, fs, g, b => Passes(nr, p, b, ws, s, fs, g)))>))
    case _ Nt.Ins.ret{_}:
      Empty
    case _ Nt.Ins.trap{}:
      Empty

def enter.if(+nr: Ck.Rule, b: Bool, +p: Nat, +f: Nt.Fn, +ws: Own.Wds(), +s: Nt.State, +fs: Own.Fs(), +g: Own.Stop, +c: Nt.Ins, -P: Data, +e: {Nt.Fun.code(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>}, h: Own.Pick(b, {Own.Stop{p, f, ws, s} == g : Own.Stop}, P), next: P -> {Ck.Ins.run(nr, p, c, ws, s, fs) == Stop.run(nr, g, fs) : Nt.Res}) ->
  {Fn.run(nr, p, f, ws, s, fs) == Stop.run(nr, g, fs) : Nt.Res}:
  match b:
    case True{}:
      %h : {Fn.run(nr, p, f, ws, s, fs) == Stop.run(nr, _, fs) : Nt.Res}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws)), Some{c}, e) : {Nt.Res.code(_, d => Ck.Ins.run(nr, p, d, ws, s, fs)) == Stop.run(nr, g, fs) : Nt.Res}
      next(h)

def enter(+nr: Ck.Rule, +p: Nat, +f: Nt.Fn, +ws: Own.Wds(), +s: Nt.State, +fs: Own.Fs(), +g: Own.Stop, -P: Nt.Ins -> Data, h: Enter(nr, p, f, ws, s, fs, g, P), next: @+c: Nt.Ins -> P(c) -> {Ck.Ins.run(nr, p, c, ws, s, fs) == Stop.run(nr, g, fs) : Nt.Res}) -> {Fn.run(nr, p, f, ws, s, fs) == Stop.run(nr, g, fs) : Nt.Res}:
  (+c, (+e, (+b, i))) = h
  enter.if(nr, b, p, f, ws, s, fs, g, c, P(c), e, i, next(c))

def named(+nr: Ck.Rule, +p: Nat, +x: Nt.Wd, +ws: Own.Wds(), +s: Nt.State, +fs: Own.Fs(), +g: Own.Stop, -P: Nt.Ins -> Data, h: Sigma<&2, &2, Nt.Fn, f => Own.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Enter(nr, p, f, ws, s, fs, g, P))>, next: @+c: Nt.Ins -> P(c) -> {Ck.Ins.run(nr, p, c, ws, s, fs) == Stop.run(nr, g, fs) : Nt.Res}) ->
  {Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(nr, p, b, ws, s, fs)) == Stop.run(nr, g, fs) : Nt.Res}:
  (+f, (a, (+c, (+e, i)))) = h
  %Equal.sym(Maybe<&2, Nt.Fn>, Nt.Wd.fn(x), Some{f}, a) : {Nt.Res.goto(Ck.Plain.named(nr, fs, _), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(nr, p, b, ws, s, fs)) == Stop.run(nr, g, fs) : Nt.Res}
  Equal.trans(Nt.Res, Nt.Res.goto(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(nr, p, b, ws, s, fs)), Fn.run(nr, p, f, ws, s, fs), Stop.run(nr, g, fs), Own.goto(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(nr, p, b, ws, s, fs), c, e), enter(nr, p, f, ws, s, fs, g, P, (c, (e, i)), next))

def run(+nr: Ck.Rule, n: Nat, c: Nt.Ins, +ls: Own.Wds(), +s: Nt.State, +fs: Own.Fs(), +g: Own.Stop, h: Passes(nr, n, c, ls, s, fs, g)) -> {Ck.Ins.run(nr, n, c, ls, s, fs) == Stop.run(nr, g, fs) : Nt.Res}:
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      Own.in.word(Ck.State.exp(nr, s, e, ls), w => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), r => {r == Stop.run(nr, g, fs) : Nt.Res}, h, +w => k => run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g, k))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      Own.in.if(Ck.State.test(nr, s, o, x, y, ls), u => Ck.Ins.run(nr, n0, a, ls, s, fs), u => Ck.Ins.run(nr, n0, b, ls, s, fs), u => Passes(nr, n0, a, ls, s, fs, g), u => Passes(nr, n0, b, ls, s, fs, g), r => {r == Stop.run(nr, g, fs) : Nt.Res}, h, k => run(nr, n0, a, ls, s, fs, g, k), k => run(nr, n0, b, ls, s, fs, g, k))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      Own.in.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Own.In.made(Ck.State.cell(nr, s, t, ws), w => s2 => Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => {r == Stop.run(nr, g, fs) : Nt.Res}, h, +ws => k =>
        Own.in.made(Ck.State.cell(nr, s, t, ws), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => {r == Stop.run(nr, g, fs) : Nt.Res}, k, +w => +s2 => l => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      Own.in.adr(Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs))), b => Own.In.word(Ck.State.exp(nr, s, e, ls), w => Own.In.state(Ck.State.store(nr, s, b, w), s2 => Passes(nr, n0, d, ls, s2, fs, g))), r => {r == Stop.run(nr, g, fs) : Nt.Res}, h, +b => k =>
        Own.in.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs)), w => Own.In.state(Ck.State.store(nr, s, b, w), s2 => Passes(nr, n0, d, ls, s2, fs, g)), r => {r == Stop.run(nr, g, fs) : Nt.Res}, k, +w => l =>
          Own.in.state(Ck.State.store(nr, s, b, w), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs), s2 => Passes(nr, n0, d, ls, s2, fs, g), r => {r == Stop.run(nr, g, fs) : Nt.Res}, l, +s2 => m => run(nr, n0, d, ls, s2, fs, g, m))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      Own.in.word(Ck.State.exp(nr, s, e, ls), w => Ck.Ins.run(nr, n0, d, ls, Nt.State.set(s, i, w), fs), w => Passes(nr, n0, d, ls, Nt.State.set(s, i, w), fs, g), r => {r == Stop.run(nr, g, fs) : Nt.Res}, h, +w => k => run(nr, n0, d, ls, Nt.State.set(s, i, w), fs, g, k))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      Own.in.place(Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), q => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs))), q => Own.In.byte(Ck.State.exp(nr, s, e, ls), b => Own.In.state(Ck.State.put(nr, s, q, b), s2 => Passes(nr, n0, d, ls, s2, fs, g))), r => {r == Stop.run(nr, g, fs) : Nt.Res}, h, +q => k =>
        Own.in.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs)), b => Own.In.state(Ck.State.put(nr, s, q, b), s2 => Passes(nr, n0, d, ls, s2, fs, g)), r => {r == Stop.run(nr, g, fs) : Nt.Res}, k, +b => l =>
          Own.in.state(Ck.State.put(nr, s, q, b), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs), s2 => Passes(nr, n0, d, ls, s2, fs, g), r => {r == Stop.run(nr, g, fs) : Nt.Res}, l, +s2 => m => run(nr, n0, d, ls, s2, fs, g, m))))
    case +n0 Nt.Ins.grow{+e, +d}:
      Own.in.num(Ck.State.exp(nr, s, e, ls), k0 => Nt.Res.made(Nt.State.grow(s, k0), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k0 => Own.In.made(Nt.State.grow(s, k0), w => s2 => Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => {r == Stop.run(nr, g, fs) : Nt.Res}, h, +k0 => k =>
        Own.in.made(Nt.State.grow(s, k0), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => {r == Stop.run(nr, g, fs) : Nt.Res}, k, +w => +s2 => l => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      Own.in.num(Ck.State.exp(nr, s, e, ls), k0 => Nt.Res.made(Nt.State.flat.grow(s, k0), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k0 => Own.In.made(Nt.State.flat.grow(s, k0), w => s2 => Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => {r == Stop.run(nr, g, fs) : Nt.Res}, h, +k0 => k =>
        Own.in.made(Nt.State.flat.grow(s, k0), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => {r == Stop.run(nr, g, fs) : Nt.Res}, k, +w => +s2 => l => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      Own.in.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), r => {r == Stop.run(nr, g, fs) : Nt.Res}, h, +w => k => run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g, k))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      Own.in.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs)), w => Own.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Passes(nr, n0, d, ls, s2, fs, g)), r => {r == Stop.run(nr, g, fs) : Nt.Res}, h, +w => k =>
        Own.in.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs), s2 => Passes(nr, n0, d, ls, s2, fs, g), r => {r == Stop.run(nr, g, fs) : Nt.Res}, k, +s2 => l => run(nr, n0, d, ls, s2, fs, g, l)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      Empty.absurd({Ck.Ins.run(nr, 0n, Nt.Ins.call{f, es, d}, ls, s, fs) == Stop.run(nr, g, fs) : Nt.Res}, h)
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      Own.in.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Own.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Own.In.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), r => {r == Stop.run(nr, g, fs) : Nt.Res}, h, +ws => k =>
        Own.in.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => Own.In.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => {r == Stop.run(nr, g, fs) : Nt.Res}, k, +b => l =>
          Own.in.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => {r == Stop.run(nr, g, fs) : Nt.Res}, l, +w => +s2 => m => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, m))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      Own.in.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Ck.Ins.run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, w => Passes(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty, r => {r == Stop.run(nr, g, fs) : Nt.Res}, h, +w => k => run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k => Empty.absurd({Nt.Res.more{} == Stop.run(nr, g, fs) : Nt.Res}, k))
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      Own.in.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs),
        u => Nt.Res.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g),
        u => Own.In.words(Ck.State.exps(nr, s, es, ls), +ws => Own.In.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Own.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), r => {r == Stop.run(nr, g, fs) : Nt.Res}, h, +w => k => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k0 =>
        Own.in.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Own.In.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Own.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), r => {r == Stop.run(nr, g, fs) : Nt.Res}, k0, +ws => k =>
          Own.in.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Own.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => {r == Stop.run(nr, g, fs) : Nt.Res}, k, +b => l =>
            Own.in.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => {r == Stop.run(nr, g, fs) : Nt.Res}, l, +w => +s2 => m => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, m)))))
    case 0n Nt.Ins.jump{+f, +es}:
      Empty.absurd({Ck.Ins.run(nr, 0n, Nt.Ins.jump{f, es}, ls, s, fs) == Stop.run(nr, g, fs) : Nt.Res}, h)
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      Own.in.words(Ck.State.exps(nr, s, es, ls), +ws => Fn.run(nr, p, f, ws, s, fs), +ws => Enter(nr, p, f, ws, s, fs, g, b => Passes(nr, p, b, ws, s, fs, g)), r => {r == Stop.run(nr, g, fs) : Nt.Res}, h, +ws => k => enter(nr, p, f, ws, s, fs, g, b => Passes(nr, p, b, ws, s, fs, g), k, +b => l => run(nr, p, b, ws, s, fs, g, l)))
    case 0n Nt.Ins.goto{+i, +es}:
      Empty.absurd({Ck.Ins.run(nr, 0n, Nt.Ins.goto{i, es}, ls, s, fs) == Stop.run(nr, g, fs) : Nt.Res}, h)
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      Own.in.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.word(Ck.State.exp(nr, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(nr, p, b, ws, s, fs))), +ws => Own.In.word(Ck.State.exp(nr, s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => Own.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Enter(nr, p, f, ws, s, fs, g, b => Passes(nr, p, b, ws, s, fs, g)))>), r => {r == Stop.run(nr, g, fs) : Nt.Res}, h, +ws => k =>
        Own.in.word(Ck.State.exp(nr, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(nr, p, b, ws, s, fs)), x => Sigma<&2, &2, Nt.Fn, f => Own.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Enter(nr, p, f, ws, s, fs, g, b => Passes(nr, p, b, ws, s, fs, g)))>, r => {r == Stop.run(nr, g, fs) : Nt.Res}, k, +x => l => named(nr, p, x, ws, s, fs, g, b => Passes(nr, p, b, ws, s, fs, g), l, +b => m => run(nr, p, b, ws, s, fs, g, m))))
    case 0n Nt.Ins.ret{+e}:
      Empty.absurd({Ck.Ins.run(nr, 0n, Nt.Ins.ret{e}, ls, s, fs) == Stop.run(nr, g, fs) : Nt.Res}, h)
    case 1n+(+p) Nt.Ins.ret{+e}:
      Empty.absurd({Ck.Ins.run(nr, 1n+p, Nt.Ins.ret{e}, ls, s, fs) == Stop.run(nr, g, fs) : Nt.Res}, h)
    case 0n Nt.Ins.trap{}:
      Empty.absurd({Ck.Ins.run(nr, 0n, Nt.Ins.trap{}, ls, s, fs) == Stop.run(nr, g, fs) : Nt.Res}, h)
    case 1n+(+p) Nt.Ins.trap{}:
      Empty.absurd({Ck.Ins.run(nr, 1n+p, Nt.Ins.trap{}, ls, s, fs) == Stop.run(nr, g, fs) : Nt.Res}, h)
