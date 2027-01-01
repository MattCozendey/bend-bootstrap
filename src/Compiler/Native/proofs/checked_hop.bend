import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt
import ./passes.bend as P
import ./checked_passes.bend as Pc
import ./checked.bend as Ck
import ./hop.bend as Own

# Generated from hop.bend by handover/tools/ruled/native.py: the same for the run that keeps the rule nr (checked.bend)

def run(+nr: Ck.Rule, n: Nat, c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match n c:
    case +n0 Nt.Ins.let{e, d}:
      Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{o, x, y, h, m}:
      Nt.Res.if(Ck.State.test(nr, s, o, x, y, ls), u => run(nr, n0, h, ls, s, fs), u => run(nr, n0, m, ls, s, fs))
    case +n0 Nt.Ins.cell{t, es, d}:
      Nt.Res.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.store{a, i, e, d}:
      Nt.Res.adr(Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w =>
        Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => run(nr, n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.set{i, e, d}:
      Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => run(nr, n0, d, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{a, x, e, d}:
      Nt.Res.place(Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), p => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b =>
        Nt.Res.state(Ck.State.put(nr, s, p, b), s2 => run(nr, n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.grow{e, d}:
      Nt.Res.num(Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{e, d}:
      Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{a, e, d}:
      Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => run(nr, n0, d, ls, s2, fs)))
    case +n0 Nt.Ins.flat_grow{e, d}:
      Nt.Res.num(Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case 0n Nt.Ins.call{_, _, _}:
      Nt.Res.more{}
    case 1n+(+p) Nt.Ins.call{+f, es, +d}:
      Nt.Res.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b =>
        Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))
    case 0n Nt.Ins.fix{o, x, y, a, _, _, d}:
      Nt.Res.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{})
    case 1n+(+p) Nt.Ins.fix{o, x, y, a, f, es, +d}:
      Nt.Res.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), u =>
        Nt.Res.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b =>
          Own.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{_, _}:
      Nt.Res.more{}
    case 1n+(+p) Nt.Ins.jump{+f, es}:
      Nt.Res.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Own.tail(p, f, ws, s)))
    case 0n Nt.Ins.goto{_, _}:
      Nt.Res.more{}
    case 1n+(+p) Nt.Ins.goto{i, es}:
      Nt.Res.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.word(Ck.State.exp(nr, s, i, ls), +x =>
        Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Own.tail(p, Own.Name(Nt.Wd.fn(x)), ws, s))))
    case _ Nt.Ins.ret{e}:
      Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Own.done(w, s))
    case _ Nt.Ins.trap{}:
      Nt.Res.trap{}

def Enter(+nr: Ck.Rule, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  Pc.Enter(nr, p, f, ws, s, fs, g, b => Pc.Passes(nr, p, b, ws, s, fs, g))

def Named(+nr: Ck.Rule, +p: Nat, x: Nt.Wd, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Enter(nr, p, f, ws, s, fs, g))>

def Goes.fun(+nr: Ck.Rule, ws: P.Wds(), +p: Nat, +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  match ws:
    case Con{Nt.Wd.fun{+f}, +us}:
      Enter(nr, p, f, us, s, fs, g)
    case _:
      Empty

def Goes.at(+nr: Ck.Rule, n: Nat, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  match n:
    case 0n:
      Empty
    case 1n+(+p):
      Goes.fun(nr, ws, p, s, fs, g)

def Goes(+nr: Ck.Rule, r: Nt.Res, +fs: P.Fs(), +g: P.Stop) -> Data:
  match r:
    case Nt.Res.ret{Nt.Wd.flat{+ws, n}, +s}:
      Goes.at(nr, n, ws, s, fs, g)
    case _:
      Empty

# a function that a run under a rule may enter is the function
def up.if(m: Bool, +d: Maybe<&2, Nt.Fun>, +n: Nat, +b: Nt.Ins, e: {Nt.Fun.code(Bool.pick(Maybe<&2, Nt.Fun>, m, None{}, d), n) == Some{b} : Maybe<&2, Nt.Ins>}) -> {Nt.Fun.code(d, n) == Some{b} : Maybe<&2, Nt.Ins>}:
  match m e:
    case True{} x:
      K.none.some(Nt.Ins, {Nt.Fun.code(d, n) == Some{b} : Maybe<&2, Nt.Ins>}, b, x)
    case False{} x:
      x

def up(+nr: Ck.Rule, +fs: P.Fs(), +f: Nt.Fn, +n: Nat, +b: Nt.Ins, e: {Nt.Fun.code(Ck.Plain.find(nr, fs, f), n) == Some{b} : Maybe<&2, Nt.Ins>}) -> {Nt.Fun.code(Nt.Fun.find(fs, f), n) == Some{b} : Maybe<&2, Nt.Ins>}:
  up.if(Ck.Marked(nr, f), Nt.Fun.find(fs, f), n, b, e)

def entered(+nr: Ck.Rule, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, +h: Enter(nr, p, f, ws, s, fs, g)) -> Goes(nr, Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Own.tail(p, f, ws, s)), fs, g):
  (+b, (+e, _)) = h
  %Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), Some{b}, up(nr, fs, f, List.length(&2, Nt.Wd, ws), b, e)) : Goes(nr, Nt.Res.code(_, _ => Own.tail(p, f, ws, s)), fs, g)
  h

def entered.goto(+nr: Ck.Rule, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, +h: Enter(nr, p, f, ws, s, fs, g)) -> Goes(nr, Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws)), _ => Own.tail(p, f, ws, s)), fs, g):
  (+b, (e, _)) = h
  %Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws)), Some{b}, e) : Goes(nr, Nt.Res.code(_, _ => Own.tail(p, f, ws, s)), fs, g)
  h

def goto.at(+nr: Ck.Rule, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, +h: Enter(nr, p, f, ws, s, fs, g)) -> Goes(nr, Nt.Res.goto(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), _ => Own.tail(p, f, ws, s)), fs, g):
  (+b, (+e, _)) = h
  %Equal.sym(Nt.Res, Nt.Res.goto(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), _ => Own.tail(p, f, ws, s)), Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws)), _ => Own.tail(p, f, ws, s)), P.goto(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), _ => Own.tail(p, f, ws, s), b, e)) : Goes(nr, _, fs, g)
  entered.goto(nr, p, f, ws, s, fs, g, h)

def named(+nr: Ck.Rule, +p: Nat, +x: Nt.Wd, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: Named(nr, p, x, ws, s, fs, g)) -> Goes(nr, Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Own.tail(p, Own.Name(Nt.Wd.fn(x)), ws, s)), fs, g):
  (+f, (a, +k)) = h
  %Equal.sym(Maybe<&2, Nt.Fn>, Nt.Wd.fn(x), Some{f}, a) : Goes(nr, Nt.Res.goto(Ck.Plain.named(nr, fs, _), List.length(&2, Nt.Wd, ws), y => Own.tail(p, Own.Name(_), ws, s)), fs, g)
  goto.at(nr, p, f, ws, s, fs, g, k)

def comes(+nr: Ck.Rule, n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: Pc.Passes(nr, n, c, ls, s, fs, g)) -> Goes(nr, run(nr, n, c, ls, s, fs), fs, g):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      P.in.word(Ck.State.exp(nr, s, e, ls), w => run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), r => Goes(nr, r, fs, g), h, +w => k => comes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g, k))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      P.in.if(Ck.State.test(nr, s, o, x, y, ls), u => run(nr, n0, a, ls, s, fs), u => run(nr, n0, b, ls, s, fs), u => Pc.Passes(nr, n0, a, ls, s, fs, g), u => Pc.Passes(nr, n0, b, ls, s, fs, g), r => Goes(nr, r, fs, g), h, k => comes(nr, n0, a, ls, s, fs, g, k), k => comes(nr, n0, b, ls, s, fs, g, k))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      P.in.words(Ck.State.exps(nr, s, es, ls), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => P.In.made(Ck.State.cell(nr, s, t, ws), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Goes(nr, r, fs, g), h, +ws => k =>
        P.in.made(Ck.State.cell(nr, s, t, ws), w => s2 => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Goes(nr, r, fs, g), k, +w => +s2 => l => comes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      P.in.adr(Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => run(nr, n0, d, ls, s2, fs))), b => P.In.word(Ck.State.exp(nr, s, e, ls), w => P.In.state(Ck.State.store(nr, s, b, w), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g))), r => Goes(nr, r, fs, g), h, +b => k =>
        P.in.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => run(nr, n0, d, ls, s2, fs)), w => P.In.state(Ck.State.store(nr, s, b, w), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g)), r => Goes(nr, r, fs, g), k, +w => l =>
          P.in.state(Ck.State.store(nr, s, b, w), s2 => run(nr, n0, d, ls, s2, fs), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g), r => Goes(nr, r, fs, g), l, +s2 => m => comes(nr, n0, d, ls, s2, fs, g, m))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      P.in.word(Ck.State.exp(nr, s, e, ls), w => run(nr, n0, d, ls, Nt.State.set(s, i, w), fs), w => Pc.Passes(nr, n0, d, ls, Nt.State.set(s, i, w), fs, g), r => Goes(nr, r, fs, g), h, +w => k => comes(nr, n0, d, ls, Nt.State.set(s, i, w), fs, g, k))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      P.in.place(Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), q => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => run(nr, n0, d, ls, s2, fs))), q => P.In.byte(Ck.State.exp(nr, s, e, ls), b => P.In.state(Ck.State.put(nr, s, q, b), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g))), r => Goes(nr, r, fs, g), h, +q => k =>
        P.in.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => run(nr, n0, d, ls, s2, fs)), b => P.In.state(Ck.State.put(nr, s, q, b), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g)), r => Goes(nr, r, fs, g), k, +b => l =>
          P.in.state(Ck.State.put(nr, s, q, b), s2 => run(nr, n0, d, ls, s2, fs), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g), r => Goes(nr, r, fs, g), l, +s2 => m => comes(nr, n0, d, ls, s2, fs, g, m))))
    case +n0 Nt.Ins.grow{+e, +d}:
      P.in.num(Ck.State.exp(nr, s, e, ls), k0 => Nt.Res.made(Nt.State.grow(s, k0), w => s2 => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k0 => P.In.made(Nt.State.grow(s, k0), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Goes(nr, r, fs, g), h, +k0 => k =>
        P.in.made(Nt.State.grow(s, k0), w => s2 => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Goes(nr, r, fs, g), k, +w => +s2 => l => comes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      P.in.num(Ck.State.exp(nr, s, e, ls), k0 => Nt.Res.made(Nt.State.flat.grow(s, k0), w => s2 => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k0 => P.In.made(Nt.State.flat.grow(s, k0), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Goes(nr, r, fs, g), h, +k0 => k =>
        P.in.made(Nt.State.flat.grow(s, k0), w => s2 => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Goes(nr, r, fs, g), k, +w => +s2 => l => comes(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      P.in.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Pc.Passes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g), r => Goes(nr, r, fs, g), h, +w => k => comes(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, g, k))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      P.in.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => run(nr, n0, d, ls, s2, fs)), w => P.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g)), r => Goes(nr, r, fs, g), h, +w => k =>
        P.in.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => run(nr, n0, d, ls, s2, fs), s2 => Pc.Passes(nr, n0, d, ls, s2, fs, g), r => Goes(nr, r, fs, g), k, +s2 => l => comes(nr, n0, d, ls, s2, fs, g, l)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      Empty.absurd(Goes(nr, run(nr, 0n, Nt.Ins.call{f, es, d}, ls, s, fs), fs, g), h)
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      P.in.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => P.In.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), r => Goes(nr, r, fs, g), h, +ws => k =>
        P.in.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => P.In.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Goes(nr, r, fs, g), k, +b => l =>
          P.in.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Goes(nr, r, fs, g), l, +w => +s2 => m => comes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, m))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      P.in.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, w => Pc.Passes(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty, r => Goes(nr, r, fs, g), h, +w => k => comes(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k => Empty.absurd(Goes(nr, Nt.Res.more{}, fs, g), k))
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      P.in.fix(Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs),
        u => Nt.Res.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Own.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g),
        u => P.In.words(Ck.State.exps(nr, s, es, ls), +ws => P.In.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), r => Goes(nr, r, fs, g), h, +w => k => comes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k0 =>
        P.in.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Own.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => P.In.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), r => Goes(nr, r, fs, g), k0, +ws => k =>
          P.in.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Own.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => P.In.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Goes(nr, r, fs, g), k, +b => l =>
            Own.in.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Pc.Passes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Goes(nr, r, fs, g), l, +w => +s2 => m => comes(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, m)))))
    case 0n Nt.Ins.jump{+f, +es}:
      Empty.absurd(Goes(nr, run(nr, 0n, Nt.Ins.jump{f, es}, ls, s, fs), fs, g), h)
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      P.in.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Own.tail(p, f, ws, s)), +ws => Enter(nr, p, f, ws, s, fs, g), r => Goes(nr, r, fs, g), h, +ws => k => entered(nr, p, f, ws, s, fs, g, k))
    case 0n Nt.Ins.goto{+i, +es}:
      Empty.absurd(Goes(nr, run(nr, 0n, Nt.Ins.goto{i, es}, ls, s, fs), fs, g), h)
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      P.in.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.word(Ck.State.exp(nr, s, i, ls), +x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Own.tail(p, Own.Name(Nt.Wd.fn(x)), ws, s))), +ws => P.In.word(Ck.State.exp(nr, s, i, ls), x => Named(nr, p, x, ws, s, fs, g)), r => Goes(nr, r, fs, g), h, +ws => k =>
        P.in.word(Ck.State.exp(nr, s, i, ls), +x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Own.tail(p, Own.Name(Nt.Wd.fn(x)), ws, s)), x => Named(nr, p, x, ws, s, fs, g), r => Goes(nr, r, fs, g), k, +x => l => named(nr, p, x, ws, s, fs, g, l)))
    case 0n Nt.Ins.ret{+e}:
      Empty.absurd(Goes(nr, run(nr, 0n, Nt.Ins.ret{e}, ls, s, fs), fs, g), h)
    case 1n+(+p) Nt.Ins.ret{+e}:
      Empty.absurd(Goes(nr, run(nr, 1n+p, Nt.Ins.ret{e}, ls, s, fs), fs, g), h)
    case 0n Nt.Ins.trap{}:
      Empty.absurd(Goes(nr, run(nr, 0n, Nt.Ins.trap{}, ls, s, fs), fs, g), h)
    case 1n+(+p) Nt.Ins.trap{}:
      Empty.absurd(Goes(nr, run(nr, 1n+p, Nt.Ins.trap{}, ls, s, fs), fs, g), h)

def Last.fun(+nr: Ck.Rule, +p: Nat, ws: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  match ws:
    case Con{Nt.Wd.fun{+f}, +us}:
      Pc.Fn.run(nr, p, f, us, s, fs)
    case _:
      Nt.Res.wrong{}

def Last.at(+nr: Ck.Rule, n: Nat, ws: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  match n:
    case 0n:
      Own.Last.word(ws, s)
    case 1n+(+p):
      Last.fun(nr, p, ws, s, fs)

def Last(+nr: Ck.Rule, r: Nt.Res, +fs: P.Fs()) -> Nt.Res:
  match r:
    case Nt.Res.ret{Nt.Wd.flat{ws, n}, +s}:
      Last.at(nr, n, ws, s, fs)
    case Nt.Res.trap{}:
      Nt.Res.trap{}
    case Nt.Res.more{}:
      Nt.Res.more{}
    case _:
      Nt.Res.wrong{}

def Ends(+nr: Ck.Rule, +fs: P.Fs(), a: Nt.Res, r: Nt.Res) -> Data:
  {a == Last(nr, r, fs) : Nt.Res}

def two.word(+nr: Ck.Rule, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.Wd -> Ends(nr, fs, f(x), g(x))) -> Ends(nr, fs, Nt.Res.word(w, f), Nt.Res.word(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.words(+nr: Ck.Rule, w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, +fs: P.Fs(), next: @+x: List<&2, Nt.Wd> -> Ends(nr, fs, f(x), g(x))) -> Ends(nr, fs, Nt.Res.words(w, f), Nt.Res.words(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.state(+nr: Ck.Rule, w: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.State -> Ends(nr, fs, f(x), g(x))) -> Ends(nr, fs, Nt.Res.state(w, f), Nt.Res.state(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.place(+nr: Ck.Rule, w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.Place -> Ends(nr, fs, f(x), g(x))) -> Ends(nr, fs, Nt.Res.place(w, f), Nt.Res.place(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.adr(+nr: Ck.Rule, w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, +fs: P.Fs(), next: @+x: Nat -> Ends(nr, fs, f(x), g(x))) -> Ends(nr, fs, Nt.Res.adr(w, f), Nt.Res.adr(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.code(+nr: Ck.Rule, w: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.Ins -> Ends(nr, fs, f(x), g(x))) -> Ends(nr, fs, Nt.Res.code(w, f), Nt.Res.code(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.made(+nr: Ck.Rule, r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: @+w: Nt.Wd -> @+s: Nt.State -> Ends(nr, fs, f(w)(s), g(w)(s))) -> Ends(nr, fs, Nt.Res.made(r, f), Nt.Res.made(r, g)):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)
    case Nt.Made.wrong{}:
      {==}

def two.then(+nr: Ck.Rule, r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: @+w: Nt.Wd -> @+s: Nt.State -> Ends(nr, fs, f(w)(s), g(w)(s))) -> Ends(nr, fs, Nt.Res.then(r, f), Nt.Res.then(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def two.need.if(+nr: Ck.Rule, b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: Ends(nr, fs, f(w)(s), g(w)(s))) -> Ends(nr, fs, Nt.Res.need.if(b, w, s, f), Own.need.if(b, w, s, g)):
  match b:
    case Some{True{}}:
      {==}
    case Some{False{}}:
      next
    case None{}:
      {==}

def two.need(+nr: Ck.Rule, r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: @+w: Nt.Wd -> @+s: Nt.State -> Ends(nr, fs, f(w)(s), g(w)(s))) -> Ends(nr, fs, Nt.Res.need(r, f), Own.need(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      two.need.if(nr, Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, g, fs, next(w)(s))
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def two.if(+nr: Ck.Rule, b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -F: Unit -> Nt.Res, -G: Unit -> Nt.Res, +fs: P.Fs(), yes: Ends(nr, fs, f(Unit{}), F(Unit{})), no: Ends(nr, fs, g(Unit{}), G(Unit{}))) -> Ends(nr, fs, Nt.Res.if(b, f, g), Nt.Res.if(b, F, G)):
  match b:
    case Some{True{}}:
      yes
    case Some{False{}}:
      no
    case None{}:
      {==}

def two.fix(+nr: Ck.Rule, b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -F: Nt.Wd -> Nt.Res, -G: Unit -> Nt.Res, +fs: P.Fs(), yes: @+x: Nt.Wd -> Ends(nr, fs, f(x), F(x)), no: Ends(nr, fs, g(Unit{}), G(Unit{}))) -> Ends(nr, fs, Nt.Res.fix(b, w, f, g), Nt.Res.fix(b, w, F, G)):
  match b:
    case Some{True{}}:
      two.word(nr, w, f, F, fs, yes)
    case Some{False{}}:
      no
    case None{}:
      {==}

def two.num(+nr: Ck.Rule, w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, +fs: P.Fs(), next: @+x: Nat -> Ends(nr, fs, f(x), g(x))) -> Ends(nr, fs, Nt.Res.num(w, f), Nt.Res.num(w, g)):
  match w:
    case Some{Nt.Wd.num{+x}}:
      next(x)
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.ctor{_}}:
      {==}
    case Some{Nt.Wd.odd{_}}:
      {==}
    case Some{Nt.Wd.lab{_}}:
      {==}
    case Some{Nt.Wd.rfl{}}:
      {==}
    case Some{Nt.Wd.opq{}}:
      {==}
    case Some{Nt.Wd.nil{}}:
      {==}
    case Some{Nt.Wd.nat{_}}:
      {==}
    case Some{Nt.Wd.word{_, _}}:
      {==}
    case Some{Nt.Wd.u32{_}}:
      {==}
    case Some{Nt.Wd.fun{_}}:
      {==}
    case Some{Nt.Wd.exp{_}}:
      {==}
    case Some{Nt.Wd.none{}}:
      {==}
    case Some{Nt.Wd.hdr{_, _}}:
      {==}
    case Some{Nt.Wd.fwd{_}}:
      {==}
    case Some{Nt.Wd.adr{_}}:
      {==}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.flat{_, _}}:
      {==}
    case Some{Nt.Wd.slot{_, _}}:
      {==}
    case Some{Nt.Wd.raw{_}}:
      {==}
    case None{}:
      {==}

def two.byte.n(+nr: Ck.Rule, n: Nat, +b: Word(n), -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, +fs: P.Fs(), next: @+x: Word(8n) -> Ends(nr, fs, f(x), g(x))) -> Ends(nr, fs, Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f), Nt.Res.byte(Some{Nt.Wd.word{n, b}}, g)):
  match n b:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n +b0:
      next(b0)
    case 9n+_ _:
      {==}

def two.byte(+nr: Ck.Rule, w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, +fs: P.Fs(), next: @+x: Word(8n) -> Ends(nr, fs, f(x), g(x))) -> Ends(nr, fs, Nt.Res.byte(w, f), Nt.Res.byte(w, g)):
  match w:
    case Some{Nt.Wd.word{+n, +b}}:
      two.byte.n(nr, n, b, f, g, fs, next)
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.ctor{_}}:
      {==}
    case Some{Nt.Wd.odd{_}}:
      {==}
    case Some{Nt.Wd.lab{_}}:
      {==}
    case Some{Nt.Wd.rfl{}}:
      {==}
    case Some{Nt.Wd.opq{}}:
      {==}
    case Some{Nt.Wd.nil{}}:
      {==}
    case Some{Nt.Wd.nat{_}}:
      {==}
    case Some{Nt.Wd.u32{_}}:
      {==}
    case Some{Nt.Wd.fun{_}}:
      {==}
    case Some{Nt.Wd.exp{_}}:
      {==}
    case Some{Nt.Wd.none{}}:
      {==}
    case Some{Nt.Wd.hdr{_, _}}:
      {==}
    case Some{Nt.Wd.fwd{_}}:
      {==}
    case Some{Nt.Wd.adr{_}}:
      {==}
    case Some{Nt.Wd.num{_}}:
      {==}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.flat{_, _}}:
      {==}
    case Some{Nt.Wd.slot{_, _}}:
      {==}
    case Some{Nt.Wd.raw{_}}:
      {==}
    case None{}:
      {==}

def last.goto.if(+nr: Ck.Rule, ok: Bool, +c: Nt.Ins, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +e: {Nt.Fun.code(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws)) == Nt.Fun.code.if(ok, c) : Maybe<&2, Nt.Ins>}) -> Ends(nr, fs, Nt.Res.goto.if(ok, c, b => Ck.Ins.run(nr, p, b, ws, s, fs)), Nt.Res.goto.if(ok, c, _ => Own.tail(p, f, ws, s))):
  match ok:
    case True{}:
      %Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws)), Some{c}, e) : {Ck.Ins.run(nr, p, c, ws, s, fs) == Nt.Res.code(_, b => Ck.Ins.run(nr, p, b, ws, s, fs)) : Nt.Res}
      {==}
    case False{}:
      {==}

def last.goto.at(+nr: Ck.Rule, d: Maybe<&2, Nt.Fun>, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +e: {Ck.Plain.find(nr, fs, f) == d : Maybe<&2, Nt.Fun>}) -> Ends(nr, fs, Nt.Res.goto(d, List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(nr, p, b, ws, s, fs)), Nt.Res.goto(d, List.length(&2, Nt.Wd, ws), _ => Own.tail(p, f, ws, s))):
  match d:
    case Some{Nt.Fun{+n, +m, +c}}:
      last.goto.if(nr, Nat.is_eq(m, List.length(&2, Nt.Wd, ws)), c, p, f, ws, s, fs, Equal.cong(Maybe<&2, Nt.Fun>, Maybe<&2, Nt.Ins>, x => Nt.Fun.code(x, List.length(&2, Nt.Wd, ws)), Ck.Plain.find(nr, fs, f), Some{Nt.Fun{n, m, c}}, e))
    case None{}:
      {==}

def last.goto(+nr: Ck.Rule, x: Maybe<&2, Nt.Fn>, +p: Nat, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Ends(nr, fs, Nt.Res.goto(Ck.Plain.named(nr, fs, x), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(nr, p, b, ws, s, fs)), Nt.Res.goto(Ck.Plain.named(nr, fs, x), List.length(&2, Nt.Wd, ws), _ => Own.tail(p, Own.Name(x), ws, s))):
  match x:
    case Some{+f}:
      last.goto.at(nr, Ck.Plain.find(nr, fs, f), p, f, ws, s, fs, {==})
    case None{}:
      {==}

def last.jump(+nr: Ck.Rule, c: Maybe<&2, Nt.Ins>, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +e: {Nt.Fun.code(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws)) == c : Maybe<&2, Nt.Ins>}) -> Ends(nr, fs, Nt.Res.code(c, b => Ck.Ins.run(nr, p, b, ws, s, fs)), Nt.Res.code(c, _ => Own.tail(p, f, ws, s))):
  match c:
    case Some{+b}:
      %Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws)), Some{b}, e) : {Ck.Ins.run(nr, p, b, ws, s, fs) == Nt.Res.code(_, y => Ck.Ins.run(nr, p, y, ws, s, fs)) : Nt.Res}
      {==}
    case None{}:
      {==}

# a function that the rule does not enter: the run behind the tail is wrong too
def last.jump.no(+nr: Ck.Rule, c: Maybe<&2, Nt.Ins>, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +e: {Ck.Plain.find(nr, fs, f) == None{} : Maybe<&2, Nt.Fun>}) -> Ends(nr, fs, Nt.Res.wrong{}, Nt.Res.code(c, _ => Own.tail(p, f, ws, s))):
  match c:
    case Some{+b}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Ck.Plain.find(nr, fs, f), None{}, e) : {Nt.Res.wrong{} == Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), y => Ck.Ins.run(nr, p, y, ws, s, fs)) : Nt.Res}
      {==}
    case None{}:
      {==}

def last.jump.by(m: Bool, +nr: Ck.Rule, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), e: {Ck.Plain.find(nr, fs, f) == Bool.pick(Maybe<&2, Nt.Fun>, m, None{}, Nt.Fun.find(fs, f)) : Maybe<&2, Nt.Fun>}) -> Ends(nr, fs, Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(nr, p, b, ws, s, fs)), Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Own.tail(p, f, ws, s))):
  match m e:
    case True{} +x:
      %Equal.sym(Maybe<&2, Nt.Fun>, Ck.Plain.find(nr, fs, f), None{}, x) : Ends(nr, fs, Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(nr, p, b, ws, s, fs)), Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Own.tail(p, f, ws, s)))
      last.jump.no(nr, Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), p, f, ws, s, fs, x)
    case False{} +x:
      %Equal.sym(Maybe<&2, Nt.Fun>, Ck.Plain.find(nr, fs, f), Nt.Fun.find(fs, f), x) : Ends(nr, fs, Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(nr, p, b, ws, s, fs)), Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Own.tail(p, f, ws, s)))
      last.jump(nr, Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), p, f, ws, s, fs, Equal.cong(Maybe<&2, Nt.Fun>, Maybe<&2, Nt.Ins>, d => Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), Ck.Plain.find(nr, fs, f), Nt.Fun.find(fs, f), x))

def last(+nr: Ck.Rule, n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Ends(nr, fs, Ck.Ins.run(nr, n, c, ls, s, fs), run(nr, n, c, ls, s, fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      two.word(nr, Ck.State.exp(nr, s, e, ls), w => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), fs, +w => last(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      two.if(nr, Ck.State.test(nr, s, o, x, y, ls), _ => Ck.Ins.run(nr, n0, a, ls, s, fs), _ => Ck.Ins.run(nr, n0, b, ls, s, fs), _ => run(nr, n0, a, ls, s, fs), _ => run(nr, n0, b, ls, s, fs), fs, last(nr, n0, a, ls, s, fs), last(nr, n0, b, ls, s, fs))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      two.words(nr, Ck.State.exps(nr, s, es, ls), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +ws => two.made(nr, Ck.State.cell(nr, s, t, ws), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      two.adr(nr, Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs))), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => run(nr, n0, d, ls, s2, fs))), fs, +b => two.word(nr, Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs)), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => run(nr, n0, d, ls, s2, fs)), fs, +w => two.state(nr, Ck.State.store(nr, s, b, w), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs), s2 => run(nr, n0, d, ls, s2, fs), fs, +s2 => last(nr, n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      two.word(nr, Ck.State.exp(nr, s, e, ls), w => Ck.Ins.run(nr, n0, d, ls, Nt.State.set(s, i, w), fs), w => run(nr, n0, d, ls, Nt.State.set(s, i, w), fs), fs, +w => last(nr, n0, d, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      two.place(nr, Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), q => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs))), q => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => run(nr, n0, d, ls, s2, fs))), fs, +q => two.byte(nr, Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs)), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => run(nr, n0, d, ls, s2, fs)), fs, +b => two.state(nr, Ck.State.put(nr, s, q, b), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs), s2 => run(nr, n0, d, ls, s2, fs), fs, +s2 => last(nr, n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.grow{+e, +d}:
      two.num(nr, Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +k => two.made(nr, Nt.State.grow(s, k), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      two.num(nr, Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +k => two.made(nr, Nt.State.flat.grow(s, k), w => s2 => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      two.word(nr, Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Ck.Ins.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), fs, +w => last(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      two.word(nr, Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => run(nr, n0, d, ls, s2, fs)), fs, +w => two.state(nr, Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Ck.Ins.run(nr, n0, d, ls, s2, fs), s2 => run(nr, n0, d, ls, s2, fs), fs, +s2 => last(nr, n0, d, ls, s2, fs)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      two.words(nr, Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), fs, +ws => two.code(nr, Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +b => two.then(nr, Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      two.fix(nr, Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Ck.Ins.run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.more{}, w => run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.more{}, fs, +w => last(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs), {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      two.fix(nr, Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Own.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), fs, +w => last(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), two.words(nr, Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Own.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), fs, +ws => two.code(nr, Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Own.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +b => two.need(nr, Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Ck.Ins.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{+f, +es}:
      {==}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      two.words(nr, Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(nr, p, b, ws, s, fs)), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Own.tail(p, f, ws, s)), fs, +ws => last.jump.by(Ck.Marked(nr, f), nr, p, f, ws, s, fs, {==}))
    case 0n Nt.Ins.goto{+i, +es}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      two.words(nr, Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.word(Ck.State.exp(nr, s, i, ls), +x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(nr, p, b, ws, s, fs))), +ws => Nt.Res.word(Ck.State.exp(nr, s, i, ls), +x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Own.tail(p, Own.Name(Nt.Wd.fn(x)), ws, s))), fs, +ws => two.word(nr, Ck.State.exp(nr, s, i, ls), +x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(nr, p, b, ws, s, fs)), +x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Own.tail(p, Own.Name(Nt.Wd.fn(x)), ws, s)), fs, +x => last.goto(nr, Nt.Wd.fn(x), p, ws, s, fs)))
    case 0n Nt.Ins.ret{+e}:
      two.word(nr, Ck.State.exp(nr, s, e, ls), w => Nt.Res.ret{w, s}, w => Own.done(w, s), fs, +w => {==})
    case 0n Nt.Ins.trap{}:
      {==}
    case 1n+_ Nt.Ins.ret{+e}:
      two.word(nr, Ck.State.exp(nr, s, e, ls), w => Nt.Res.ret{w, s}, w => Own.done(w, s), fs, +w => {==})
    case 1n+_ Nt.Ins.trap{}:
      {==}
