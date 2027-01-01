# A run that keeps a rule, with more functions
# ============================================
#
# As ./alone_more.bend, for the run of ../../../../Compiler/Native/proofs/checked.bend: where it does not go wrong with the functions fs, it is the same with more of them. Made by handover/inside/lanes_more.py

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./alone_more.bend as Mr

def Ws() -> Data:
  List<&2, Nt.Wd>

def MF() -> Data:
  Maybe<&2, Nt.Fun>

# A rule finds fewer functions
# ----------------------------

def picked(b: Bool, +x: MF(), +y: MF(), h: Mr.Finds(x, y)) -> Mr.Finds(Bool.pick(MF(), b, None{}, x), Bool.pick(MF(), b, None{}, y)):
  match b:
    case True{}:
      Inl{{==}}
    case False{}:
      h

def finds(+o9: Ck.Rule, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs), +f: Nt.Fn) -> Mr.Finds(Ck.Plain.find(o9, fs, f), Ck.Plain.find(o9, gs, f)):
  picked(Ck.Marked(o9, f), Nt.Fun.find(fs, f), Nt.Fun.find(gs, f), Mr.finds(fs, gs, m, f))

def named(+o9: Ck.Rule, f: Maybe<&2, Nt.Fn>, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs)) -> Mr.Finds(Ck.Plain.named(o9, fs, f), Ck.Plain.named(o9, gs, f)):
  match f:
    case Some{+g}:
      finds(o9, fs, gs, m, g)
    case None{}:
      Inl{{==}}

# A call of a marked function
# ---------------------------

def meet.more(a: Nt.Res) -> {Nt.Res.more{} == Ck.Meet(a, Nt.Res.more{}) : Nt.Res}:
  match a:
    case Nt.Res.ret{_, _}:
      {==}
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def wrong.meets(r: Nt.Res, +r2: Nt.Res, +a2: Nt.Res, h: Mr.Rel(r, r2)) -> Mr.Rel(Ck.Meet(Nt.Res.wrong{}, r), Ck.Meet(a2, r2)):
  match r h:
    case Nt.Res.ret{_, Nt.State{_, _, _, _, _}} _:
      Unit{}
    case Nt.Res.trap{} _:
      Unit{}
    case Nt.Res.wrong{} _:
      Unit{}
    case Nt.Res.more{} e:
      %e : {Nt.Res.more{} == Ck.Meet(a2, _) : Nt.Res}
      meet.more(a2)

def same.yes(r: Nt.Res) -> Mr.Rel(r, r):
  match r:
    case Nt.Res.ret{_, _}:
      {==}
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      {==}

def meets.wrong(a: Nt.Res, -r2: Nt.Res) -> Mr.Rel(Ck.Meet(a, Nt.Res.wrong{}), Ck.Meet(a, r2)):
  match a:
    case Nt.Res.ret{_, Nt.State{_, _, _, _, _}}:
      Unit{}
    case Nt.Res.trap{}:
      Unit{}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      {==}

def meet.same(+a: Nt.Res, +r: Nt.Res, +r2: Nt.Res, h: Mr.Rel(r, r2)) -> Mr.Rel(Ck.Meet(a, r), Ck.Meet(a, r2)):
  Mr.both(r, r2, h, x => y => Mr.Rel(Ck.Meet(a, x), Ck.Meet(a, y)), y => meets.wrong(a, y), x => same.yes(Ck.Meet(a, x)))

def meet(a: Nt.Res, +a2: Nt.Res, +r: Nt.Res, +r2: Nt.Res, e: Mr.Rel(a, a2), h: Mr.Rel(r, r2)) -> Mr.Rel(Ck.Meet(a, r), Ck.Meet(a2, r2)):
  match a e:
    case Nt.Res.ret{+w, +s} e:
      %e : Mr.Rel(Ck.Meet(Nt.Res.ret{w, s}, r), Ck.Meet(_, r2))
      meet.same(Nt.Res.ret{w, s}, r, r2, h)
    case Nt.Res.trap{} e:
      %e : Mr.Rel(Ck.Meet(Nt.Res.trap{}, r), Ck.Meet(_, r2))
      meet.same(Nt.Res.trap{}, r, r2, h)
    case Nt.Res.wrong{} _:
      wrong.meets(r, r2, a2, h)
    case Nt.Res.more{} e:
      %e : Mr.Rel(Ck.Meet(Nt.Res.more{}, r), Ck.Meet(_, r2))
      meet.same(Nt.Res.more{}, r, r2, h)

def Called(+o9: Ck.Rule, +f: Nat, +p: Nat, +b: Nt.Ins, +ws: Ws(), +s: Nt.State, +fs: Mr.Fns()) -> Nt.Res:
  Ck.Call.run(o9, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o9, p, b, ws2, s0, fs))

def mark.ok(k: Bool, +a: Nt.Res, +a2: Nt.Res, +r: Nt.Res, +r2: Nt.Res, e: Mr.Rel(a, a2), h: Mr.Rel(r, r2)) -> Mr.Rel(Bool.pick(Nt.Res, k, Ck.Meet(a, r), Nt.Res.wrong{}), Bool.pick(Nt.Res, k, Ck.Meet(a2, r2), Nt.Res.wrong{})):
  match k:
    case True{}:
      meet(a, a2, r, r2, e, h)
    case False{}:
      Unit{}

def mark.run(w: Maybe<&2, Bm.Entry>, k: Bool, +a: Nt.Res, +a2: Nt.Res, g: @+w: Ws() -> @+s: Nt.State -> Nt.Res, g2: @+w: Ws() -> @+s: Nt.State -> Nt.Res, e: Mr.Rel(a, a2), h: @+w: Ws() -> @+s: Nt.State -> Mr.Rel(g(w)(s), g2(w)(s))) -> Mr.Rel(Ck.Mark.run(w, k, a, g), Ck.Mark.run(w, k, a2, g2)):
  match w:
    case Some{Bm.Entry{+ws, +s}}:
      mark.ok(k, a, a2, g(ws)(s), g2(ws)(s), e, h(ws)(s))
    case None{}:
      Unit{}

def call.if(k: Bool, +o9: Ck.Rule, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +a: Nt.Res, +a2: Nt.Res, g: @+w: Ws() -> @+s: Nt.State -> Nt.Res, g2: @+w: Ws() -> @+s: Nt.State -> Nt.Res, e: Mr.Rel(a, a2), h: @+w: Ws() -> @+s: Nt.State -> Mr.Rel(g(w)(s), g2(w)(s))) -> Mr.Rel(Ck.Call.if(k, o9, f, ws, s, a, g), Ck.Call.if(k, o9, f, ws, s, a2, g2)):
  match k:
    case True{}:
      mark.run(Bm.Fn.entry(f, ws, s), Ck.Spots.ok(o9, Bm.Fn.writes(f, ws, s)), a, a2, g, g2, e, h)
    case False{}:
      h(ws)(s)

def called(+o9: Ck.Rule, +f: Nat, +p: Nat, +b: Nt.Ins, +ws: Ws(), +s: Nt.State, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs), h: @+w: Ws() -> @+s0: Nt.State -> Mr.Rel(Ck.Ins.run(o9, p, b, w, s0, fs), Ck.Ins.run(o9, p, b, w, s0, gs))) -> Mr.Rel(Called(o9, f, p, b, ws, s, fs), Called(o9, f, p, b, ws, s, gs)):
  call.if(Ck.Marked(o9, Nt.Fn.rt{f}), o9, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, gs), +w => +s0 => Ck.Ins.run(o9, p, b, w, s0, fs), +w => +s0 => Ck.Ins.run(o9, p, b, w, s0, gs), Mr.ins(p, b, ws, s, fs, gs, m), h)

# The code
# --------

# LEMMA ins
def ins(+o9: Ck.Rule, n: Nat, c: Nt.Ins, +ls: Ws(), +s: Nt.State, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs)) -> Mr.Rel(Ck.Ins.run(o9, n, c, ls, s, fs), Ck.Ins.run(o9, n, c, ls, s, gs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      Mr.word(Ck.State.exp(o9, s, e, ls), w => Ck.Ins.run(o9, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Ck.Ins.run(o9, n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => ins(o9, n0, d, Nt.Wds.snoc(ls, w), s, fs, gs, m))
    case +n0 Nt.Ins.if{+o, +x, +y, +h, +e}:
      Mr.test(Ck.State.test(o9, s, o, x, y, ls), u => Ck.Ins.run(o9, n0, h, ls, s, fs), u => Ck.Ins.run(o9, n0, h, ls, s, gs), u => Ck.Ins.run(o9, n0, e, ls, s, fs), u => Ck.Ins.run(o9, n0, e, ls, s, gs), ins(o9, n0, h, ls, s, fs, gs, m), ins(o9, n0, e, ls, s, fs, gs, m))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      Mr.words(Ck.State.exps(o9, s, es, ls), ws => Nt.Res.made(Ck.State.cell(o9, s, t, ws), w => s2 => Ck.Ins.run(o9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Ck.State.cell(o9, s, t, ws), w => s2 => Ck.Ins.run(o9, n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +ws => Mr.made(Ck.State.cell(o9, s, t, ws), w => s2 => Ck.Ins.run(o9, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ck.Ins.run(o9, n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => ins(o9, n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      Mr.adr(Nt.Wd.plus(Ck.State.exp(o9, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(o9, s, e, ls), w => Nt.Res.state(Ck.State.store(o9, s, b, w), s2 => Ck.Ins.run(o9, n0, d, ls, s2, fs))), b => Nt.Res.word(Ck.State.exp(o9, s, e, ls), w => Nt.Res.state(Ck.State.store(o9, s, b, w), s2 => Ck.Ins.run(o9, n0, d, ls, s2, gs))), +b => Mr.word(Ck.State.exp(o9, s, e, ls), w => Nt.Res.state(Ck.State.store(o9, s, b, w), s2 => Ck.Ins.run(o9, n0, d, ls, s2, fs)), w => Nt.Res.state(Ck.State.store(o9, s, b, w), s2 => Ck.Ins.run(o9, n0, d, ls, s2, gs)), +w => Mr.state(Ck.State.store(o9, s, b, w), s2 => Ck.Ins.run(o9, n0, d, ls, s2, fs), s2 => Ck.Ins.run(o9, n0, d, ls, s2, gs), +s2 => ins(o9, n0, d, ls, s2, fs, gs, m))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      Mr.word(Ck.State.exp(o9, s, e, ls), w => Ck.Ins.run(o9, n0, d, ls, Nt.State.set(s, i, w), fs), w => Ck.Ins.run(o9, n0, d, ls, Nt.State.set(s, i, w), gs), +w => ins(o9, n0, d, ls, Nt.State.set(s, i, w), fs, gs, m))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      Mr.place(Nt.Wd.place(Ck.State.exp(o9, s, a, ls), Ck.State.exp(o9, s, x, ls)), p => Nt.Res.byte(Ck.State.exp(o9, s, e, ls), b => Nt.Res.state(Ck.State.put(o9, s, p, b), s2 => Ck.Ins.run(o9, n0, d, ls, s2, fs))), p => Nt.Res.byte(Ck.State.exp(o9, s, e, ls), b => Nt.Res.state(Ck.State.put(o9, s, p, b), s2 => Ck.Ins.run(o9, n0, d, ls, s2, gs))), +p => Mr.byte(Ck.State.exp(o9, s, e, ls), b => Nt.Res.state(Ck.State.put(o9, s, p, b), s2 => Ck.Ins.run(o9, n0, d, ls, s2, fs)), b => Nt.Res.state(Ck.State.put(o9, s, p, b), s2 => Ck.Ins.run(o9, n0, d, ls, s2, gs)), +b => Mr.state(Ck.State.put(o9, s, p, b), s2 => Ck.Ins.run(o9, n0, d, ls, s2, fs), s2 => Ck.Ins.run(o9, n0, d, ls, s2, gs), +s2 => ins(o9, n0, d, ls, s2, fs, gs, m))))
    case +n0 Nt.Ins.grow{+e, +d}:
      Mr.num(Ck.State.exp(o9, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Ck.Ins.run(o9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Ck.Ins.run(o9, n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +k => Mr.made(Nt.State.grow(s, k), w => s2 => Ck.Ins.run(o9, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ck.Ins.run(o9, n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => ins(o9, n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      Mr.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o9, s, e, ls)), w => Ck.Ins.run(o9, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Ck.Ins.run(o9, n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => ins(o9, n0, d, Nt.Wds.snoc(ls, w), s, fs, gs, m))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      Mr.word(Ck.State.exp(o9, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o9, s, a, ls), w), s), s2 => Ck.Ins.run(o9, n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o9, s, a, ls), w), s), s2 => Ck.Ins.run(o9, n0, d, ls, s2, gs)), +w => Mr.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o9, s, a, ls), w), s), s2 => Ck.Ins.run(o9, n0, d, ls, s2, fs), s2 => Ck.Ins.run(o9, n0, d, ls, s2, gs), +s2 => ins(o9, n0, d, ls, s2, fs, gs, m)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      Mr.num(Ck.State.exp(o9, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Ck.Ins.run(o9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Ck.Ins.run(o9, n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +k => Mr.made(Nt.State.flat.grow(s, k), w => s2 => Ck.Ins.run(o9, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ck.Ins.run(o9, n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => ins(o9, n0, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))
    case 0n Nt.Ins.call{_, _, _}:
      {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      Mr.words(Ck.State.exps(o9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Called(o9, f, p, b, ws, s, fs), w => s2 => Ck.Ins.run(o9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Called(o9, f, p, b, ws, s, gs), w => s2 => Ck.Ins.run(o9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs))), +ws => Mr.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), +b => Nt.Res.then(Called(o9, f, p, b, ws, s, fs), w => s2 => Ck.Ins.run(o9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => Nt.Res.then(Called(o9, f, p, b, ws, s, gs), w => s2 => Ck.Ins.run(o9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)), Mr.finds(fs, gs, m, Nt.Fn.rt{f}), +b => Mr.then(Called(o9, f, p, b, ws, s, fs), Called(o9, f, p, b, ws, s, gs), w => s2 => Ck.Ins.run(o9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ck.Ins.run(o9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs), called(o9, f, p, b, ws, s, fs, gs, m, +ws2 => +s0 => ins(o9, p, b, ws2, s0, fs, gs, m)), +w => +s2 => ins(o9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d}:
      Mr.fix(Ck.State.test(o9, s, o, x, y, ls), Ck.State.exp(o9, s, a, ls), w => Ck.Ins.run(o9, 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Ck.Ins.run(o9, 0n, d, Nt.Wds.snoc(ls, w), s, gs), u => Nt.Res.more{}, u => Nt.Res.more{}, +w => ins(o9, 0n, d, Nt.Wds.snoc(ls, w), s, fs, gs, m), {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      Mr.fix(Ck.State.test(o9, s, o, x, y, ls), Ck.State.exp(o9, s, a, ls), w => Ck.Ins.run(o9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Ck.Ins.run(o9, 1n+p, d, Nt.Wds.snoc(ls, w), s, gs), u => Nt.Res.words(Ck.State.exps(o9, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o9, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(o9, p, b, ws, s, fs), w => s2 => Ck.Ins.run(o9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), u => Nt.Res.words(Ck.State.exps(o9, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o9, gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(o9, p, b, ws, s, gs), w => s2 => Ck.Ins.run(o9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)))), +w => ins(o9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, gs, m), Mr.words(Ck.State.exps(o9, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o9, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(o9, p, b, ws, s, fs), w => s2 => Ck.Ins.run(o9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o9, gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(o9, p, b, ws, s, gs), w => s2 => Ck.Ins.run(o9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs))), +ws => Mr.code(Ck.Plain.find(o9, fs, Nt.Fn.rt{f}), Ck.Plain.find(o9, gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws), b => Nt.Res.need(Ck.Ins.run(o9, p, b, ws, s, fs), w => s2 => Ck.Ins.run(o9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.need(Ck.Ins.run(o9, p, b, ws, s, gs), w => s2 => Ck.Ins.run(o9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)), finds(o9, fs, gs, m, Nt.Fn.rt{f}), +b => Mr.need(Ck.Ins.run(o9, p, b, ws, s, fs), Ck.Ins.run(o9, p, b, ws, s, gs), w => s2 => Ck.Ins.run(o9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Ck.Ins.run(o9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs), ins(o9, p, b, ws, s, fs, gs, m), +w => +s2 => ins(o9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, gs, m)))))
    case 0n Nt.Ins.jump{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      Mr.words(Ck.State.exps(o9, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o9, fs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(o9, p, b, ws, s, fs)), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o9, gs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(o9, p, b, ws, s, gs)), +ws => Mr.code(Ck.Plain.find(o9, fs, f), Ck.Plain.find(o9, gs, f), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(o9, p, b, ws, s, fs), b => Ck.Ins.run(o9, p, b, ws, s, gs), finds(o9, fs, gs, m, f), +b => ins(o9, p, b, ws, s, fs, gs, m)))
    case 0n Nt.Ins.goto{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      Mr.words(Ck.State.exps(o9, s, es, ls), ws => Nt.Res.word(Ck.State.exp(o9, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(o9, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(o9, p, b, ws, s, fs))), ws => Nt.Res.word(Ck.State.exp(o9, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(o9, gs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(o9, p, b, ws, s, gs))), +ws => Mr.word(Ck.State.exp(o9, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(o9, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(o9, p, b, ws, s, fs)), x => Nt.Res.goto(Ck.Plain.named(o9, gs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(o9, p, b, ws, s, gs)), +x => Mr.goto(Ck.Plain.named(o9, fs, Nt.Wd.fn(x)), Ck.Plain.named(o9, gs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(o9, p, b, ws, s, fs), b => Ck.Ins.run(o9, p, b, ws, s, gs), named(o9, Nt.Wd.fn(x), fs, gs, m), +b => ins(o9, p, b, ws, s, fs, gs, m))))
    case 0n Nt.Ins.ret{+e}:
      Mr.word(Ck.State.exp(o9, s, e, ls), w => Nt.Res.ret{w, s}, w => Nt.Res.ret{w, s}, +w => {==})
    case 1n+_ Nt.Ins.ret{+e}:
      Mr.word(Ck.State.exp(o9, s, e, ls), w => Nt.Res.ret{w, s}, w => Nt.Res.ret{w, s}, +w => {==})
    case 0n Nt.Ins.trap{}:
      {==}
    case 1n+_ Nt.Ins.trap{}:
      {==}
