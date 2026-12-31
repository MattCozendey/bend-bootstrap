# collector: N code with no steps
# ===============================
#
# Code whose ways all end in a jump needs one step for it. So with none it comes to more{}, where Does of gc_does.bend says what it does with
# some.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ./gc_spec.bend as Sp
import ./gc_does.bend as Do
import ./gc_heap.bend as Hp

# each way through c ends in a jump
def Ins.goes(c: Nt.Ins) -> Bool:
  match c:
    case Nt.Ins.let{_, d}: Ins.goes(d)
    case Nt.Ins.if{_, _, _, h, m}: Ins.goes(h) && Ins.goes(m)
    case Nt.Ins.cell{_, _, d}: Ins.goes(d)
    case Nt.Ins.call{_, _, d}: Ins.goes(d)
    case Nt.Ins.fix{_, _, _, _, _, _, d}: Ins.goes(d)
    case Nt.Ins.store{_, _, _, d}: Ins.goes(d)
    case Nt.Ins.set{_, _, d}: Ins.goes(d)
    case Nt.Ins.put{_, _, _, d}: Ins.goes(d)
    case Nt.Ins.grow{_, d}: Ins.goes(d)
    case Nt.Ins.jump{_, _}: True{}
    case Nt.Ins.goto{_, _}: True{}
    case Nt.Ins.ret{_}: False{}
    case Nt.Ins.trap{}: False{}
    case Nt.Ins.flat_get{_, d}: Ins.goes(d)
    case Nt.Ins.flat_set{_, _, d}: Ins.goes(d)
    case Nt.Ins.flat_grow{_, d}: Ins.goes(d)

# LEMMA
def zero(c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, go: {Ins.goes(c) == True{} : Bool}, h: Do.Does(c, q, ls, s, fs, r)) -> {Nt.Ins.run(0n, c, ls, s, fs) == Nt.Res.more{} : Nt.Res}:
  match c go h:
    case Nt.Ins.let{+e, +d} go Tuple{+w, Tuple{g, k}}:
      Do.word.to(Nt.State.exp(s, e, ls), w, w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), Nt.Res.more{}, g, zero(d, q, Nt.Wds.snoc(ls, w), s, fs, r, go, k))
    case Nt.Ins.if{+o, +x, +y, +a, +b} go Inl{Tuple{g, k}}:
      Do.if.to(Nt.State.test(s, o, x, y, ls), True{}, u => Nt.Ins.run(0n, a, ls, s, fs), u => Nt.Ins.run(0n, b, ls, s, fs), Nt.Res.more{}, g, zero(a, q, ls, s, fs, r, K.and.l(Ins.goes(a), Ins.goes(b), go), k))
    case Nt.Ins.if{+o, +x, +y, +a, +b} go Inr{Tuple{g, k}}:
      Do.if.to(Nt.State.test(s, o, x, y, ls), False{}, u => Nt.Ins.run(0n, a, ls, s, fs), u => Nt.Ins.run(0n, b, ls, s, fs), Nt.Res.more{}, g, zero(b, q, ls, s, fs, r, K.and.r(Ins.goes(a), Ins.goes(b), go), k))
    case Nt.Ins.cell{+t, +es, +d} go Tuple{+ws, Tuple{+w, Tuple{+u, Tuple{g1, Tuple{g2, k}}}}}:
      Do.words.to(Nt.State.exps(s, es, ls), ws, ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs)), Nt.Res.more{}, g1,
        Do.made.to(Nt.State.cell(s, t, ws), w, u, w => s2 => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs), Nt.Res.more{}, g2, zero(d, q, Nt.Wds.snoc(ls, w), u, fs, r, go, k)))
    case Nt.Ins.store{+a, +i, +e, +d} go Tuple{+b, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, Tuple{g3, k}}}}}}:
      Do.adr.to(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b, b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(0n, d, ls, s2, fs))), Nt.Res.more{}, g1,
        Do.word.to(Nt.State.exp(s, e, ls), w, w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(0n, d, ls, s2, fs)), Nt.Res.more{}, g2,
          Do.state.to(Nt.State.store(s, b, w), t, s2 => Nt.Ins.run(0n, d, ls, s2, fs), Nt.Res.more{}, g3, zero(d, q, ls, t, fs, r, go, k))))
    case Nt.Ins.set{+i, +e, +d} go Tuple{+w, Tuple{g, k}}:
      Do.word.to(Nt.State.exp(s, e, ls), w, w => Nt.Ins.run(0n, d, ls, Nt.State.set(s, i, w), fs), Nt.Res.more{}, g, zero(d, q, ls, Nt.State.set(s, i, w), fs, r, go, k))
    case Nt.Ins.put{+a, +x, +e, +d} go Tuple{+p, Tuple{+b, Tuple{+t, Tuple{g1, Tuple{g2, Tuple{g3, k}}}}}}:
      Do.place.to(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), p, p => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, p, b), s2 => Nt.Ins.run(0n, d, ls, s2, fs))), Nt.Res.more{}, g1,
        Do.byte.to(Nt.State.exp(s, e, ls), b, b => Nt.Res.state(Nt.State.put(s, p, b), s2 => Nt.Ins.run(0n, d, ls, s2, fs)), Nt.Res.more{}, g2,
          Do.state.to(Nt.State.put(s, p, b), t, s2 => Nt.Ins.run(0n, d, ls, s2, fs), Nt.Res.more{}, g3, zero(d, q, ls, t, fs, r, go, k))))
    case Nt.Ins.grow{+e, +d} go Tuple{+n, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, k}}}}}:
      Do.num.to(Nt.State.exp(s, e, ls), n, n => Nt.Res.made(Nt.State.grow(s, n), w => s2 => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs)), Nt.Res.more{}, g1,
        Do.made.to(Nt.State.grow(s, n), w, t, w => s2 => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs), Nt.Res.more{}, g2, zero(d, q, Nt.Wds.snoc(ls, w), t, fs, r, go, k)))
    case Nt.Ins.call{+u, +es, +d} go _:
      {==}
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d} go Inl{Tuple{+w, Tuple{g1, Tuple{g2, k}}}}:
      Do.fix.to(Nt.State.test(s, o, x, y, ls), True{}, Nt.State.exp(s, a, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), v => Nt.Res.more{}, Nt.Res.more{}, g1,
        Do.word.to(Nt.State.exp(s, a, ls), w, w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), Nt.Res.more{}, g2, zero(d, q, Nt.Wds.snoc(ls, w), s, fs, r, go, k)))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d} go Inr{Tuple{+ws, Tuple{+w, Tuple{+t, Tuple{g1, _}}}}}:
      Do.fix.to(Nt.State.test(s, o, x, y, ls), False{}, Nt.State.exp(s, a, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), v => Nt.Res.more{}, Nt.Res.more{}, g1, {==})
    case Nt.Ins.jump{+f, +es} go _:
      {==}
    case Nt.Ins.goto{+i, +es} go _:
      {==}
    case Nt.Ins.ret{+e} go _:
      K.ft({Nt.Ins.run(0n, Nt.Ins.ret{e}, ls, s, fs) == Nt.Res.more{} : Nt.Res}, Equal.sym(Bool, False{}, True{}, go))
    case Nt.Ins.trap{} go _:
      K.ft({Nt.Ins.run(0n, Nt.Ins.trap{}, ls, s, fs) == Nt.Res.more{} : Nt.Res}, Equal.sym(Bool, False{}, True{}, go))
    case Nt.Ins.flat_get{+e, +d} go Tuple{+w, Tuple{g, k}}:
      Do.word.to(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w, w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), Nt.Res.more{}, g, zero(d, q, Nt.Wds.snoc(ls, w), s, fs, r, go, k))
    case Nt.Ins.flat_set{+a, +e, +d} go Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, k}}}}:
      Do.word.to(Nt.State.exp(s, e, ls), w, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(0n, d, ls, s2, fs)), Nt.Res.more{}, g1,
        Do.state.to(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), t, s2 => Nt.Ins.run(0n, d, ls, s2, fs), Nt.Res.more{}, g2, zero(d, q, ls, t, fs, r, go, k)))
    case Nt.Ins.flat_grow{+e, +d} go Tuple{+n, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, k}}}}}:
      Do.num.to(Nt.State.exp(s, e, ls), n, n => Nt.Res.made(Nt.State.flat.grow(s, n), w => s2 => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs)), Nt.Res.more{}, g1,
        Do.made.to(Nt.State.flat.grow(s, n), w, t, w => s2 => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs), Nt.Res.more{}, g2, zero(d, q, Nt.Wds.snoc(ls, w), t, fs, r, go, k)))

# LEMMA: so does a function
def fun(d: Nt.Fun, +q: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, find: {Nt.Fun.find(fs, Do.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>},
  len: {Nat.is_eq(Do.Fun.takes(d), Nv.Wds.length(ws)) == True{} : Bool}, go: {Ins.goes(Do.Fun.body(d)) == True{} : Bool}, h: Do.Does(Do.Fun.body(d), q, ws, s, fs, r)) -> {Sp.Fn.run(0n, Do.Fun.name(d), ws, s, fs) == Nt.Res.more{} : Nt.Res}:
  match d:
    case Nt.Fun{+f, +n, +c}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n, c}}, find) : {Nt.Res.code(Nt.Fun.code(_, Nv.Wds.length(ws)), c => Nt.Ins.run(0n, c, ws, s, fs)) == Nt.Res.more{} : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n, Nv.Wds.length(ws)), True{}, len) : {Nt.Res.code(Nt.Fun.code.if(_, c), c => Nt.Ins.run(0n, c, ws, s, fs)) == Nt.Res.more{} : Nt.Res}
      zero(c, q, ws, s, fs, r, go, h)

# A run that is too short
# -----------------------

# the code c with p steps comes to a jump with none, or to a call that needs more than there are. The words and tests are given as in Does
def Dies(c: Nt.Ins, p: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  match c p:
    case Nt.Ins.let{+e, +d} p:
      Hp.Ex(Nt.Wd, w => Sp.And({Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, Dies(d, p, Nt.Wds.snoc(ls, w), s, fs)))
    case Nt.Ins.if{+o, +x, +y, +h, +m} +p:
      Sp.Alt(Sp.And({Nt.State.test(s, o, x, y, ls) == Some{True{}} : Maybe<&2, Bool>}, Dies(h, p, ls, s, fs)), Sp.And({Nt.State.test(s, o, x, y, ls) == Some{False{}} : Maybe<&2, Bool>}, Dies(m, p, ls, s, fs)))
    case Nt.Ins.cell{+t, +es, +d} p:
      Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => Sp.And({Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, Sp.And({Nt.State.cell(s, t, ws) == Nt.Made{w, u} : Nt.Made}, Dies(d, p, Nt.Wds.snoc(ls, w), u, fs))))))
    case Nt.Ins.store{+a, +i, +e, +d} p:
      Hp.Ex(Nat, b => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Sp.And({Nt.Wd.plus(Nt.State.exp(s, a, ls), i) == Some{b} : Maybe<&2, Nat>}, Sp.And({Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, Sp.And({Nt.State.store(s, b, w) == Some{t} : Maybe<&2, Nt.State>}, Dies(d, p, ls, t, fs)))))))
    case Nt.Ins.set{+i, +e, +d} p:
      Hp.Ex(Nt.Wd, w => Sp.And({Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, Dies(d, p, ls, Nt.State.set(s, i, w), fs)))
    case Nt.Ins.call{+u, +es, _} p:
      match p:
        case 0n: Unit
        case 1n+(+q): Hp.Ex(List<&2, Nt.Wd>, ws => Sp.And({Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, {Sp.Fn.run(q, Nt.Fn.rt{u}, ws, s, fs) == Nt.Res.more{} : Nt.Res}))
    case Nt.Ins.jump{_, _} p: {p == 0n : Nat}
    case Nt.Ins.goto{_, _} p: {p == 0n : Nat}
    case Nt.Ins.fix{_, _, _, _, _, _, _} _: Empty
    case Nt.Ins.put{_, _, _, _} _: Empty
    case Nt.Ins.grow{_, _} _: Empty
    case Nt.Ins.ret{_} _: Empty
    case Nt.Ins.trap{} _: Empty
    case Nt.Ins.flat_get{_, _} _: Empty
    case Nt.Ins.flat_set{_, _, _} _: Empty
    case Nt.Ins.flat_grow{_, _} _: Empty

def code.more(m: Maybe<&2, Nt.Ins>, -g: Nt.Ins -> Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, e: {Nt.Res.code(m, g) == Nt.Res.more{} : Nt.Res}) -> {Nt.Res.code(m, b => Nt.Res.then(g(b), f)) == Nt.Res.more{} : Nt.Res}:
  match m:
    case Some{+c}: (%Equal.sym(Nt.Res, g(c), Nt.Res.more{}, e) : {Nt.Res.then(_, f) == Nt.Res.more{} : Nt.Res}; {==})
    case None{}: e

# LEMMA
def dies(c: Nt.Ins, p: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Dies(c, p, ls, s, fs)) -> {Nt.Ins.run(p, c, ls, s, fs) == Nt.Res.more{} : Nt.Res}:
  match c p h:
    case Nt.Ins.let{+e, +d} 0n Tuple{+w, Tuple{g, k}}:
      Do.word.to(Nt.State.exp(s, e, ls), w, w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), Nt.Res.more{}, g, dies(d, 0n, Nt.Wds.snoc(ls, w), s, fs, k))
    case Nt.Ins.let{+e, +d} 1n+(+q) Tuple{+w, Tuple{g, k}}:
      Do.word.to(Nt.State.exp(s, e, ls), w, w => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s, fs), Nt.Res.more{}, g, dies(d, 1n+q, Nt.Wds.snoc(ls, w), s, fs, k))
    case Nt.Ins.if{+o, +x, +y, +a, +b} 0n Inl{Tuple{g, k}}:
      Do.if.to(Nt.State.test(s, o, x, y, ls), True{}, u => Nt.Ins.run(0n, a, ls, s, fs), u => Nt.Ins.run(0n, b, ls, s, fs), Nt.Res.more{}, g, dies(a, 0n, ls, s, fs, k))
    case Nt.Ins.if{+o, +x, +y, +a, +b} 1n+(+q) Inl{Tuple{g, k}}:
      Do.if.to(Nt.State.test(s, o, x, y, ls), True{}, u => Nt.Ins.run(1n+q, a, ls, s, fs), u => Nt.Ins.run(1n+q, b, ls, s, fs), Nt.Res.more{}, g, dies(a, 1n+q, ls, s, fs, k))
    case Nt.Ins.if{+o, +x, +y, +a, +b} 0n Inr{Tuple{g, k}}:
      Do.if.to(Nt.State.test(s, o, x, y, ls), False{}, u => Nt.Ins.run(0n, a, ls, s, fs), u => Nt.Ins.run(0n, b, ls, s, fs), Nt.Res.more{}, g, dies(b, 0n, ls, s, fs, k))
    case Nt.Ins.if{+o, +x, +y, +a, +b} 1n+(+q) Inr{Tuple{g, k}}:
      Do.if.to(Nt.State.test(s, o, x, y, ls), False{}, u => Nt.Ins.run(1n+q, a, ls, s, fs), u => Nt.Ins.run(1n+q, b, ls, s, fs), Nt.Res.more{}, g, dies(b, 1n+q, ls, s, fs, k))
    case Nt.Ins.cell{+t, +es, +d} 0n Tuple{+ws, Tuple{+w, Tuple{+u, Tuple{g1, Tuple{g2, k}}}}}:
      Do.words.to(Nt.State.exps(s, es, ls), ws, ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs)), Nt.Res.more{}, g1,
        Do.made.to(Nt.State.cell(s, t, ws), w, u, w => s2 => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs), Nt.Res.more{}, g2, dies(d, 0n, Nt.Wds.snoc(ls, w), u, fs, k)))
    case Nt.Ins.cell{+t, +es, +d} 1n+(+q) Tuple{+ws, Tuple{+w, Tuple{+u, Tuple{g1, Tuple{g2, k}}}}}:
      Do.words.to(Nt.State.exps(s, es, ls), ws, ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs)), Nt.Res.more{}, g1,
        Do.made.to(Nt.State.cell(s, t, ws), w, u, w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), Nt.Res.more{}, g2, dies(d, 1n+q, Nt.Wds.snoc(ls, w), u, fs, k)))
    case Nt.Ins.store{+a, +i, +e, +d} 0n Tuple{+b, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, Tuple{g3, k}}}}}}:
      Do.adr.to(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b, b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(0n, d, ls, s2, fs))), Nt.Res.more{}, g1,
        Do.word.to(Nt.State.exp(s, e, ls), w, w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(0n, d, ls, s2, fs)), Nt.Res.more{}, g2,
          Do.state.to(Nt.State.store(s, b, w), t, s2 => Nt.Ins.run(0n, d, ls, s2, fs), Nt.Res.more{}, g3, dies(d, 0n, ls, t, fs, k))))
    case Nt.Ins.store{+a, +i, +e, +d} 1n+(+q) Tuple{+b, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, Tuple{g3, k}}}}}}:
      Do.adr.to(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b, b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(1n+q, d, ls, s2, fs))), Nt.Res.more{}, g1,
        Do.word.to(Nt.State.exp(s, e, ls), w, w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(1n+q, d, ls, s2, fs)), Nt.Res.more{}, g2,
          Do.state.to(Nt.State.store(s, b, w), t, s2 => Nt.Ins.run(1n+q, d, ls, s2, fs), Nt.Res.more{}, g3, dies(d, 1n+q, ls, t, fs, k))))
    case Nt.Ins.set{+i, +e, +d} 0n Tuple{+w, Tuple{g, k}}:
      Do.word.to(Nt.State.exp(s, e, ls), w, w => Nt.Ins.run(0n, d, ls, Nt.State.set(s, i, w), fs), Nt.Res.more{}, g, dies(d, 0n, ls, Nt.State.set(s, i, w), fs, k))
    case Nt.Ins.set{+i, +e, +d} 1n+(+q) Tuple{+w, Tuple{g, k}}:
      Do.word.to(Nt.State.exp(s, e, ls), w, w => Nt.Ins.run(1n+q, d, ls, Nt.State.set(s, i, w), fs), Nt.Res.more{}, g, dies(d, 1n+q, ls, Nt.State.set(s, i, w), fs, k))
    case Nt.Ins.call{+u, +es, +d} 0n _: {==}
    case Nt.Ins.call{+u, +es, +d} 1n+(+q) Tuple{+ws, Tuple{g, k}}:
      Do.words.to(Nt.State.exps(s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Res.then(Nt.Ins.run(q, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs))), Nt.Res.more{}, g,
        code.more(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Ins.run(q, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), k))
    case Nt.Ins.jump{+f, +es} 0n _: {==}
    case Nt.Ins.jump{+f, +es} 1n+(+q) k: K.ft({Nt.Ins.run(1n+q, Nt.Ins.jump{f, es}, ls, s, fs) == Nt.Res.more{} : Nt.Res}, Equal.cong(Nat, Bool, x => Nat.is_lt(0n, x), 1n+q, 0n, k))
    case Nt.Ins.goto{+i, +es} 0n _: {==}
    case Nt.Ins.goto{+i, +es} 1n+(+q) k: K.ft({Nt.Ins.run(1n+q, Nt.Ins.goto{i, es}, ls, s, fs) == Nt.Res.more{} : Nt.Res}, Equal.cong(Nat, Bool, x => Nat.is_lt(0n, x), 1n+q, 0n, k))
    case Nt.Ins.fix{+a1, +a2, +a3, +a4, +a5, +a6, +a7} +p k: Empty.absurd({Nt.Ins.run(p, Nt.Ins.fix{a1, a2, a3, a4, a5, a6, a7}, ls, s, fs) == Nt.Res.more{} : Nt.Res}, k)
    case Nt.Ins.put{+a1, +a2, +a3, +a4} +p k: Empty.absurd({Nt.Ins.run(p, Nt.Ins.put{a1, a2, a3, a4}, ls, s, fs) == Nt.Res.more{} : Nt.Res}, k)
    case Nt.Ins.grow{+a1, +a2} +p k: Empty.absurd({Nt.Ins.run(p, Nt.Ins.grow{a1, a2}, ls, s, fs) == Nt.Res.more{} : Nt.Res}, k)
    case Nt.Ins.ret{+a1} +p k: Empty.absurd({Nt.Ins.run(p, Nt.Ins.ret{a1}, ls, s, fs) == Nt.Res.more{} : Nt.Res}, k)
    case Nt.Ins.trap{} +p k: Empty.absurd({Nt.Ins.run(p, Nt.Ins.trap{}, ls, s, fs) == Nt.Res.more{} : Nt.Res}, k)
    case Nt.Ins.flat_get{+a1, +a2} +p k: Empty.absurd({Nt.Ins.run(p, Nt.Ins.flat_get{a1, a2}, ls, s, fs) == Nt.Res.more{} : Nt.Res}, k)
    case Nt.Ins.flat_set{+a1, +a2, +a3} +p k: Empty.absurd({Nt.Ins.run(p, Nt.Ins.flat_set{a1, a2, a3}, ls, s, fs) == Nt.Res.more{} : Nt.Res}, k)
    case Nt.Ins.flat_grow{+a1, +a2} +p k: Empty.absurd({Nt.Ins.run(p, Nt.Ins.flat_grow{a1, a2}, ls, s, fs) == Nt.Res.more{} : Nt.Res}, k)

# LEMMA: and a function
def fun.dies(d: Nt.Fun, +p: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, find: {Nt.Fun.find(fs, Do.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>}, len: {Nat.is_eq(Do.Fun.takes(d), Nv.Wds.length(ws)) == True{} : Bool}, h: Dies(Do.Fun.body(d), p, ws, s, fs)) ->
  {Sp.Fn.run(p, Do.Fun.name(d), ws, s, fs) == Nt.Res.more{} : Nt.Res}:
  match d:
    case Nt.Fun{+f, +n, +c}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n, c}}, find) : {Nt.Res.code(Nt.Fun.code(_, Nv.Wds.length(ws)), c => Nt.Ins.run(p, c, ws, s, fs)) == Nt.Res.more{} : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n, Nv.Wds.length(ws)), True{}, len) : {Nt.Res.code(Nt.Fun.code.if(_, c), c => Nt.Ins.run(p, c, ws, s, fs)) == Nt.Res.more{} : Nt.Res}
      dies(c, p, ws, s, fs, h)

# code of words, tests, cells and jumps only
def Ins.plain(c: Nt.Ins) -> Bool:
  match c:
    case Nt.Ins.let{_, d}: Ins.plain(d)
    case Nt.Ins.if{_, _, _, h, m}: Ins.plain(h) && Ins.plain(m)
    case Nt.Ins.cell{_, _, d}: Ins.plain(d)
    case Nt.Ins.store{_, _, _, d}: Ins.plain(d)
    case Nt.Ins.set{_, _, d}: Ins.plain(d)
    case Nt.Ins.call{_, _, _}: True{}
    case Nt.Ins.jump{_, _}: True{}
    case Nt.Ins.goto{_, _}: True{}
    case Nt.Ins.fix{_, _, _, _, _, _, _}: False{}
    case Nt.Ins.put{_, _, _, _}: False{}
    case Nt.Ins.grow{_, _}: False{}
    case Nt.Ins.ret{_}: False{}
    case Nt.Ins.trap{}: False{}
    case Nt.Ins.flat_get{_, _}: False{}
    case Nt.Ins.flat_set{_, _, _}: False{}
    case Nt.Ins.flat_grow{_, _}: False{}

# LEMMA: what Does says with some steps, Dies says with none
def none.dies(c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, go: {Ins.plain(c) == True{} : Bool}, h: Do.Does(c, q, ls, s, fs, r)) -> Dies(c, 0n, ls, s, fs):
  match c go h:
    case Nt.Ins.let{+e, +d} go Tuple{+w, Tuple{g, k}}: (w, (g, none.dies(d, q, Nt.Wds.snoc(ls, w), s, fs, r, go, k)))
    case Nt.Ins.if{+o, +x, +y, +a, +b} go Inl{Tuple{g, k}}: Inl{(g, none.dies(a, q, ls, s, fs, r, K.and.l(Ins.plain(a), Ins.plain(b), go), k))}
    case Nt.Ins.if{+o, +x, +y, +a, +b} go Inr{Tuple{g, k}}: Inr{(g, none.dies(b, q, ls, s, fs, r, K.and.r(Ins.plain(a), Ins.plain(b), go), k))}
    case Nt.Ins.cell{+t, +es, +d} go Tuple{+ws, Tuple{+w, Tuple{+u, Tuple{g1, Tuple{g2, k}}}}}: (ws, (w, (u, (g1, (g2, none.dies(d, q, Nt.Wds.snoc(ls, w), u, fs, r, go, k))))))
    case Nt.Ins.store{+a, +i, +e, +d} go Tuple{+b, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, Tuple{g3, k}}}}}}: (b, (w, (t, (g1, (g2, (g3, none.dies(d, q, ls, t, fs, r, go, k)))))))
    case Nt.Ins.set{+i, +e, +d} go Tuple{+w, Tuple{g, k}}: (w, (g, none.dies(d, q, ls, Nt.State.set(s, i, w), fs, r, go, k)))
    case Nt.Ins.call{+u, +es, +d} go _: Unit{}
    case Nt.Ins.jump{+f, +es} go _: {==}
    case Nt.Ins.goto{+i, +es} go _: {==}
    case Nt.Ins.fix{+a1, +a2, +a3, +a4, +a5, +a6, +a7} go _: K.ft(Empty, Equal.sym(Bool, False{}, True{}, go))
    case Nt.Ins.put{+a1, +a2, +a3, +a4} go _: K.ft(Empty, Equal.sym(Bool, False{}, True{}, go))
    case Nt.Ins.grow{+a1, +a2} go _: K.ft(Empty, Equal.sym(Bool, False{}, True{}, go))
    case Nt.Ins.ret{+a1} go _: K.ft(Empty, Equal.sym(Bool, False{}, True{}, go))
    case Nt.Ins.trap{} go _: K.ft(Empty, Equal.sym(Bool, False{}, True{}, go))
    case Nt.Ins.flat_get{+a1, +a2} go _: K.ft(Empty, Equal.sym(Bool, False{}, True{}, go))
    case Nt.Ins.flat_set{+a1, +a2, +a3} go _: K.ft(Empty, Equal.sym(Bool, False{}, True{}, go))
    case Nt.Ins.flat_grow{+a1, +a2} go _: K.ft(Empty, Equal.sym(Bool, False{}, True{}, go))
