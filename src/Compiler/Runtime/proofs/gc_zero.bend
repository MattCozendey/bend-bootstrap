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
