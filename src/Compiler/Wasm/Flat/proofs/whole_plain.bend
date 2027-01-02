# The size of the plain code in a module, for a book that our solver found
# ========================================================================

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/kit.bend as K
import ../../../Names/impl.bend as Nm
import ../../../Code/impl.bend as Cd
import ../../../Naive/impl.bend as Nv
import ../../../../Shared/proofs/lin.bend as L
import ../../../Native/impl.bend as Nt
import ../../../Face/impl.bend as Fc
import ../../../Flat/impl.bend as Fa
import ../../../Flat/proofs/plain.bend as Pl
import ../../../Flat/proofs/names.bend as Na
import ../../../Flat/proofs/bytes.bend as By
import ./bytes_spec.bend as Bs
import ../../../Flat/proofs/slim.bend as Sm
import ./bare_once.bend as Bo
import ../../../Flat/proofs/few_names.bend as Fn
import ../../../Flat/proofs/few_select.bend as Fs2
import ../../../Flat/proofs/few_flat.bend as Ff
import ../../../Flat/proofs/few_code.bend as Fc2
import ../../../Flat/proofs/few_defs.bend as Fd
import ../../../Flat/proofs/few_naive.bend as Fr
import ../../../Flat/proofs/few_terms.bend as Ft
import ../../../Flat/proofs/few_sums.bend as Fm
import ./few.bend as Fe
import ../../../Flat/proofs/weight_place.bend as Pc
import ../../../Flat/proofs/weight_spec.bend as Ws
import ../../../Flat/proofs/weight_term.bend as Te
import ./weight_def.bend as Wd
import ./weight_spec.bend as prw
import ../../../Flat/proofs/whole_plain.bend as Who
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../Flat/proofs/terms.bend as Te2

def few.fun.whole(-g: Nat, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: Fn.Key(), +v: Bk.Term, +ds: List<&2, Bool>, +n: Nat, ha: K.Yes(Nat.is_le(List.length(&2, Bool, ds), 1n+Fm.Arms(v))), +hn: K.Yes(Nat.is_le(21n+Fm.Size(v), n))) ->
  K.Yes(Pl.Weight.is_few(Fe.Sides(ns, nt, ds, Cd.Def.whole(Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v))), n)):
  +d = Nv.Term.is_dead_fun(v)
  +c = Fe.Body(sg, k, v, [Nv.Pend.arg{False{}}])
  +cw = Cd.Code.whole(c)
  +w = {Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.loc{0n}, Cd.Atom.loc{0n}], cw} : Cd.Code}
  +t1: Cd.Def = Cd.Def.fun{k, d, w}
  +t2 = Fa.Def.tree(nt, t1)
  +f = Ff.Code.funs(c)
  +a = List.length(&2, Bool, ds)
  +l = Sd.Names.len(Fm.Term.names(v, Nil{}))
  +b = Fe.body(sg, k, v, [Nv.Pend.arg{False{}}])
  +oc = Who.code.only.whole(c, Fe.Names(v), K.p2.fst(Ff.Code.only(c, Fe.Names(v)), K.Yes(Nat.is_le(1n+Nat.add(f, f), 2n+Ft.Cap(v))), b))
  +tr = {(%Who.code.funs.whole(c) : Fc2.Few(t2, Fe.Names(v), 4n+_); Fd.tree(nt, k, d, w, Fe.Names(v), Fe.names.quans(v), oc)) : Fc2.Few(t2, Fe.Names(v), 4n+f)}
  Fe.sum(Fe.Of(Fa.Def.call(ns, ds, t1)), Fe.Of(Fa.Def.value(ds, t1)), Fe.Of(t2), n, 1n, a, 4n+f, 2n, 2n, 2n+l,
    Fe.obj(Fa.Def.call(ns, ds, t1), Fe.Quans(), 1n, Fd.call(ns, ds, k, d, w, Fe.Quans(), Fd.quans(ds, Fe.Quans(), ({==}, {==})))),
    Fe.obj(Fa.Def.value(ds, t1), Fe.Quans(), a, Fe.value(ds, k, d, w)),
    Fe.obj(t2, Fe.Names(v), 4n+f, tr),
    Fe.fun.funs(a, f, Ft.Cap(v), Fm.Arms(v), Fm.Size(v), n, ha, Fr.good.le(c, Fe.Names(v), 2n+Ft.Cap(v), b), Fm.cap(v), hn),
    Fe.fun.labs(l, Fm.Size(v), n, Fm.room(v, Nil{}), hn))

def run.only.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: Fn.Key(), +v: Bk.Term) ->
  Fc2.Few(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, Cd.Code.whole(Wd.Def.run(sg, k, v))}), Fe.Names(v), 1n+Ff.Code.funs(Fe.Body(sg, k, v, Nil{}))):
  +c = Fe.Body(sg, k, v, Nil{})
  +t1: Cd.Code = Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Cd.Code.whole(c)}
  +f = Ff.Code.funs(c)
  +oc = Who.code.only.whole(c, Fe.Names(v), K.p2.fst(Ff.Code.only(c, Fe.Names(v)), K.Yes(Nat.is_le(1n+Nat.add(f, f), Ft.Cap(v))), Fe.body(sg, k, v, Nil{})))
  %Who.code.funs.whole(c) : Fc2.Few(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, t1}), Fe.Names(v), 1n+_)
  Fd.run(ns, k, t1, Fe.Names(v), oc)

def few.any(fd: Bool, takes: Bool, a: Maybe<&2, Nat>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: Fn.Key(), +v: Bk.Term, +n: Nat, +hn: K.Yes(Nat.is_le(21n+Fm.Size(v), n))) ->
  K.Yes(Pl.Weight.is_few(Fe.Sides(ns, nt, Fc.Def.args(takes, v), Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(takes, a), sg, k, v))), n)):
  match fd:
    case False{}:
      Fe.any(takes, a, sg, ns, nt, k, v, n, hn)
    case True{}:
      match takes a:
        case True{} Some{1n+(+m)}:
          few.fun.whole(Nat.min(1n+m, Nv.Sig.limit()), sg, ns, nt, k, v, Fc.Def.args(takes, v), n, Fm.args(takes, v), hn)
        case True{} Some{0n}:
          few.fun.whole(1n, sg, ns, nt, k, v, Fc.Def.args(takes, v), n, Fm.args(takes, v), hn)
        case True{} None{}:
          few.fun.whole(1n, sg, ns, nt, k, v, Fc.Def.args(takes, v), n, Fm.args(takes, v), hn)
        case False{} _:
          +c = Fe.Body(sg, k, v, Nil{})
          +w = Cd.Code.whole(Wd.Def.run(sg, k, v))
          +t1 = Fa.Def.call(ns, Nil{}, Cd.Def.run{k, w})
          +f = Ff.Code.funs(c)
          +l = Sd.Names.len(Fm.Term.names(v, Nil{}))
          +b = Fe.body(sg, k, v, Nil{})
          Fe.sum(Fe.Of(t1), Fe.Of(Nil{}), Fe.Of(Nil{}), n, 1n+f, 0n, 0n, 2n+l, 0n, 0n, Fe.obj(t1, Fe.Names(v), 1n+f, run.only.whole(sg, ns, k, v)), ({==}, {==}), ({==}, {==}), Fe.run.funs(f, Ft.Cap(v), Fm.Arms(v), Fm.Size(v), n, Fr.good.le(c, Fe.Names(v), Ft.Cap(v), b), Fm.cap(v), hn), Fe.run.labs(l, Fm.Size(v), n, Fm.room(v, Nil{}), hn))

def Total(+fd: Bool, +takes: Bool, n: Maybe<&2, Nat>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Nat:
  +ds = Fc.Def.args(takes, v)
  +d = Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(takes, n), sg, k, v))
  Nat.add(Wd.Load(Fa.Def.call(ns, ds, d)), Nat.add(Wd.Load(Fa.Def.value(ds, d)), Wd.Load(Fa.Def.tree(nt, d))))

def tree.le.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term, +dead: Bool) ->
  K.Yes(Nat.is_le(Wd.Load(Fa.Def.tree(ns, Cd.Def.fun{k, dead, Cd.Code.whole(Wd.Def.fun(sg, k, v))})), Nat.add(By.Main.cost(Wd.Def.fun(sg, k, v), Wd.Two(), 2n), 312n))):
  +t3 = Ws.Fixed.blocks(k)
  +c0 = Wd.Def.fun(sg, k, v)
  +cw = Cd.Code.whole(c0)
  +t2 = Fa.Def.tree(ns, Cd.Def.fun{k, dead, cw})
  +t1 = Fa.Flat.blocks(Fa.Code.flat(cw, Fa.Place{Te2.def.tree2(k), ns}, Fa.Env.of([Bs.Main.atom(True{})]), Dv.one(True{}), Nil{}, 4n), Nt.Fn.tree(k), Dv.one(True{}), t3)
  +b = By.Main.cost(cw, Bs.Main.know(True{}), 1n+Dv.one(True{}))
  +c = Bs.Blocks.load(t3)
  %Who.main.cost.whole(c0, Wd.Two(), 2n) :
    K.Yes(Nat.is_le(Wd.Load(t2), Nat.add(_, 312n)))
  %Wd.tree.cost(cw) : K.Yes(Nat.is_le(Wd.Load(t2), Nat.add(_, 312n)))
  %Wd.tree.blocks(ns, k, dead, cw) : K.Yes(Nat.is_le(Wd.Load(_), Nat.add(b, 312n)))
  %Wd.load.same(t1, Bo.tree(t2, k, 0n, Na.side.is(Nt.Side.tree{}, ns, Nil{}, Cd.Def.fun{k, dead, cw}))) :
    K.Yes(Nat.is_le(_, Nat.add(b, 312n)))
  Wd.tree.sum(Bs.Blocks.load(t1), b, c,
    Bs.count(cw, Who.slim.whole(c0, Sm.def.of(Nv.Sig.fun{1n}, sg, k, v)), True{}, Te2.def.tree2(k), ns, Nt.Fn.tree(k), 4n, t3),
    Wd.load.fixed(t3, Wd.fixed.once(k), prw.fixed(k)))

def fun.none.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +dead: Bool, +qs: List<&2, Bool>, +few: K.Yes(Nat.is_le(List.length(&2, Bool, qs), 18n)), +some: {List.length(&2, Bool, qs) == 0n : Nat}) ->
  K.Yes(Nat.is_le(Wd.Fun(ns, nt, k, dead, Cd.Code.whole(Wd.Def.fun(sg, k, v)), Con{dead, qs}), Wd.Nodes.of2(k, T, v))):
  +t1 = Wd.Main(sg, k, v, Wd.Args())
  +l = List.length(&2, Word(8n), k)
  +t = Pg.Form.size.term(T)
  +n = Pg.Form.size.term(v)
  +j = List.length(&2, Bool, qs)
  +cw = Cd.Code.whole(Wd.Def.fun(sg, k, v))
  +d = {Cd.Def.fun{k, dead, cw} : Cd.Def}
  +a = Wd.Load(Fa.Def.call(ns, Con{dead, qs}, d))
  +b = Wd.Load(Fa.Def.value(Con{dead, qs}, d))
  +c = Wd.Load(Fa.Def.tree(nt, d))
  +m = Wd.Nodes(l, T, v)
  +q = Nat.add(1372n, Nat.mul(279n, j))
  +x1 = Pc.Cost(t1, Pc.Size.small{}, [By.Know.nil{}, Wd.Two(), Wd.Two()], 2n, False{})
  +x2 = Pc.Cost(t1, Pc.Size.mid{}, [By.Know.nil{}, Wd.Two(), Wd.Two()], 2n, False{})
  +x3 = Pc.Cost(t1, Pc.Size.large{}, [By.Know.nil{}, Wd.Two(), Wd.Two()], 2n, False{})
  +f = By.Fun.cost(2n, x1, x2, x3)
  +zero = {(%Equal.sym(Nat, j, 0n, some) : K.Yes(Nat.is_le(_, 0n)); {==}) : K.Yes(Nat.is_le(j, 0n))}
  +hf = {Wd.none.sum(5000n, {==}, j, l, t, n, x1, x2, x3, Wd.fun.main(sg, k, v, False{}, Pc.Size.small{}),
    Wd.fun.main(sg, k, v, False{}, Pc.Size.mid{}),
    Wd.fun.main(sg, k, v, False{}, Pc.Size.large{}), zero, Wd.size.three(T)) : K.Yes.of6(q, f, m)}
  L.le([j, f, m, a, b, c], [L.F{L.P{L.P{L.C{1372n}, L.M{279n, L.V{0n}}}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{3n}, L.V{4n}}, L.P{L.C{1060n}, L.M{279n, L.V{0n}}}}, L.F{L.V{5n}, L.P{L.V{1n}, L.C{312n}}}], L.p.V2(), L.V{2n}, (hf, (prw.sides(ns, k, dead, cw, dead, qs, few), (tree.le.whole(sg, nt, k, v, dead), {==}))))

def fun.le.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term) ->
  K.Yes(Nat.is_le(Wd.Fun(ns, nt, k, Nv.Term.is_dead_fun(v), Cd.Code.whole(Wd.Def.fun(sg, k, v)), Fc.Flags.first(Nv.Term.is_dead_fun(v), Fc.Term.flags(v))), Wd.Nodes.of2(k, T, v))):
  +t6 = Wd.Main(sg, k, v, Wd.Args())
  +t1 = Cd.Code.whole(Wd.Def.fun(sg, k, v))
  +d = Nv.Term.is_dead_fun(v)
  +t5 = fun.none.whole(sg, ns, nt, k, T, v, d, Nil{}, {==}, {==})
  +r = Fc.Term.flags(v)
  %Equal.sym(List<&2, Bool>, Fc.Flags.first(d, r), Con{d, Wd.Rest(r)}, Wd.first(d, r)) : K.Yes(Nat.is_le(Wd.Fun(ns, nt, k, d, t1, _), Wd.Nodes.of2(k, T, v)))
  {\{Some: \{Con: x => +ds => e2 => (+t3 = Fc.Flags.take(18n, ds); (+n = List.length(&2, Bool, t3); -t4 = K.Yes(Nat.is_le(n, 18n)); -t2 = K.Yes(Nat.is_le(n, List.length(&2, Bool, ds))); +h = {Wd.take.few(18n, ds) : K.P2(t4, t2)}; +l = List.length(&2, Word(8n), k); +t = Pg.Form.size.term(T); +n2 = Pg.Form.size.term(v); +j = List.length(&2, Bool, t3); +i = Te.count(v); +cw = t1; +d2 = {Cd.Def.fun{k, d, cw} : Cd.Def}; +a = Wd.Load(Fa.Def.call(ns, Con{d, t3}, d2)); +b = Wd.Load(Fa.Def.value(Con{d, t3}, d2)); +c = Wd.Load(Fa.Def.tree(nt, d2)); +m = Wd.Nodes(l, T, v); +q = Nat.add(1372n, Nat.mul(279n, j)); +x1 = Pc.Cost(t6, Pc.Size.small{}, [By.Know.nil{}, Wd.Two(), Wd.Two()], 2n, False{}); +x2 = Pc.Cost(t6, Pc.Size.mid{}, [By.Know.nil{}, Wd.Two(), Wd.Two()], 2n, False{}); +x3 = Pc.Cost(t6, Pc.Size.large{}, [By.Know.nil{}, Wd.Two(), Wd.Two()], 2n, False{}); +f = By.Fun.cost(2n, x1, x2, x3); +hf = {Wd.some.sum(5000n, {==}, i, j, l, t, n2, x1, x2, x3, Wd.fun.main(sg, k, v, True{}, Pc.Size.small{}), Wd.fun.main(sg, k, v, True{}, Pc.Size.mid{}), Wd.fun.main(sg, k, v, True{}, Pc.Size.large{}), %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(v), Some{Con{x, ds}}, e2) : K.Yes(Nat.is_le(1n+n, Te.Flags.count(_))); K.p2.snd(t4, t2, h), K.p2.fst(t4, t2, h), Wd.size.three(T)) : K.Yes.of6(q, f, m)}; L.le([j, f, m, a, b, c], [L.F{L.P{L.P{L.C{1372n}, L.M{279n, L.V{0n}}}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{3n}, L.V{4n}}, L.P{L.C{1060n}, L.M{279n, L.V{0n}}}}, L.F{L.V{5n}, L.P{L.V{1n}, L.C{312n}}}], L.p.V2(), L.V{2n}, (hf, (prw.sides(ns, k, d, cw, d, t3, K.p2.fst(t4, t2, h)), (tree.le.whole(sg, nt, k, v, d), {==})))))); \{Nil: e2 => (%Wd.rest.none(Some{Nil{}}, {==}) : K.Yes(Nat.is_le(Wd.Fun(ns, nt, k, d, t1, Con{d, _}), Wd.Nodes.of2(k, T, v))); t5); \{}}}; \{None: e2 => (%Wd.rest.none(None{}, {==}) : K.Yes(Nat.is_le(Wd.Fun(ns, nt, k, d, t1, Con{d, _}), Wd.Nodes.of2(k, T, v))); t5); \{}}} : @r2: Maybe<&2, List<&2, Bool>> -> @e2: {Fc.Term.flags(v) == r2 : Maybe<&2, List<&2, Bool>>} -> K.Yes(Nat.is_le(Wd.Fun(ns, nt, k, d, t1, Con{d, Wd.Rest(r2)}), Wd.Nodes.of2(k, T, v)))}(r, {==})

def total.le(fd: Bool, takes: Bool, n: Maybe<&2, Nat>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term) ->
  K.Yes(Nat.is_le(Total(fd, takes, n, sg, ns, nt, k, v), Wd.Nodes.of2(k, T, v))):
  match fd:
    case False{}:
      Wd.total.le(takes, n, sg, ns, nt, k, T, v)
    case True{}:
      match takes n:
        case True{} Some{1n+_}:
          fun.le.whole(sg, ns, nt, k, T, v)
        case True{} Some{0n}:
          fun.le.whole(sg, ns, nt, k, T, v)
        case True{} None{}:
          fun.le.whole(sg, ns, nt, k, T, v)
        case False{} _:
          +l = List.length(&2, Word(8n), k)
          +t = Pg.Form.size.term(T)
          +n2 = Pg.Form.size.term(v)
          +a = Wd.Load(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, Cd.Code.whole(Wd.Def.run(sg, k, v))}))
          +m = Wd.Nodes(l, T, v)
          +x1 = Pc.Cost(Wd.Main(sg, k, v, Nil{}), Pc.Size.small{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
          +x2 = Pc.Cost(Wd.Main(sg, k, v, Nil{}), Pc.Size.mid{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
          +x3 = Pc.Cost(Wd.Main(sg, k, v, Nil{}), Pc.Size.large{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
          +f = By.Fun.cost(1n, x1, x2, x3)
          +hf = {Wd.run.sum(5000n, l, t, n2, x1, x2, x3, Wd.run.main(sg, k, v, Pc.Size.small{}), Wd.run.main(sg, k, v, Pc.Size.mid{}), Wd.run.main(sg, k, v, Pc.Size.large{})) : K.Yes(Nat.is_le(Nat.add(0n, f), m))}
          L.le([f, m, a], [L.F{L.P{L.C{0n}, L.V{0n}}, L.V{1n}}, L.F{L.V{2n}, L.P{L.V{0n}, L.C{0n}}}], L.P{L.V{2n}, L.C{0n}}, L.V{1n}, (hf, ((+c0 = Wd.Def.run(sg, k, v); +cw = Cd.Code.whole(c0); +t1 = Fa.Def.call(ns, Nil{}, Cd.Def.run{k, cw}); %Who.main.cost.whole(c0, Bs.Main.know(False{}), 1n) : K.Yes(Nat.is_le(Wd.Load(t1), Nat.add(_, 0n))); %Wd.load.same(t1, Bo.run(ns, k, cw, Fe.Names(v), K.p2.fst(Fs2.Blocks.only(t1, Fe.Names(v)), K.Yes(Nat.is_le(Fc2.Len(t1), 1n+Ff.Code.funs(Fe.Body(sg, k, v, Nil{})))), run.only.whole(sg, ns, k, v)))) : K.Yes(Nat.is_le(_, Nat.add(By.Main.cost(cw, Bs.Main.know(False{}), 1n), 0n))); Bs.count(cw, Who.slim.whole(c0, Sm.def.of(Nv.Sig.run{}, sg, k, v)), False{}, Te2.def.call(k), ns, Nt.Fn.call(k), 1n, Nil{})), {==})))
