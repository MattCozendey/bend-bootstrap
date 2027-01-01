# The size of the plain code in a module, for a book that our solver found
# ========================================================================

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/plain.bend as Pl
import ../../../../Compiler/Flat/proofs/names.bend as Na
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ./bytes_spec.bend as Bs
import ../../../../Compiler/Flat/proofs/slim.bend as Sm
import ./bare_once.bend as Bo
import ../../../../Compiler/Flat/proofs/few_names.bend as Fn
import ../../../../Compiler/Flat/proofs/few_select.bend as Fs2
import ../../../../Compiler/Flat/proofs/few_flat.bend as Ff
import ../../../../Compiler/Flat/proofs/few_code.bend as Fc2
import ../../../../Compiler/Flat/proofs/few_defs.bend as Fd
import ../../../../Compiler/Flat/proofs/few_naive.bend as Fr
import ../../../../Compiler/Flat/proofs/few_terms.bend as Ft
import ../../../../Compiler/Flat/proofs/few_sums.bend as Fm
import ./few.bend as Fe
import ../../../../Compiler/Flat/proofs/weight_place.bend as Pc
import ../../../../Compiler/Flat/proofs/weight_spec.bend as Ws
import ../../../../Compiler/Flat/proofs/weight_term.bend as Te
import ./weight_def.bend as Wd
import ./weight_spec.bend as prw
import ../../../../Compiler/Flat/proofs/whole_plain.bend as Who
import ../../../../Shared/proofs/nums.bend as Nu

def few.fun.whole(-g: Nat, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: Fn.Key(), +v: Bk.Term, +ds: List<&2, Bool>, +n: Nat, ha: {Nat.is_le(List.length(&2, Bool, ds), 1n+Fm.Arms(v)) == True{} : Bool}, +hn: {Nat.is_le(21n+Fm.Size(v), n) == True{} : Bool}) ->
  {Pl.Weight.is_few(Fe.Sides(ns, nt, ds, Cd.Def.whole(Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v))), n) == True{} : Bool}:
  +d = Nv.Term.is_dead_fun(v)
  +c = Fe.Body(sg, k, v, [Nv.Pend.arg{False{}}])
  +cw = Cd.Code.whole(c)
  +w = {Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.loc{0n}, Cd.Atom.loc{0n}], cw} : Cd.Code}
  +f = Ff.Code.funs(c)
  +a = List.length(&2, Bool, ds)
  +l = Fm.Len(Fm.Term.names(v, Nil{}))
  +b = Fe.body(sg, k, v, [Nv.Pend.arg{False{}}])
  +oc = Who.code.only.whole(c, Fe.Names(v), K.p2.fst(Ff.Code.only(c, Fe.Names(v)), {Nat.is_le(1n+Nat.add(f, f), 2n+Ft.Cap(v)) == True{} : Bool}, b))
  +tr = {(%Who.code.funs.whole(c) : Fc2.Few(Fa.Def.tree(nt, Cd.Def.fun{k, d, w}), Fe.Names(v), 4n+_); Fd.tree(nt, k, d, w, Fe.Names(v), Fe.names.quans(v), oc)) : Fc2.Few(Fa.Def.tree(nt, Cd.Def.fun{k, d, w}), Fe.Names(v), 4n+f)}
  Fe.sum(Fe.Of(Fa.Def.call(ns, ds, Cd.Def.fun{k, d, w})), Fe.Of(Fa.Def.value(ds, Cd.Def.fun{k, d, w})), Fe.Of(Fa.Def.tree(nt, Cd.Def.fun{k, d, w})), n, 1n, a, 4n+f, 2n, 2n, 2n+l,
    Fe.obj(Fa.Def.call(ns, ds, Cd.Def.fun{k, d, w}), Fe.Quans(), 1n, Fd.call(ns, ds, k, d, w, Fe.Quans(), Fd.quans(ds, Fe.Quans(), ({==}, {==})))),
    Fe.obj(Fa.Def.value(ds, Cd.Def.fun{k, d, w}), Fe.Quans(), a, Fe.value(ds, k, d, w)),
    Fe.obj(Fa.Def.tree(nt, Cd.Def.fun{k, d, w}), Fe.Names(v), 4n+f, tr),
    Fe.fun.funs(a, f, Ft.Cap(v), Fm.Arms(v), Fm.Size(v), n, ha, Fr.good.le(c, Fe.Names(v), 2n+Ft.Cap(v), b), Fm.cap(v), hn),
    Fe.fun.labs(l, Fm.Size(v), n, Fm.room(v, Nil{}), hn))

def run.only.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: Fn.Key(), +v: Bk.Term) ->
  Fc2.Few(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, Cd.Code.whole(Wd.Def.run(sg, k, v))}), Fe.Names(v), 1n+Ff.Code.funs(Fe.Body(sg, k, v, Nil{}))):
  +c = Fe.Body(sg, k, v, Nil{})
  +f = Ff.Code.funs(c)
  +oc = Who.code.only.whole(c, Fe.Names(v), K.p2.fst(Ff.Code.only(c, Fe.Names(v)), {Nat.is_le(1n+Nat.add(f, f), Ft.Cap(v)) == True{} : Bool}, Fe.body(sg, k, v, Nil{})))
  %Who.code.funs.whole(c) : Fc2.Few(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Cd.Code.whole(c)}}), Fe.Names(v), 1n+_)
  Fd.run(ns, k, Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Cd.Code.whole(c)}, Fe.Names(v), oc)

def few.run.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: Fn.Key(), +v: Bk.Term, +n: Nat, +hn: {Nat.is_le(21n+Fm.Size(v), n) == True{} : Bool}) ->
  {Pl.Weight.is_few(Fe.Sides(ns, nt, Nil{}, Cd.Def.whole(Nv.Def.code.of(Nv.Sig.run{}, sg, k, v))), n) == True{} : Bool}:
  +c = Fe.Body(sg, k, v, Nil{})
  +w = Cd.Code.whole(Wd.Def.run(sg, k, v))
  +f = Ff.Code.funs(c)
  +l = Fm.Len(Fm.Term.names(v, Nil{}))
  +b = Fe.body(sg, k, v, Nil{})
  Fe.sum(Fe.Of(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, w})), Fe.Of(Nil{}), Fe.Of(Nil{}), n, 1n+f, 0n, 0n, 2n+l, 0n, 0n,
    Fe.obj(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, w}), Fe.Names(v), 1n+f, run.only.whole(sg, ns, k, v)), ({==}, {==}), ({==}, {==}),
    Fe.run.funs(f, Ft.Cap(v), Fm.Arms(v), Fm.Size(v), n, Fr.good.le(c, Fe.Names(v), Ft.Cap(v), b), Fm.cap(v), hn),
    Fe.run.labs(l, Fm.Size(v), n, Fm.room(v, Nil{}), hn))

def few.any(fd: Bool, takes: Bool, a: Maybe<&2, Nat>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: Fn.Key(), +v: Bk.Term, +n: Nat, +hn: {Nat.is_le(21n+Fm.Size(v), n) == True{} : Bool}) ->
  {Pl.Weight.is_few(Fe.Sides(ns, nt, Fc.Def.args(takes, v), Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(takes, a), sg, k, v))), n) == True{} : Bool}:
  match fd:
    case False{}:
      Fe.any(takes, a, sg, ns, nt, k, v, n, hn)
    case True{}:
      match takes a:
        case True{} Some{1n+(+m)}:
          few.fun.whole(Nat.min(1n+m, Nv.Sig.limit()), sg, ns, nt, k, v, Fc.Def.args(True{}, v), n, Fm.args(True{}, v), hn)
        case True{} Some{0n}:
          few.fun.whole(1n, sg, ns, nt, k, v, Fc.Def.args(True{}, v), n, Fm.args(True{}, v), hn)
        case True{} None{}:
          few.fun.whole(1n, sg, ns, nt, k, v, Fc.Def.args(True{}, v), n, Fm.args(True{}, v), hn)
        case False{} _:
          few.run.whole(sg, ns, nt, k, v, n, hn)

def Total(+fd: Bool, +takes: Bool, n: Maybe<&2, Nat>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Nat:
  +ds = Fc.Def.args(takes, v)
  +d = Who.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(takes, n), sg, k, v))
  Nat.add(Wd.Load(Fa.Def.call(ns, ds, d)), Nat.add(Wd.Load(Fa.Def.value(ds, d)), Wd.Load(Fa.Def.tree(nt, d))))

def tree.le.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term, +dead: Bool) ->
  {Nat.is_le(Wd.Load(Fa.Def.tree(ns, Cd.Def.fun{k, dead, Cd.Code.whole(Wd.Def.fun(sg, k, v))})), Nat.add(By.Main.cost(Wd.Def.fun(sg, k, v), Wd.Two(), 2n), Nu.n312())) == True{} : Bool}:
  +c0 = Wd.Def.fun(sg, k, v)
  +cw = Cd.Code.whole(c0)
  +b = By.Main.cost(cw, Bs.Main.know(True{}), 1n+Bs.Main.count(True{}))
  +c = Bs.Blocks.load(Ws.Fixed.blocks(k))
  %Who.main.cost.whole(c0, Wd.Two(), 2n) :
    {Nat.is_le(Wd.Load(Fa.Def.tree(ns, Cd.Def.fun{k, dead, cw})), Nat.add(_, Nu.n312())) == True{} : Bool}
  %Wd.tree.cost(cw) : {Nat.is_le(Wd.Load(Fa.Def.tree(ns, Cd.Def.fun{k, dead, cw})), Nat.add(_, Nu.n312())) == True{} : Bool}
  %Wd.tree.blocks(ns, k, dead, cw) : {Nat.is_le(Wd.Load(_), Nat.add(b, Nu.n312())) == True{} : Bool}
  %Wd.load.same(Fa.Flat.blocks(Fa.Code.flat(cw, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Fa.Env.of([Bs.Main.atom(True{})]), Bs.Main.count(True{}), Nil{}, 4n), Nt.Fn.tree(k), Bs.Main.count(True{}), Ws.Fixed.blocks(k)), Bo.tree(Fa.Def.tree(ns, Cd.Def.fun{k, dead, cw}), k, 0n, Na.side.is(Nt.Side.tree{}, ns, Nil{}, Cd.Def.fun{k, dead, cw}))) :
    {Nat.is_le(_, Nat.add(b, Nu.n312())) == True{} : Bool}
  Wd.tree.sum(Bs.Blocks.load(Fa.Flat.blocks(Fa.Code.flat(cw, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Fa.Env.of([Bs.Main.atom(True{})]), Bs.Main.count(True{}), Nil{}, 4n), Nt.Fn.tree(k), Bs.Main.count(True{}), Ws.Fixed.blocks(k))), b, c,
    Bs.count(cw, Who.slim.whole(c0, Sm.def.of(Nv.Sig.fun{1n}, sg, k, v)), True{}, Nt.Home.def{Nt.Side.tree{}, k}, ns, Nt.Fn.tree(k), 4n, Ws.Fixed.blocks(k)),
    Wd.load.fixed(Ws.Fixed.blocks(k), Wd.fixed.once(k), prw.fixed(k)))

def fun.some.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +dead: Bool, +qs: List<&2, Bool>, +few: {Nat.is_le(List.length(&2, Bool, qs), Nu.n18()) == True{} : Bool}, +some: {Nat.is_le(1n+List.length(&2, Bool, qs), Te.count(v)) == True{} : Bool}) ->
  {Nat.is_le(Wd.Fun(ns, nt, k, dead, Cd.Code.whole(Wd.Def.fun(sg, k, v)), Con{dead, qs}), Wd.Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}:
  +l = List.length(&2, Word(8n), k)
  +t = Pg.Form.size.term(T)
  +n = Pg.Form.size.term(v)
  +j = List.length(&2, Bool, qs)
  +i = Te.count(v)
  +cw = Cd.Code.whole(Wd.Def.fun(sg, k, v))
  +d = {Cd.Def.fun{k, dead, cw} : Cd.Def}
  +a = Wd.Load(Fa.Def.call(ns, Con{dead, qs}, d))
  +b = Wd.Load(Fa.Def.value(Con{dead, qs}, d))
  +c = Wd.Load(Fa.Def.tree(nt, d))
  +m = Wd.Nodes(l, T, v)
  +q = Nat.add(Nu.n1372(), Nat.mul(Nu.n279(), j))
  +x1 = Pc.Cost(Wd.Main(sg, k, v, Wd.Args()), Pc.Size.small{}, [By.Know.nil{}, Wd.Two(), Wd.Two()], 2n, False{})
  +x2 = Pc.Cost(Wd.Main(sg, k, v, Wd.Args()), Pc.Size.mid{}, [By.Know.nil{}, Wd.Two(), Wd.Two()], 2n, False{})
  +x3 = Pc.Cost(Wd.Main(sg, k, v, Wd.Args()), Pc.Size.large{}, [By.Know.nil{}, Wd.Two(), Wd.Two()], 2n, False{})
  +f = By.Fun.cost(2n, x1, x2, x3)
  +hf = {Wd.some.sum(Nu.n5000(), {==}, i, j, l, t, n, x1, x2, x3, Wd.fun.main(sg, k, v, True{}, Pc.Size.small{}),
    Wd.fun.main(sg, k, v, True{}, Pc.Size.mid{}),
    Wd.fun.main(sg, k, v, True{}, Pc.Size.large{}), some, few, Wd.size.three(T)) : {Nat.is_le(Nat.add(q, f), m) == True{} : Bool}}
  Li.lin([j, f, m, a, b, c], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n1372()}, Li.Ex.mul{Nu.n279(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{Nu.n1060()}, Li.Ex.mul{Nu.n279(), Li.Ex.v{0n}}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n312()}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.v{2n}, {==}, (hf, (prw.sides(ns, k, dead, cw, dead, qs, few), (tree.le.whole(sg, nt, k, v, dead), {==}))))

def fun.none.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +dead: Bool, +qs: List<&2, Bool>, +few: {Nat.is_le(List.length(&2, Bool, qs), Nu.n18()) == True{} : Bool}, +some: {List.length(&2, Bool, qs) == 0n : Nat}) ->
  {Nat.is_le(Wd.Fun(ns, nt, k, dead, Cd.Code.whole(Wd.Def.fun(sg, k, v)), Con{dead, qs}), Wd.Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}:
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
  +q = Nat.add(Nu.n1372(), Nat.mul(Nu.n279(), j))
  +x1 = Pc.Cost(Wd.Main(sg, k, v, Wd.Args()), Pc.Size.small{}, [By.Know.nil{}, Wd.Two(), Wd.Two()], 2n, False{})
  +x2 = Pc.Cost(Wd.Main(sg, k, v, Wd.Args()), Pc.Size.mid{}, [By.Know.nil{}, Wd.Two(), Wd.Two()], 2n, False{})
  +x3 = Pc.Cost(Wd.Main(sg, k, v, Wd.Args()), Pc.Size.large{}, [By.Know.nil{}, Wd.Two(), Wd.Two()], 2n, False{})
  +f = By.Fun.cost(2n, x1, x2, x3)
  +zero = {(%Equal.sym(Nat, j, 0n, some) : {Nat.is_le(_, 0n) == True{} : Bool}; {==}) : {Nat.is_le(j, 0n) == True{} : Bool}}
  +hf = {Wd.none.sum(Nu.n5000(), {==}, j, l, t, n, x1, x2, x3, Wd.fun.main(sg, k, v, False{}, Pc.Size.small{}),
    Wd.fun.main(sg, k, v, False{}, Pc.Size.mid{}),
    Wd.fun.main(sg, k, v, False{}, Pc.Size.large{}), zero, Wd.size.three(T)) : {Nat.is_le(Nat.add(q, f), m) == True{} : Bool}}
  Li.lin([j, f, m, a, b, c], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n1372()}, Li.Ex.mul{Nu.n279(), Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{Nu.n1060()}, Li.Ex.mul{Nu.n279(), Li.Ex.v{0n}}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n312()}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.v{2n}, {==}, (hf, (prw.sides(ns, k, dead, cw, dead, qs, few), (tree.le.whole(sg, nt, k, v, dead), {==}))))

def fun.of.whole(r: Maybe<&2, List<&2, Bool>>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +dead: Bool, e: {Fc.Term.flags(v) == r : Maybe<&2, List<&2, Bool>>}) ->
  {Nat.is_le(Wd.Fun(ns, nt, k, dead, Cd.Code.whole(Wd.Def.fun(sg, k, v)), Con{dead, Wd.Rest(r)}), Wd.Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}:
  match r:
    case Some{Con{+x, +ds}}:
      +n = List.length(&2, Bool, Fc.Flags.take(Nu.n18(), ds))
      +h = {Wd.take.few(Nu.n18(), ds) : K.P2({Nat.is_le(n, Nu.n18()) == True{} : Bool}, {Nat.is_le(n, List.length(&2, Bool, ds)) == True{} : Bool})}
      fun.some.whole(sg, ns, nt, k, T, v, dead, Fc.Flags.take(Nu.n18(), ds), K.p2.fst({Nat.is_le(n, Nu.n18()) == True{} : Bool}, {Nat.is_le(n, List.length(&2, Bool, ds)) == True{} : Bool}, h),
        %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(v), Some{Con{x, ds}}, e) : {Nat.is_le(1n+n, Te.Flags.count(_)) == True{} : Bool}; K.p2.snd({Nat.is_le(n, Nu.n18()) == True{} : Bool}, {Nat.is_le(n, List.length(&2, Bool, ds)) == True{} : Bool}, h))
    case Some{Nil{}}:
      %Wd.rest.none(Some{Nil{}}, {==}) : {Nat.is_le(Wd.Fun(ns, nt, k, dead, Cd.Code.whole(Wd.Def.fun(sg, k, v)), Con{dead, _}), Wd.Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}
      fun.none.whole(sg, ns, nt, k, T, v, dead, Nil{}, {==}, {==})
    case None{}:
      %Wd.rest.none(None{}, {==}) : {Nat.is_le(Wd.Fun(ns, nt, k, dead, Cd.Code.whole(Wd.Def.fun(sg, k, v)), Con{dead, _}), Wd.Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}
      fun.none.whole(sg, ns, nt, k, T, v, dead, Nil{}, {==}, {==})

def fun.le.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term) ->
  {Nat.is_le(Wd.Fun(ns, nt, k, Nv.Term.is_dead_fun(v), Cd.Code.whole(Wd.Def.fun(sg, k, v)), Fc.Flags.first(Nv.Term.is_dead_fun(v), Fc.Term.flags(v))), Wd.Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}:
  +d = Nv.Term.is_dead_fun(v)
  +r = Fc.Term.flags(v)
  %Equal.sym(List<&2, Bool>, Fc.Flags.first(d, r), Con{d, Wd.Rest(r)}, Wd.first(d, r)) : {Nat.is_le(Wd.Fun(ns, nt, k, d, Cd.Code.whole(Wd.Def.fun(sg, k, v)), _), Wd.Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}
  fun.of.whole(r, sg, ns, nt, k, T, v, d, {==})

def run.load.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +v: Bk.Term) ->
  {Nat.is_le(Wd.Load(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, Cd.Code.whole(Wd.Def.run(sg, k, v))})), Nat.add(By.Main.cost(Wd.Def.run(sg, k, v), Bs.Main.know(False{}), 1n), 0n)) == True{} : Bool}:
  +c0 = Wd.Def.run(sg, k, v)
  +cw = Cd.Code.whole(c0)
  %Who.main.cost.whole(c0, Bs.Main.know(False{}), 1n) :
    {Nat.is_le(Wd.Load(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, cw})), Nat.add(_, 0n)) == True{} : Bool}
  %Wd.load.same(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, cw}), Bo.run(ns, k, cw, Fe.Names(v), K.p2.fst(Fs2.Blocks.only(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, cw}), Fe.Names(v)), {Nat.is_le(Fc2.Len(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, cw})), 1n+Ff.Code.funs(Fe.Body(sg, k, v, Nil{}))) == True{} : Bool}, run.only.whole(sg, ns, k, v)))) :
    {Nat.is_le(_, Nat.add(By.Main.cost(cw, Bs.Main.know(False{}), 1n), 0n)) == True{} : Bool}
  Bs.count(cw, Who.slim.whole(c0, Sm.def.of(Nv.Sig.run{}, sg, k, v)), False{}, Nt.Home.def{Nt.Side.call{}, k}, ns, Nt.Fn.call(k), 1n, Nil{})

def run.le.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term) ->
  {Nat.is_le(Nat.add(Wd.Load(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, Cd.Code.whole(Wd.Def.run(sg, k, v))})), 0n), Wd.Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}:
  +l = List.length(&2, Word(8n), k)
  +t = Pg.Form.size.term(T)
  +n = Pg.Form.size.term(v)
  +a = Wd.Load(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, Cd.Code.whole(Wd.Def.run(sg, k, v))}))
  +m = Wd.Nodes(l, T, v)
  +x1 = Pc.Cost(Wd.Main(sg, k, v, Nil{}), Pc.Size.small{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
  +x2 = Pc.Cost(Wd.Main(sg, k, v, Nil{}), Pc.Size.mid{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
  +x3 = Pc.Cost(Wd.Main(sg, k, v, Nil{}), Pc.Size.large{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{})
  +f = By.Fun.cost(1n, x1, x2, x3)
  +hf = {Wd.run.sum(Nu.n5000(), l, t, n, x1, x2, x3, Wd.run.main(sg, k, v, Pc.Size.small{}),
    Wd.run.main(sg, k, v, Pc.Size.mid{}),
    Wd.run.main(sg, k, v, Pc.Size.large{})) : {Nat.is_le(Nat.add(0n, f), m) == True{} : Bool}}
  Li.lin([f, m, a], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}], Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}, Li.Ex.v{1n}, {==}, (hf, (run.load.whole(sg, ns, k, v), {==})))

def total.le(fd: Bool, takes: Bool, n: Maybe<&2, Nat>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term) ->
  {Nat.is_le(Total(fd, takes, n, sg, ns, nt, k, v), Wd.Nodes(List.length(&2, Word(8n), k), T, v)) == True{} : Bool}:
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
          run.le.whole(sg, ns, k, T, v)
