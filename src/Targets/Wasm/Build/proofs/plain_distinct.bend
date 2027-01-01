# Build: few distinct labels in a plain program
# =============================================
#
# Each object of a plain program names only Fixed labels and the non-empty label names
# appearing in its book's bodies (few_keys.bend). Every non-empty label name costs at
# least 24 nodes in the book, so the distinct labels that are not first with their bits
# satisfy 8 * others <= 8 * count(rt) + 56 + size(ds).

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/word.bend as Wo
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Compiler/Naive/proofs/ghost.bend as Gh
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/plain.bend as Pl
import ../../../../Compiler/Flat/proofs/plain_each.bend as Pe
import ../../Flat/proofs/few.bend as Fe
import ../../../../Compiler/Flat/proofs/few_names.bend as Fn
import ../../../../Compiler/Flat/proofs/few_flat.bend as Ff
import ../../../../Compiler/Flat/proofs/few_code.bend as Fc2
import ../../../../Compiler/Flat/proofs/few_defs.bend as Fd
import ../../../../Compiler/Flat/proofs/few_terms.bend as Ft
import ../../Flat/proofs/few_keys.bend as Fk
import ../../../../Compiler/Flat/proofs/whole_plain.bend as Wp
import ../../../../Compiler/Drive/proofs/call_defs.bend as Cf
import ../../Link/impl.bend as Lk
import ../../../shared/label.bend as Slb
import ../../Link/numbers.bend as Nb
import ../../../shared/proofs/label_sorted.bend as S
import ../../../shared/proofs/label_cells.bend as La
import ../../Link/proofs/num_first.bend as Fi
import ./status_code.bend as Sc
import ./status_labs.bend as Sb
import ../../../../Compiler/Build/proofs/whole.bend as Bw
import ../../../shared/proofs/walk_homes.bend as H
import ../../../shared/proofs/walk_step.bend as Ws
import ./walk_book.bend as Wb
import ./plain_labs.bend as Lb
import ./plain_walk.bend as Wa
import ./plain_items.bend as It
import ../../Flat/proofs/few_names.bend as Few
import ../../Flat/proofs/whole_plain.bend as Who
import ../../../shared/parts.bend as Pt
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../shared/proofs/label_names.bend as Ln

# All long label names of a book
# ------------------------------

def Longs(ds: List<&2, Bk.Def>) -> Fn.Keys():
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{_, _, v, _}, rest}:
      Fk.Long.names(v, Longs(rest))

def All.keys(rt: Ob.Obj, ds: List<&2, Bk.Def>) -> Fn.Keys():
  Fk.Cat(La.Of(La.More(Ob.Place, Lk.Obj.labels(rt), Nil{})), Fk.Pre(Longs(ds)))

# Nodes
# -----

def cost.len(xs: Fn.Keys()) -> {Nat.is_le(Nat.mul(8n, Lb.Len(xs)), Fk.Cost(xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Li.lin([Lb.Len(rest), Fk.Cost(rest)], [Li.Hy{1n, Li.Ex.mul{8n, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.mul{8n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{Nu.n24()}, Li.Ex.v{1n}}, {==}, (cost.len(rest), {==}))

def longs.cost(ds: List<&2, Bk.Def>) -> {Nat.is_le(Fk.Cost(Longs(ds)), Pg.Form.size.defs(ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      +c = Fk.Cost(Fk.Long.names(v, Longs(rest)))
      +r = Fk.Cost(Longs(rest))
      +l = List.length(&2, Word(8n), k)
      Li.lin([c, r, Pg.Form.size.term(v), Pg.Form.size.defs(rest), l, Pg.Form.size.term(T)],
        [Li.Hy{1n, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}],
        Li.Ex.v{0n},
        Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{Nu.n72(), Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}}}}, Li.Ex.v{3n}}},
        {==}, (Fk.room24(v, Longs(rest)), (longs.cost(rest), {==})))

def cat.len(xs: La.Names(), +ys: La.Names()) -> {Lb.Len(Fk.Cat(xs, ys)) == Nat.add(Lb.Len(xs), Lb.Len(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Lb.Len(Fk.Cat(rest, ys)), Nat.add(Lb.Len(rest), Lb.Len(ys)), cat.len(rest, ys))

def rt.len(+t: Few.Tab()) -> {Lb.Len(La.Of(La.More(Ob.Place, t, Nil{}))) == Sc.Trie.count(Ob.Place, t) : Nat}:
  Equal.trans(Nat, Lb.Len(La.Of(La.More(Ob.Place, t, Nil{}))), List.length(&2, La.Op, La.More(Ob.Place, t, Nil{})), Sc.Trie.count(Ob.Place, t),
    Lb.of.len(La.More(Ob.Place, t, Nil{})),
    Equal.trans(Nat, List.length(&2, La.Op, La.More(Ob.Place, t, Nil{})), Nat.add(Sc.Trie.count(Ob.Place, t), 0n), Sc.Trie.count(Ob.Place, t),
      Sb.ops.len(t, Nil{}), K.add.zero(Sc.Trie.count(Ob.Place, t))))

# Subsets for Long.names
# ----------------------

def in.long.mat(k: Fn.Key(), +r: Fn.Keys(), +x: Fn.Key(), h: Fn.In(r, x)) -> Fn.In(Fk.Long.mat(k, r), x):
  match k:
    case Nil{}:
      h
    case Con{+b, +rest}:
      Fn.in.more(Con{b, rest}, r, x, h)

def in.long.tail(t: Bk.Term, +r: Fn.Keys(), +x: Fn.Key(), h: Fn.In(r, x)) -> Fn.In(Fk.Long.names(t, r), x):
  match t:
    case Bk.Term.Var{_}:
      h
    case Bk.Term.Ref{_}:
      h
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Rfl{}:
      h
    case Bk.Term.Typ{_}:
      h
    case Bk.Term.Enu{_}:
      h
    case Bk.Term.All{_, _, _}:
      h
    case Bk.Term.Sig{_, _, _}:
      h
    case Bk.Term.Eql{_, _, _}:
      h
    case Bk.Term.Lab{+k}:
      in.long.mat(k, r, x, h)
    case Bk.Term.Ann{+a, _}:
      in.long.tail(a, r, x, h)
    case Bk.Term.Lam{_, +a}:
      in.long.tail(a, r, x, h)
    case Bk.Term.Prj{+a}:
      in.long.tail(a, r, x, h)
    case Bk.Term.Let{_, +a, +b}:
      in.long.tail(a, Fk.Long.names(b, r), x, in.long.tail(b, r, x, h))
    case Bk.Term.Min{+a, +b}:
      in.long.tail(a, Fk.Long.names(b, r), x, in.long.tail(b, r, x, h))
    case Bk.Term.App{_, +a, +b}:
      in.long.tail(a, Fk.Long.names(b, r), x, in.long.tail(b, r, x, h))
    case Bk.Term.Tup{_, +a, +b}:
      in.long.tail(a, Fk.Long.names(b, r), x, in.long.tail(b, r, x, h))
    case Bk.Term.Rwt{+a, _, +b}:
      in.long.tail(a, Fk.Long.names(b, r), x, in.long.tail(b, r, x, h))
    case Bk.Term.Mat{+k, +a, +b}:
      in.long.mat(k, Fk.Long.names(a, Fk.Long.names(b, r)), x, in.long.tail(a, Fk.Long.names(b, r), x, in.long.tail(b, r, x, h)))

def sub.long.tail(xs: Fn.Keys(), +t: Bk.Term, +r: Fn.Keys(), h: Fn.Sub(xs, r)) -> Fn.Sub(xs, Fk.Long.names(t, r)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (a, b) = h
      (in.long.tail(t, r, x, a), sub.long.tail(rest, t, r, b))

def sub.long.mat(k: Fn.Key(), +r1: Fn.Keys(), +r2: Fn.Keys(), h: Fn.Sub(r1, r2)) -> Fn.Sub(Fk.Long.mat(k, r1), Fk.Long.mat(k, r2)):
  match k:
    case Nil{}:
      h
    case Con{+b, +rest}:
      (Fn.in.first(Con{b, rest}, r2), Fn.sub.more(r1, Con{b, rest}, r2, h))

def sub.long.ext(t: Bk.Term, +r1: Fn.Keys(), +r2: Fn.Keys(), h: Fn.Sub(r1, r2)) -> Fn.Sub(Fk.Long.names(t, r1), Fk.Long.names(t, r2)):
  match t:
    case Bk.Term.Var{_}:
      h
    case Bk.Term.Ref{_}:
      h
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Rfl{}:
      h
    case Bk.Term.Typ{_}:
      h
    case Bk.Term.Enu{_}:
      h
    case Bk.Term.All{_, _, _}:
      h
    case Bk.Term.Sig{_, _, _}:
      h
    case Bk.Term.Eql{_, _, _}:
      h
    case Bk.Term.Lab{+k}:
      sub.long.mat(k, r1, r2, h)
    case Bk.Term.Ann{+a, _}:
      sub.long.ext(a, r1, r2, h)
    case Bk.Term.Lam{_, +a}:
      sub.long.ext(a, r1, r2, h)
    case Bk.Term.Prj{+a}:
      sub.long.ext(a, r1, r2, h)
    case Bk.Term.Let{_, +a, +b}:
      sub.long.ext(a, Fk.Long.names(b, r1), Fk.Long.names(b, r2), sub.long.ext(b, r1, r2, h))
    case Bk.Term.Min{+a, +b}:
      sub.long.ext(a, Fk.Long.names(b, r1), Fk.Long.names(b, r2), sub.long.ext(b, r1, r2, h))
    case Bk.Term.App{_, +a, +b}:
      sub.long.ext(a, Fk.Long.names(b, r1), Fk.Long.names(b, r2), sub.long.ext(b, r1, r2, h))
    case Bk.Term.Tup{_, +a, +b}:
      sub.long.ext(a, Fk.Long.names(b, r1), Fk.Long.names(b, r2), sub.long.ext(b, r1, r2, h))
    case Bk.Term.Rwt{+a, _, +b}:
      sub.long.ext(a, Fk.Long.names(b, r1), Fk.Long.names(b, r2), sub.long.ext(b, r1, r2, h))
    case Bk.Term.Mat{+k, +a, +b}:
      sub.long.mat(k, Fk.Long.names(a, Fk.Long.names(b, r1)), Fk.Long.names(a, Fk.Long.names(b, r2)), sub.long.ext(a, Fk.Long.names(b, r1), Fk.Long.names(b, r2), sub.long.ext(b, r1, r2, h)))

def sub.cat(pre: Fn.Keys(), +xs: Fn.Keys(), +ys: Fn.Keys(), h: Fn.Sub(xs, ys)) -> Fn.Sub(Fk.Cat(pre, xs), Fk.Cat(pre, ys)):
  match pre:
    case Nil{}:
      h
    case Con{+x, +p}:
      (Fn.in.first(x, Fk.Cat(p, ys)), Fn.sub.more(Fk.Cat(p, xs), x, Fk.Cat(p, ys), sub.cat(p, xs, ys, h)))

def sub.trans(xs: Fn.Keys(), +ys: Fn.Keys(), +zs: Fn.Keys(), h1: Fn.Sub(xs, ys), +h2: Fn.Sub(ys, zs)) -> Fn.Sub(xs, zs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (a, b) = h1
      (Fk.in.sub(ys, zs, x, h2, a), sub.trans(rest, ys, zs, b, h2))

def term.or(m: Maybe<Bk.Term>) -> Bk.Term:
  match m:
    case Some{t}:
      t
    case None{}:
      Bk.Term.Efq{}

def get.sub.if(b: Bool, +n: Fn.Key(), +T: Bk.Term, +v0: Bk.Term, +o: Bool, +rest: List<&2, Bk.Def>, +k: Fn.Key(), +v: Bk.Term,
  e: {Gh.bod(El.Book.get.if(b, Bk.Def{n, T, v0, o}, El.Book.get(rest, k))) == Some{v} : Maybe<Bk.Term>},
  ih: {Gh.bod(El.Book.get(rest, k)) == Some{v} : Maybe<Bk.Term>} -> Fn.Sub(Fk.Long.names(v, Nil{}), Longs(rest))) ->
  Fn.Sub(Fk.Long.names(v, Nil{}), Fk.Long.names(v0, Longs(rest))):
  match b:
    case True{}:
      %Equal.cong(Maybe<Bk.Term>, Bk.Term, m => term.or(m), Some{v0}, Some{v}, e) : Fn.Sub(Fk.Long.names(_, Nil{}), Fk.Long.names(v0, Longs(rest)))
      sub.long.ext(v0, Nil{}, Longs(rest), Unit{})
    case False{}:
      sub.long.tail(Fk.Long.names(v, Nil{}), v0, Longs(rest), ih(e))

def get.sub(ds: List<&2, Bk.Def>, +k: Fn.Key(), +v: Bk.Term, e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}) -> Fn.Sub(Fk.Long.names(v, Nil{}), Longs(ds)):
  match ds:
    case Nil{}:
      Empty.absurd(Fn.Sub(Fk.Long.names(v, Nil{}), Nil{}), {(%e : {\{None: Unit; \{Some: f0 => Empty; \{}}} : Maybe<Bk.Term> -> Type}(_); Unit{}) : Empty})
    case Con{Bk.Def{+n, +T, +v0, +o}, +rest}:
      get.sub.if(Sd.Name.is_eq(n, k), n, T, v0, o, rest, k, v, e, q => get.sub(rest, k, v, q))

# Plain objects
# -------------

def fun.keys.whole(-g: Nat, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: Fn.Key(), +v: Bk.Term, +ds: List<&2, Bool>) ->
  Fk.Three(ns, nt, ds, Cd.Def.whole(Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v)), Fe.Names(v)):
  +d = Nv.Term.is_dead_fun(v)
  +c = Fe.Body(sg, k, v, [Nv.Pend.arg{False{}}])
  +cw = Cd.Code.whole(c)
  +w = {Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.loc{0n}, Cd.Atom.loc{0n}], cw} : Cd.Code}
  +f = Ff.Code.funs(c)
  +b = Fe.body(sg, k, v, [Nv.Pend.arg{False{}}])
  +oc = Wp.code.only.whole(c, Fe.Names(v), K.p2.fst(Ff.Code.only(c, Fe.Names(v)), {Nat.is_le(1n+Nat.add(f, f), 2n+Ft.Cap(v)) == True{} : Bool}, b))
  +tr = {(%Wp.code.funs.whole(c) : Fc2.Few(Fa.Def.tree(nt, Cd.Def.fun{k, d, w}), Fe.Names(v), 4n+_); Fd.tree(nt, k, d, w, Fe.Names(v), Fe.names.quans(v), oc)) : Fc2.Few(Fa.Def.tree(nt, Cd.Def.fun{k, d, w}), Fe.Names(v), 4n+f)}
  (Fk.obj.keys(Fa.Def.call(ns, ds, Cd.Def.fun{k, d, w}), Fe.Quans(), Fe.Names(v), 1n, Fd.call(ns, ds, k, d, w, Fe.Quans(), Fd.quans(ds, Fe.Quans(), ({==}, {==}))), Fk.quans.sub(v)),
    (Fk.obj.keys(Fa.Def.value(ds, Cd.Def.fun{k, d, w}), Fe.Quans(), Fe.Names(v), List.length(&2, Bool, ds), Fe.value(ds, k, d, w), Fk.quans.sub(v)),
      Fk.obj.keys(Fa.Def.tree(nt, Cd.Def.fun{k, d, w}), Fe.Names(v), Fe.Names(v), 4n+f, tr, Fn.sub.refl(Fe.Names(v)))))

def run.keys.whole(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: Fn.Key(), +v: Bk.Term) ->
  Fk.Three(ns, nt, Nil{}, Cd.Def.whole(Nv.Def.code.of(Nv.Sig.run{}, sg, k, v)), Fe.Names(v)):
  +c = Fe.Body(sg, k, v, Nil{})
  +w = {Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Cd.Code.whole(c)} : Cd.Code}
  +f = Ff.Code.funs(c)
  (Fk.obj.keys(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, w}), Fe.Names(v), Fe.Names(v), 1n+f, Who.run.only.whole(sg, ns, k, v), Fn.sub.refl(Fe.Names(v))), (Unit{}, Unit{}))

def keys.with(fd: Bool, takes: Bool, a: Maybe<&2, Nat>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: Fn.Key(), +v: Bk.Term) ->
  Fk.Three(ns, nt, Fc.Def.args(takes, v), Wp.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(takes, a), sg, k, v)), Fe.Names(v)):
  match fd:
    case False{}:
      Fk.keys.any(takes, a, sg, ns, nt, k, v)
    case True{}:
      match takes a:
        case True{} Some{1n+(+m)}:
          fun.keys.whole(Nat.min(1n+m, Nv.Sig.limit()), sg, ns, nt, k, v, Fc.Def.args(True{}, v))
        case True{} Some{0n}:
          fun.keys.whole(1n, sg, ns, nt, k, v, Fc.Def.args(True{}, v))
        case True{} None{}:
          fun.keys.whole(1n, sg, ns, nt, k, v, Fc.Def.args(True{}, v))
        case False{} _:
          run.keys.whole(sg, ns, nt, k, v)

def side.pick(s: Nt.Side, +ds: List<&2, Bk.Def>, +k: Fn.Key(), +v: Bk.Term, th: Fk.Three(Wa.Tab(Nt.Side.call{}, ds, k, v), Wa.Tab(Nt.Side.tree{}, ds, k, v), Fc.Def.args(Nv.Term.is_fun(v), v), Wp.Def.with(Bw.Book.found(ds), Nv.Def.code.of(Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v)), Nv.Sigs.of(ds), k, v)), Fe.Names(v))) -> Fk.Keys(Lk.Obj.labels(Wa.Obj(ds, s, Cf.core(k, v))), Fe.Names(v)):
  match s:
    case Nt.Side.call{}:
      (a, _) = th
      +bs = Wa.Blocks(ds, Nt.Side.call{}, Cf.core(k, v))
      %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(~Tune.limits(), bs), Sl.Blocks.each(bs), Pe.side(~Tune.limits(), Nt.Side.call{}, Wa.Tab(Nt.Side.call{}, ds, k, v), Pl.Def.args(Cf.core(k, v)), Wp.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))))) : Fk.Keys(Lk.Obj.labels(Ob.Obj.of(_)), Fe.Names(v))
      a
    case Nt.Side.value{}:
      (_, r) = th
      (a, _) = r
      +bs = Wa.Blocks(ds, Nt.Side.value{}, Cf.core(k, v))
      %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(~Tune.limits(), bs), Sl.Blocks.each(bs), Pe.side(~Tune.limits(), Nt.Side.value{}, Wa.Tab(Nt.Side.value{}, ds, k, v), Pl.Def.args(Cf.core(k, v)), Wp.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))))) : Fk.Keys(Lk.Obj.labels(Ob.Obj.of(_)), Fe.Names(v))
      a
    case Nt.Side.tree{}:
      (_, r) = th
      (_, a) = r
      +bs = Wa.Blocks(ds, Nt.Side.tree{}, Cf.core(k, v))
      %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(~Tune.limits(), bs), Sl.Blocks.each(bs), Pe.side(~Tune.limits(), Nt.Side.tree{}, Wa.Tab(Nt.Side.tree{}, ds, k, v), Pl.Def.args(Cf.core(k, v)), Wp.Def.with(Bw.Book.found(ds), Nv.Def.code(Nv.Sigs.of(ds), Cf.core(k, v))))) : Fk.Keys(Lk.Obj.labels(Ob.Obj.of(_)), Fe.Names(v))
      a

def side.keys(+s: Nt.Side, +ds: List<&2, Bk.Def>, +k: Fn.Key(), +v: Bk.Term) -> Fk.Keys(Lk.Obj.labels(Wa.Obj(ds, s, Cf.core(k, v))), Fe.Names(v)):
  side.pick(s, ds, k, v, keys.with(Bw.Book.found(ds), Nv.Term.is_fun(v), Nv.Term.arity(v), Nv.Sigs.of(ds), Wa.Tab(Nt.Side.call{}, ds, k, v), Wa.Tab(Nt.Side.tree{}, ds, k, v), k, v))

def item.keys(q: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Fn.Key(), +o: Ob.Obj, e: {Gh.bod(El.Book.get(ds, k)) == q : Maybe<Bk.Term>}, x: It.Its.if(q, ds, s, k, o)) -> Fk.Keys(Lk.Obj.labels(o), Fk.Pre(Longs(ds))):
  match q:
    case Some{+v}:
      (_, i) = x
      %Equal.sym(Ob.Obj, o, Wa.Obj(ds, s, Cf.core(k, v)), i) : Fk.Keys(Lk.Obj.labels(_), Fk.Pre(Longs(ds)))
      Fk.keys.sub(Lk.Obj.labels(Wa.Obj(ds, s, Cf.core(k, v))), Fe.Names(v), Fk.Pre(Longs(ds)),
        sub.trans(Fe.Names(v), Fk.Pre(Fk.Long.names(v, Nil{})), Fk.Pre(Longs(ds)), Fk.body.sub(v), sub.cat(Fk.Fixed(), Fk.Long.names(v, Nil{}), Longs(ds), get.sub(ds, k, v, e))),
        side.keys(s, ds, k, v))
    case None{}:
      Empty.absurd(Fk.Keys(Lk.Obj.labels(o), Fk.Pre(Longs(ds))), x)

def Parts.keys(ps: List<&2, Nb.Part>, +ys: Fn.Keys()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Pt.Part{_, o}, rest}:
      K.P2(Fk.Keys(Lk.Obj.labels(o), ys), Parts.keys(rest, ys))

def items.keys(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, +r: List<&2, Nb.Part>, h: It.All(ds, qs), hr: Parts.keys(r, Fk.Pre(Longs(ds)))) -> Parts.keys(Wb.Items.parts(qs, r), Fk.Pre(Longs(ds))):
  match qs:
    case Nil{}:
      hr
    case Con{H.Item{+s, +k, +v}, +rest}:
      (x, a) = h
      items.keys(rest, ds, Con{Pt.Part{Nt.Home.def{s, k}, Ws.Seen.obj(Ob.Obj, v)}, r}, a, (item.keys(Gh.bod(El.Book.get(ds, k)), ds, s, k, Ws.Seen.obj(Ob.Obj, v), {==}, x), hr))

# Membership bridge
# -----------------

def in.mem.if(b: Bool, +x: Fn.Key(), +rest: Fn.Keys(), +k: Fn.Key(), e: {Sd.Name.is_eq(x, k) == b : Bool}, h: {Bool.or(b, Fn.has(rest, k)) == True{} : Bool}, ih: Fn.In(rest, k) -> {La.Mem(rest, k) == True{} : Bool}) -> {Bool.or(Cmp.is_eq(Slb.Name.cmp(k, x)), La.Mem(rest, k)) == True{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(x, k, e) : {Bool.or(Cmp.is_eq(Slb.Name.cmp(_, x)), La.Mem(rest, _)) == True{} : Bool}
      %Equal.sym(Cmp, Slb.Name.cmp(x, x), EQ{}, La.name.refl(x)) : {Bool.or(Cmp.is_eq(_), La.Mem(rest, x)) == True{} : Bool}
      {==}
    case False{}:
      Bo.or.r(Cmp.is_eq(Slb.Name.cmp(k, x)), La.Mem(rest, k), ih(h))

def in.mem(xs: Fn.Keys(), +k: Fn.Key(), h: Fn.In(xs, k)) -> {La.Mem(xs, k) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.ff({False{} == True{} : Bool}, h)
    case Con{+x, +rest}:
      in.mem.if(Sd.Name.is_eq(x, k), x, rest, k, {==}, h, q => in.mem(rest, k, q))

def mem.cat.l(xs: La.Names(), +ys: La.Names(), +k: La.Name(), h: {La.Mem(xs, k) == True{} : Bool}) -> {La.Mem(Fk.Cat(xs, ys), k) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.ff({La.Mem(ys, k) == True{} : Bool}, h)
    case Con{+x, +rest}:
      Bo.or.map.r(Cmp.is_eq(Slb.Name.cmp(k, x)), La.Mem(rest, k), La.Mem(Fk.Cat(rest, ys), k), h, q => mem.cat.l(rest, ys, k, q))

def mem.cat.r(xs: La.Names(), +ys: La.Names(), +k: La.Name(), h: {La.Mem(ys, k) == True{} : Bool}) -> {La.Mem(Fk.Cat(xs, ys), k) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      Bo.or.r(Cmp.is_eq(Slb.Name.cmp(k, x)), La.Mem(Fk.Cat(rest, ys), k), mem.cat.r(rest, ys, k, h))

def cat.assoc(xs: La.Names(), +ys: La.Names(), +zs: La.Names()) -> {Fk.Cat(Fk.Cat(xs, ys), zs) == Fk.Cat(xs, Fk.Cat(ys, zs)) : La.Names()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(La.Names(), La.Names(), q => Con{x, q}, Fk.Cat(Fk.Cat(rest, ys), zs), Fk.Cat(rest, Fk.Cat(ys, zs)), cat.assoc(rest, ys, zs))

def more.of(t: Few.Tab(), +r: La.Ops()) -> {La.Of(La.More(Ob.Place, t, r)) == Fk.Cat(La.Of(La.More(Ob.Place, t, Nil{})), La.Of(r)) : La.Names()}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      +a = La.Of(La.More(Ob.Place, hi, Nil{}))
      +b = La.Of(La.More(Ob.Place, lo, Nil{}))
      +c = La.Of(r)
      +q1 = {Con{La.Op.more{k}, Nil{}} : La.Ops()}
      +r1 = {Con{La.Op.more{k}, r} : La.Ops()}
      +e1 = Equal.trans(La.Names(), La.Of(La.More(Ob.Place, hi, La.More(Ob.Place, lo, r1))), Fk.Cat(a, La.Of(La.More(Ob.Place, lo, r1))), Fk.Cat(a, Fk.Cat(b, Con{k, c})),
              more.of(hi, La.More(Ob.Place, lo, r1)), Equal.cong(La.Names(), La.Names(), x => Fk.Cat(a, x), La.Of(La.More(Ob.Place, lo, r1)), Fk.Cat(b, Con{k, c}), more.of(lo, r1)))
      +e2 = Equal.trans(La.Names(), La.Of(La.More(Ob.Place, hi, La.More(Ob.Place, lo, q1))), Fk.Cat(a, La.Of(La.More(Ob.Place, lo, q1))), Fk.Cat(a, Fk.Cat(b, Con{k, Nil{}})),
              more.of(hi, La.More(Ob.Place, lo, q1)), Equal.cong(La.Names(), La.Names(), x => Fk.Cat(a, x), La.Of(La.More(Ob.Place, lo, q1)), Fk.Cat(b, Con{k, Nil{}}), more.of(lo, q1)))
      %Equal.sym(La.Names(), La.Of(La.More(Ob.Place, hi, La.More(Ob.Place, lo, q1))), Fk.Cat(a, Fk.Cat(b, Con{k, Nil{}})), e2) : {La.Of(La.More(Ob.Place, hi, La.More(Ob.Place, lo, r1))) == Fk.Cat(_, c) : La.Names()}
      %Equal.sym(La.Names(), Fk.Cat(Fk.Cat(a, Fk.Cat(b, Con{k, Nil{}})), c), Fk.Cat(a, Fk.Cat(Fk.Cat(b, Con{k, Nil{}}), c)), cat.assoc(a, Fk.Cat(b, Con{k, Nil{}}), c)) : {La.Of(La.More(Ob.Place, hi, La.More(Ob.Place, lo, r1))) == _ : La.Names()}
      %Equal.sym(La.Names(), Fk.Cat(Fk.Cat(b, Con{k, Nil{}}), c), Fk.Cat(b, Con{k, c}), cat.assoc(b, Con{k, Nil{}}, c)) : {La.Of(La.More(Ob.Place, hi, La.More(Ob.Place, lo, r1))) == Fk.Cat(a, _) : La.Names()}
      e1

def within.more(t: Few.Tab(), +r: La.Ops(), +pre: La.Names(), +ys: Fn.Keys(), g: Fk.Keys(t, ys), h: Lb.Within(La.Of(r), Fk.Cat(pre, ys))) -> Lb.Within(La.Of(La.More(Ob.Place, t, r)), Fk.Cat(pre, ys)):
  match t:
    case Nm.Trie.empty{}:
      h
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      (gk, gr) = g
      (glo, ghi) = gr
      within.more(hi, La.More(Ob.Place, lo, Con{La.Op.more{k}, r}), pre, ys, ghi, within.more(lo, Con{La.Op.more{k}, r}, pre, ys, glo, (mem.cat.r(pre, ys, k, in.mem(ys, k, gk)), h)))

def parts.within(ps: List<&2, Nb.Part>, +r: La.Ops(), +pre: La.Names(), +ys: Fn.Keys(), h: Parts.keys(ps, ys), hr: Lb.Within(La.Of(r), Fk.Cat(pre, ys))) -> Lb.Within(La.Of(Fi.Parts.ops(ps, r)), Fk.Cat(pre, ys)):
  match ps:
    case Nil{}:
      hr
    case Con{Pt.Part{_, +o}, +rest}:
      (ho, hrest) = h
      parts.within(rest, La.More(Ob.Place, Lk.Obj.labels(o), r), pre, ys, hrest, within.more(Lk.Obj.labels(o), r, pre, ys, ho, hr))

def within.cat(xs: La.Names(), +ys: La.Names(), +zs: La.Names(), h1: Lb.Within(xs, zs), h2: Lb.Within(ys, zs)) -> Lb.Within(Fk.Cat(xs, ys), zs):
  match xs:
    case Nil{}:
      h2
    case Con{+x, +rest}:
      (hx, hrest) = h1
      (hx, within.cat(rest, ys, zs, hrest, h2))

def within.more.l(xs: La.Names(), +y: La.Name(), +ys: La.Names(), h: Lb.Within(xs, ys)) -> Lb.Within(xs, Con{y, ys}):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (hx, hrest) = h
      (Bo.or.r(Cmp.is_eq(Slb.Name.cmp(x, y)), La.Mem(ys, x), hx), within.more.l(rest, y, ys, hrest))

def within.self(xs: La.Names()) -> Lb.Within(xs, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      ((%Equal.sym(Cmp, Slb.Name.cmp(x, x), EQ{}, La.name.refl(x)) : {Bool.or(Cmp.is_eq(_), La.Mem(rest, x)) == True{} : Bool}; {==}), within.more.l(rest, x, rest, within.self(rest)))

def within.cat.l(xs: La.Names(), +ys: La.Names(), +zs: La.Names(), h: Lb.Within(xs, ys)) -> Lb.Within(xs, Fk.Cat(ys, zs)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (hx, hrest) = h
      (mem.cat.l(ys, zs, x, hx), within.cat.l(rest, ys, zs, hrest))

def mem.within.if(b: Bool, +x: La.Name(), +rest: La.Names(), +ys: La.Names(), +k: La.Name(), eb: {Cmp.is_eq(Slb.Name.cmp(k, x)) == b : Bool}, h: {Bool.or(b, La.Mem(rest, k)) == True{} : Bool}, hx: {La.Mem(ys, x) == True{} : Bool}, ih: {La.Mem(rest, k) == True{} : Bool} -> {La.Mem(ys, k) == True{} : Bool}) -> {La.Mem(ys, k) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(La.Name(), k, x, Ln.name.eq(k, x, Wo.is_eq.cmp(Slb.Name.cmp(k, x), eb))) : {La.Mem(ys, _) == True{} : Bool}
      hx
    case False{}:
      ih(h)

def mem.within(xs: La.Names(), +ys: La.Names(), +k: La.Name(), w: Lb.Within(xs, ys), h: {La.Mem(xs, k) == True{} : Bool}) -> {La.Mem(ys, k) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.ff({La.Mem(ys, k) == True{} : Bool}, h)
    case Con{+x, +rest}:
      (hx, hrest) = w
      mem.within.if(Cmp.is_eq(Slb.Name.cmp(k, x)), x, rest, ys, k, {==}, h, hx, q => mem.within(rest, ys, k, hrest, q))

def within.trans(xs: La.Names(), +ys: La.Names(), +zs: La.Names(), h1: Lb.Within(xs, ys), +h2: Lb.Within(ys, zs)) -> Lb.Within(xs, zs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (hx, hrest) = h1
      (mem.within(ys, zs, x, h2, hx), within.trans(rest, ys, zs, hrest, h2))

# The bound
# ---------

# FACT: the distinct labels that are not first with their bits
def others(+rt: Ob.Obj, +ds: List<&2, Bk.Def>, +qs: Wa.Qs(), +a: It.All(ds, qs)) ->
  {Nat.is_le(Nat.mul(8n, Lb.Len(Slb.Labels.others(Lk.Linked.labels(Nb.Parts.linked(rt, Wb.Items.parts(qs, Nil{})))))), Nat.add(Nat.mul(8n, Sc.Trie.count(Ob.Place, Lk.Obj.labels(rt))), Nat.add(Nu.n56(), Pg.Form.size.defs(ds)))) == True{} : Bool}:
  +ps = Wb.Items.parts(qs, Nil{})
  +os = Fi.Program.ops(rt, ps)
  +js = Slb.Labels.others(La.Run(os))
  +tr = Lk.Obj.labels(rt)
  +pre = La.Of(La.More(Ob.Place, tr, Nil{}))
  +ls = Longs(ds)
  +ys = Fk.Pre(ls)
  +zs = All.keys(rt, ds)
  wp = parts.within(ps, Nil{}, pre, ys, items.keys(qs, ds, Nil{}, a, Unit{}), Unit{})
  wo = {(%Equal.sym(La.Names(), La.Of(os), Fk.Cat(pre, La.Of(Fi.Parts.ops(ps, Nil{}))), more.of(tr, Fi.Parts.ops(ps, Nil{}))) : Lb.Within(_, zs); within.cat(pre, La.Of(Fi.Parts.ops(ps, Nil{})), zs, within.cat.l(pre, pre, ys, within.self(pre)), wp)) : Lb.Within(La.Of(os), zs)}
  wj = within.trans(js, La.Of(os), zs, Lb.others.here(js, os, S.self.all(~La.Name(), ~Slb.Name.cmp, ~La.name.flip, ~La.name.trans, ~La.name.refl, js, La.others.is(os))), wo)
  pg = Lb.pigeon(js, zs, La.others.is(os), wj)
  ez = Equal.trans(Nat, Lb.Len(zs), Nat.add(Lb.Len(pre), Lb.Len(ys)), Nat.add(Sc.Trie.count(Ob.Place, tr), Nat.add(7n, Lb.Len(ls))),
         cat.len(pre, ys),
         (%Equal.sym(Nat, Lb.Len(pre), Sc.Trie.count(Ob.Place, tr), rt.len(tr)) : {Nat.add(_, Lb.Len(ys)) == Nat.add(Sc.Trie.count(Ob.Place, tr), Nat.add(7n, Lb.Len(ls))) : Nat};
           Equal.cong(Nat, Nat, m => Nat.add(Sc.Trie.count(Ob.Place, tr), m), Lb.Len(ys), Nat.add(7n, Lb.Len(ls)), cat.len(Fk.Fixed(), ls))))
  %Equal.sym(Slb.Labels, Lk.Linked.labels(Nb.Parts.linked(rt, ps)), La.Run(os), Fi.first.labels(rt, ps)) :
    {Nat.is_le(Nat.mul(8n, Lb.Len(Slb.Labels.others(_))), Nat.add(Nat.mul(8n, Sc.Trie.count(Ob.Place, tr)), Nat.add(Nu.n56(), Pg.Form.size.defs(ds)))) == True{} : Bool}
  Li.lin([Lb.Len(js), Sc.Trie.count(Ob.Place, tr), Lb.Len(ls), Fk.Cost(ls), Pg.Form.size.defs(ds)],
    [Li.Hy{8n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{2n}}}},
     Li.Hy{1n, Li.Ex.mul{8n, Li.Ex.v{2n}}, Li.Ex.v{3n}},
     Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{4n}}],
    Li.Ex.mul{8n, Li.Ex.v{0n}},
    Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{Nu.n56()}, Li.Ex.v{4n}}},
    {==},
    ((%ez : {Nat.is_le(Lb.Len(js), _) == True{} : Bool}; pg),
     (cost.len(ls), (longs.cost(ds), {==}))))
