# Build: few distinct labels in a plain program
# =============================================
#
# Each object of a plain program names only Fixed labels and the non-empty label names
# appearing in its book's bodies (few_keys.bend). Every non-empty label name costs at
# least 24 nodes in the book, so the distinct labels that are not first with their bits
# satisfy 8 * others <= 8 * count(rt) + 56 + size(ds).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/kit.bend as K
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Np
import ../../../Naive/impl.bend as Nv
import ../../../Naive/proofs/ghost.bend as Gh
import ../../../../Shared/proofs/lin.bend as L
import ../../../Native/impl.bend as Nt
import ../../../Face/impl.bend as Fc
import ../../../Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../../../Code/impl.bend as Cd
import ../../../Flat/impl.bend as Fa
import ../../../Flat/proofs/plain.bend as Pl
import ../../../Flat/proofs/plain_each.bend as Pe
import ../../Flat/proofs/few.bend as Fe
import ../../../Flat/proofs/few_names.bend as Fn
import ../../../Flat/proofs/few_flat.bend as Ff
import ../../../Flat/proofs/few_code.bend as Fc2
import ../../../Flat/proofs/few_defs.bend as Fd
import ../../../Flat/proofs/few_terms.bend as Ft
import ../../Flat/proofs/few_keys.bend as Fk
import ../../../Flat/proofs/whole_plain.bend as Wp
import ../../../Drive/proofs/call_defs.bend as Cf
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nb
import ../../Link/proofs/num_order.bend as O
import ../../Link/proofs/num_sorted.bend as S
import ../../Link/proofs/num_labels.bend as La
import ../../Link/proofs/num_first.bend as Fi
import ./status_code.bend as Sc
import ./status_labs.bend as Sb
import ../../../Build/proofs/whole.bend as Bw
import ./walk_homes.bend as H
import ./walk_step.bend as Ws
import ./walk_book.bend as Wb
import ./plain_labs.bend as Lb
import ./plain_walk.bend as Wa
import ./plain_items.bend as It
import ../../Flat/proofs/few_names.bend as Few
import ../../Flat/proofs/whole_plain.bend as Who
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/word.bend as W
import ./walk_same.bend as Swalk_s
import ../../../Naive/proofs/terms.bend as Te

# All long label names of a book
# ------------------------------

def Longs(ds: List<&2, Bk.Def>) -> Fn.Keys():
  match ds:
    case Nil{}:
      ds
    case Con{Bk.Def{_, _, v, _}, rest}:
      Fk.Long.names(v, Longs(rest))

# Nodes
# -----

def cost.len(xs: Fn.Keys()) -> K.Yes(Nat.is_le(Nat.mul(8n, Sd.Names.len(xs)), Fk.Cost(xs))):
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      L.le([Sd.Names.len(rest), Fk.Cost(rest)], [L.F{L.M{8n, L.V{0n}}, L.V{1n}}], L.M{8n, L.P{L.C{1n}, L.V{0n}}}, L.P{L.C{24n}, L.V{1n}}, (cost.len(rest), {==}))

def longs.cost(ds: List<&2, Bk.Def>) -> K.Yes(Nat.is_le(Fk.Cost(Longs(ds)), Pg.Form.size.defs(ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      +c = Fk.Cost(Fk.Long.names(v, Longs(rest)))
      +r = Fk.Cost(Longs(rest))
      +l = List.length(&2, Word(8n), k)
      L.le([c, r, Pg.Form.size.term(v), Pg.Form.size.defs(rest), l, Pg.Form.size.term(T)], [L.F{L.P{L.C{3n}, L.V{0n}}, L.P{L.V{2n}, L.V{1n}}}, L.F{L.V{1n}, L.V{3n}}], L.V{0n}, L.P{L.C{5n}, L.P{L.P{L.C{7n}, L.P{L.C{3n}, L.P{L.P{L.C{3n}, L.M{72n, L.V{4n}}}, L.P{L.V{5n}, L.V{2n}}}}}, L.V{3n}}}, (Fk.room24(v, Longs(rest)), (longs.cost(rest), {==})))

def cat.len(xs: La.Names(), +ys: La.Names()) -> {Sd.Names.len(Fk.Cat(xs, ys)) == Nat.add(Sd.Names.len(xs), Sd.Names.len(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %cat.len(rest, ys) : {1n+Sd.Names.len(Fk.Cat(rest, ys)) == 1n+_ : Nat}
      {==}

# Subsets for Long.names
# ----------------------

def in.long.mat(k: Fn.Key(), +r: Fn.Keys(), +x: Fn.Key(), h: Fn.In(r, x)) -> Fn.In(Fk.Long.mat(k, r), x):
  match k:
    case Nil{}:
      h
    case Con{+b, +rest}:
      Bo.or.r(Sd.Name.is_eq(k, x), Sd.Names.has(r, x), h)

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
      (Fn.in.first(k, r2), Fn.sub.more(r1, k, r2, h))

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

def get.sub(ds: List<&2, Bk.Def>, +k: Fn.Key(), +v: Bk.Term, e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}) -> Fn.Sub(Fk.Long.names(v, Nil{}), Longs(ds)):
  match ds:
    case Nil{}:
      Empty.absurd(Fn.Sub(Fk.Long.names(v, ds), ds), {(%e : {\{None: Unit; \{Some: f0 => Empty; \{}}} : Maybe<Bk.Term> -> Type}(_); Unit{}) : Empty})
    case Con{Bk.Def{+n, +T, +v0, +o}, +rest}:
      By.bool(Sd.Name.is_eq(n, k), b => @e2: {Gh.bod(El.Book.get.if(b, Bk.Def{n, T, v0, o}, El.Book.get(rest, k))) == Some{v} : Maybe<Bk.Term>} -> Fn.Sub(Fk.Long.names(v, Nil{}), Fk.Long.names(v0, Longs(rest))), e2 => (%e2 : Fn.Sub(Fk.Long.names({\{Some: t => t; \{None: Bk.Term.Efq{}; \{}}} : @m2: Maybe<Bk.Term> -> Bk.Term}(_), Nil{}), Fk.Long.names(v0, Longs(rest))); sub.long.ext(v0, Nil{}, Longs(rest), Unit{})), e2 => sub.long.tail(Fk.Long.names(v, Nil{}), v0, Longs(rest), get.sub(rest, k, v, e2)))(e)

# Plain objects
# -------------

def fun.keys.whole(-g: Nat, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: Fn.Key(), +v: Bk.Term, +ds: List<&2, Bool>) ->
  Fk.Three(ns, nt, ds, Cd.Def.whole(Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v)), Fe.Names(v)):
  +d = Nv.Term.is_dead_fun(v)
  +c = Fe.Body(sg, k, v, [Nv.Pend.arg{False{}}])
  +cw = Cd.Code.whole(c)
  +w = {Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.loc{0n}, Cd.Atom.loc{0n}], cw} : Cd.Code}
  +t1 = Fa.Def.tree(nt, Cd.Def.fun{k, d, w})
  +f = Ff.Code.funs(c)
  +b = Fe.body(sg, k, v, [Nv.Pend.arg{False{}}])
  +oc = Wp.code.only.whole(c, Fe.Names(v), K.p2.fst(Ff.Code.only(c, Fe.Names(v)), K.Yes(Nat.is_le(1n+Nat.add(f, f), 2n+Ft.Cap(v))), b))
  +tr = {(%Wp.code.funs.whole(c) : Fc2.Few(t1, Fe.Names(v), 4n+_); Fd.tree(nt, k, d, w, Fe.Names(v), Fe.names.quans(v), oc)) : Fc2.Few(t1, Fe.Names(v), 4n+f)}
  (Fk.obj.keys(Fa.Def.call(ns, ds, Cd.Def.fun{k, d, w}), Fe.Quans(), Fe.Names(v), 1n, Fd.call(ns, ds, k, d, w, Fe.Quans(), Fd.quans(ds, Fe.Quans(), ({==}, {==}))), Fk.quans.sub(v)),
    (Fk.obj.keys(Fa.Def.value(ds, Cd.Def.fun{k, d, w}), Fe.Quans(), Fe.Names(v), List.length(&2, Bool, ds), Fe.value(ds, k, d, w), Fk.quans.sub(v)),
      Fk.obj.keys(t1, Fe.Names(v), Fe.Names(v), 4n+f, tr, Fn.sub.refl(Fe.Names(v)))))

def keys.with(fd: Bool, takes: Bool, a: Maybe<&2, Nat>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: Fn.Key(), +v: Bk.Term) ->
  Fk.Three(ns, nt, Fc.Def.args(takes, v), Wp.Def.with(fd, Nv.Def.code.of(Nv.Sig.of(takes, a), sg, k, v)), Fe.Names(v)):
  match fd:
    case False{}:
      Fk.keys.any(takes, a, sg, ns, nt, k, v)
    case True{}:
      match takes a:
        case True{} Some{1n+(+m)}:
          fun.keys.whole(Nat.min(1n+m, Nv.Sig.limit()), sg, ns, nt, k, v, Fc.Def.args(takes, v))
        case True{} Some{0n}:
          fun.keys.whole(1n, sg, ns, nt, k, v, Fc.Def.args(takes, v))
        case True{} None{}:
          fun.keys.whole(1n, sg, ns, nt, k, v, Fc.Def.args(takes, v))
        case False{} _:
          +c = Fe.Body(sg, k, v, Nil{})
          +w = {Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Cd.Code.whole(c)} : Cd.Code}
          +f = Ff.Code.funs(c)
          (Fk.obj.keys(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, w}), Fe.Names(v), Fe.Names(v), 1n+f, Who.run.only.whole(sg, ns, k, v), Fn.sub.refl(Fe.Names(v))), (Unit{}, Unit{}))

def side.pick(s: Nt.Side, +ds: List<&2, Bk.Def>, +k: Fn.Key(), +v: Bk.Term, th: Fk.Three(Wa.Tab(Nt.Side.call{}, ds, k, v), Wa.Tab(Nt.Side.tree{}, ds, k, v), Fc.Def.args(Nv.Term.is_fun(v), v), Wp.Def.with(Bw.Book.found(ds), Nv.Def.code.of(Te.of.is_fun(v), Nv.Sigs.of(ds), k, v)), Fe.Names(v))) -> Fk.Keys(Lk.Obj.labels(Wa.Obj(ds, s, Cf.core(k, v))), Fe.Names(v)):
  match s:
    case Nt.Side.call{}:
      (a, _) = th
      +bs = Wa.Blocks(ds, s, Cf.core(k, v))
      %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(bs), Sl.Blocks.each(bs), Pe.side(s, Wa.Tab(s, ds, k, v), Pl.Def.args(Cf.core(k, v)), Wp.Def.with(Bw.Book.found(ds), Cf.code.of(ds, k, v)))) : Fk.Keys(Lk.Obj.labels(Ob.Obj.of(_)), Fe.Names(v))
      a
    case Nt.Side.value{}:
      (_, r) = th
      (a, _) = r
      +bs = Wa.Blocks(ds, s, Cf.core(k, v))
      %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(bs), Sl.Blocks.each(bs), Pe.side(s, Wa.Tab(s, ds, k, v), Pl.Def.args(Cf.core(k, v)), Wp.Def.with(Bw.Book.found(ds), Cf.code.of(ds, k, v)))) : Fk.Keys(Lk.Obj.labels(Ob.Obj.of(_)), Fe.Names(v))
      a
    case Nt.Side.tree{}:
      (_, r) = th
      (_, a) = r
      +bs = Wa.Blocks(ds, s, Cf.core(k, v))
      %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(bs), Sl.Blocks.each(bs), Pe.side(s, Wa.Tab(s, ds, k, v), Pl.Def.args(Cf.core(k, v)), Wp.Def.with(Bw.Book.found(ds), Cf.code.of(ds, k, v)))) : Fk.Keys(Lk.Obj.labels(Ob.Obj.of(_)), Fe.Names(v))
      a

def Parts.keys(ps: List<&2, Nb.Part>, +ys: Fn.Keys()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Nb.Part{_, o}, rest}:
      K.P2(Fk.Keys(Lk.Obj.labels(o), ys), Parts.keys(rest, ys))

def items.keys(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, +r: List<&2, Nb.Part>, h: It.All(ds, qs), hr: Parts.keys(r, Fk.Pre(Longs(ds)))) -> Parts.keys(Wb.Items.parts(qs, r), Fk.Pre(Longs(ds))):
  match qs:
    case Nil{}:
      hr
    case Con{H.Item{+s, +k, +v}, +rest}:
      (x, a) = h
      +t2 = Ws.Seen.obj(v)
      +t1 = Fk.Pre(Longs(ds))
      items.keys(rest, ds, Con{Nb.Part{Nt.Home.def{s, k}, t2}, r}, a, ({\{Some: +v2 => e2 => \{Tuple: _ => i => (%Equal.sym(Ob.Obj, t2, Wa.Obj(ds, s, Cf.core(k, v2)), i) : Fk.Keys(Lk.Obj.labels(_), t1); Fk.keys.sub(Lk.Obj.labels(Wa.Obj(ds, s, Cf.core(k, v2))), Fe.Names(v2), t1, sub.trans(Fe.Names(v2), Fk.Pre(Fk.Long.names(v2, Nil{})), t1, ({==}, ({==}, Fk.names.sub(v2, Nil{}, Nil{}, Unit{}))), sub.cat(Fk.Fixed(), Fk.Long.names(v2, Nil{}), Longs(ds), get.sub(ds, k, v2, e2))), side.pick(s, ds, k, v2, keys.with(Bw.Book.found(ds), Nv.Term.is_fun(v2), Nv.Term.arity(v2), Nv.Sigs.of(ds), Wa.Tab(Nt.Side.call{}, ds, k, v2), Wa.Tab(Nt.Side.tree{}, ds, k, v2), k, v2)))); \{}}; \{None: e2 => x2 => Empty.absurd(Fk.Keys(Lk.Obj.labels(t2), t1), x2); \{}}} : @q2: Maybe<Bk.Term> -> @e2: {Gh.bod(El.Book.get(ds, k)) == q2 : Maybe<Bk.Term>} -> @x2: It.Its.if(q2, ds, s, k, t2) -> Fk.Keys(Lk.Obj.labels(t2), t1)}(Gh.bod(El.Book.get(ds, k)), {==}, x), hr))

def in.mem(xs: Fn.Keys(), +k: Fn.Key(), h: Fn.In(xs, k)) -> K.Yes(La.Mem(xs, k)):
  match xs:
    case Nil{}:
      K.ff(K.Yes(False{}), h)
    case Con{+x, +rest}:
      By.bool.of(Sd.Name.is_eq(x, k), b => @h2: K.Yes(Bool.or(b, Sd.Names.has(rest, k))) -> K.Yes(Bool.or(Cmp.is_eq(Lk.Name.cmp(k, x)), La.Mem(rest, k))), e => h2 => (%Np.name.eq(x, k, e) : K.Yes(Bool.or(Cmp.is_eq(Lk.Name.cmp(_, x)), La.Mem(rest, _))); %Equal.sym(Cmp, Lk.Name.cmp(x, x), EQ{}, O.name.refl(x)) : K.Yes(Bool.or(Cmp.is_eq(_), La.Mem(rest, x))); {==}), e => h2 => Bo.or.r(Cmp.is_eq(Lk.Name.cmp(k, x)), La.Mem(rest, k), in.mem(rest, k, h2)))(h)

def mem.cat.l(xs: La.Names(), +ys: La.Names(), +k: La.Name(), h: K.Yes(La.Mem(xs, k))) -> K.Yes(La.Mem(Fk.Cat(xs, ys), k)):
  match xs:
    case Nil{}:
      K.ff(K.Yes(La.Mem(ys, k)), h)
    case Con{+x, +rest}:
      K.or_map(Cmp.is_eq(Lk.Name.cmp(k, x)), La.Mem(rest, k), La.Mem(Fk.Cat(rest, ys), k), h, q => mem.cat.l(rest, ys, k, q))

def mem.cat.r(xs: La.Names(), +ys: La.Names(), +k: La.Name(), h: K.Yes(La.Mem(ys, k))) -> K.Yes(La.Mem(Fk.Cat(xs, ys), k)):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      Bo.or.r(Cmp.is_eq(Lk.Name.cmp(k, x)), La.Mem(Fk.Cat(rest, ys), k), mem.cat.r(rest, ys, k, h))

def cat.assoc(xs: La.Names(), +ys: La.Names(), +zs: La.Names()) -> {Fk.Cat(Fk.Cat(xs, ys), zs) == Fk.Cat(xs, Fk.Cat(ys, zs)) : La.Names()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %cat.assoc(rest, ys, zs) : {Con{x, Fk.Cat(Fk.Cat(rest, ys), zs)} == Con{x, _} : La.Names()}
      {==}

def more.of(t: Few.Tab(), +r: La.Ops()) -> {La.Of(La.More(t, r)) == Fk.Cat(La.Of(La.More(t, Nil{})), La.Of(r)) : La.Names()}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      +a = La.Of(La.More(hi, Nil{}))
      +b = La.Of(La.More(lo, Nil{}))
      +t1 = Fk.Cat(b, Con{k, Nil{}})
      +c = La.Of(r)
      +q1 = {Con{La.Op.more{k}, Nil{}} : La.Ops()}
      +t3 = La.More(lo, q1)
      +r1 = {Con{La.Op.more{k}, r} : La.Ops()}
      +t4 = La.More(lo, r1)
      -t2 = La.Of(La.More(hi, t4))
      +e1 = Equal.trans(La.Names(), t2, Fk.Cat(a, La.Of(t4)), Fk.Cat(a, Fk.Cat(b, Con{k, c})),
              more.of(hi, t4), (%more.of(lo, r1) : {Fk.Cat(a, La.Of(t4)) == Fk.Cat(a, _) : La.Names()}; {==}))
      +e2 = Equal.trans(La.Names(), La.Of(La.More(hi, t3)), Fk.Cat(a, La.Of(t3)), Fk.Cat(a, t1),
              more.of(hi, t3), (%more.of(lo, q1) : {Fk.Cat(a, La.Of(t3)) == Fk.Cat(a, _) : La.Names()}; {==}))
      %Equal.sym(La.Names(), La.Of(La.More(hi, t3)), Fk.Cat(a, t1), e2) : {t2 == Fk.Cat(_, c) : La.Names()}
      %Equal.sym(La.Names(), Fk.Cat(Fk.Cat(a, t1), c), Fk.Cat(a, Fk.Cat(t1, c)), cat.assoc(a, t1, c)) : {t2 == _ : La.Names()}
      %Equal.sym(La.Names(), Fk.Cat(t1, c), Fk.Cat(b, Con{k, c}), cat.assoc(b, Con{k, Nil{}}, c)) : {t2 == Fk.Cat(a, _) : La.Names()}
      e1

def within.more(t: Few.Tab(), +r: La.Ops(), +pre: La.Names(), +ys: Fn.Keys(), g: Fk.Keys(t, ys), h: Lb.Within(La.Of(r), Fk.Cat(pre, ys))) -> Lb.Within(La.Of(La.More(t, r)), Fk.Cat(pre, ys)):
  match t:
    case Nm.Trie.empty{}:
      h
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      (gk, gr) = g
      (glo, ghi) = gr
      within.more(hi, La.More(lo, Con{La.Op.more{k}, r}), pre, ys, ghi, within.more(lo, Con{La.Op.more{k}, r}, pre, ys, glo, (mem.cat.r(pre, ys, k, in.mem(ys, k, gk)), h)))

def parts.within(ps: List<&2, Nb.Part>, +r: La.Ops(), +pre: La.Names(), +ys: Fn.Keys(), h: Parts.keys(ps, ys), hr: Lb.Within(La.Of(r), Fk.Cat(pre, ys))) -> Lb.Within(La.Of(Fi.Parts.ops(ps, r)), Fk.Cat(pre, ys)):
  match ps:
    case Nil{}:
      hr
    case Con{Nb.Part{_, +o}, +rest}:
      (ho, hrest) = h
      parts.within(rest, La.More(Lk.Obj.labels(o), r), pre, ys, hrest, within.more(Lk.Obj.labels(o), r, pre, ys, ho, hr))

def within.cat(xs: La.Names(), +ys: La.Names(), +zs: La.Names(), h1: Lb.Within(xs, zs), h2: Lb.Within(ys, zs)) -> Lb.Within(Fk.Cat(xs, ys), zs):
  match xs:
    case Nil{}:
      h2
    case Con{_, +rest}:
      (hx, hrest) = h1
      (hx, within.cat(rest, ys, zs, hrest, h2))

def within.more.l(xs: La.Names(), +y: La.Name(), +ys: La.Names(), h: Lb.Within(xs, ys)) -> Lb.Within(xs, Con{y, ys}):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (hx, hrest) = h
      (Bo.or.r(Cmp.is_eq(Lk.Name.cmp(x, y)), La.Mem(ys, x), hx), within.more.l(rest, y, ys, hrest))

def within.self(xs: La.Names()) -> Lb.Within(xs, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      ((%Equal.sym(Cmp, Lk.Name.cmp(x, x), EQ{}, O.name.refl(x)) : K.Yes(Bool.or(Cmp.is_eq(_), La.Mem(rest, x))); {==}), within.more.l(rest, x, rest, within.self(rest)))

def within.cat.l(xs: La.Names(), +ys: La.Names(), +zs: La.Names(), h: Lb.Within(xs, ys)) -> Lb.Within(xs, Fk.Cat(ys, zs)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (hx, hrest) = h
      (mem.cat.l(ys, zs, x, hx), within.cat.l(rest, ys, zs, hrest))

def mem.within(xs: La.Names(), +ys: La.Names(), +k: La.Name(), w: Lb.Within(xs, ys), h: K.Yes(La.Mem(xs, k))) -> K.Yes(La.Mem(ys, k)):
  match xs:
    case Nil{}:
      K.ff(K.Yes(La.Mem(ys, k)), h)
    case Con{+x, +rest}:
      (hx, hrest) = w
      By.bool.of(Cmp.is_eq(Lk.Name.cmp(k, x)), b => @h2: K.Yes(Bool.or(b, La.Mem(rest, k))) -> K.Yes(La.Mem(ys, k)), eb => h2 => (%Equal.sym(La.Name(), k, x, Swalk_s.name.eq(k, x, W.is_eq.cmp(Lk.Name.cmp(k, x), eb))) : K.Yes(La.Mem(ys, _)); hx), eb => h2 => mem.within(rest, ys, k, hrest, h2))(h)

def within.trans(xs: La.Names(), +ys: La.Names(), +zs: La.Names(), h1: Lb.Within(xs, ys), +h2: Lb.Within(ys, zs)) -> Lb.Within(xs, zs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (hx, hrest) = h1
      (mem.within(ys, zs, x, h2, hx), within.trans(rest, ys, zs, hrest, h2))
