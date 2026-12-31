# flat: the law few
# =================
#
# The calls of a function are one block, its value one for each argument, and its code has
# four blocks more than functions. The first two name Q0 and Q1 at most, and the third the
# labels of its body too.

import Base
import ../../tuning.bend as Tune
import ../../../../Book/impl.bend as Bk
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/plain.bend as Pl
import ../../../../Compiler/Flat/proofs/plain_each.bend as Pe
import ../../../../Compiler/Flat/proofs/few_names.bend as N
import ./few_object.bend as O
import ../../../../Compiler/Flat/proofs/few_select.bend as S
import ../../../../Compiler/Flat/proofs/few_flat.bend as F
import ../../../../Compiler/Flat/proofs/few_code.bend as C
import ../../../../Compiler/Flat/proofs/few_defs.bend as D
import ../../../../Compiler/Flat/proofs/few_naive.bend as R
import ../../../../Compiler/Flat/proofs/few_terms.bend as T
import ../../../../Compiler/Flat/proofs/few_sums.bend as M
import ./plain.bend as Pla
import ./few_select.bend as Few
import ./spec.bend as prs
import ../../../../Shared/proofs/nums.bend as Nu

# Objects
# -------

# at most f functions and l labels
def Light(+w: Pl.Weight, +f: Nat, +l: Nat) -> Data:
  K.P2({Nat.is_le(O.Weight.funs(w), f) == True{} : Bool}, {Nat.is_le(O.Weight.labs(w), l) == True{} : Bool})

def Of(+bs: C.Bks()) -> Pl.Weight:
  Pla.Obj.weight(Ob.Obj.of(Sl.Blocks.each(bs)))

def obj(+bs: C.Bks(), +xs: N.Keys(), +m: Nat, h: C.Few(bs, xs, m)) -> Light(Of(bs), m, M.Len(xs)):
  (i, j) = h
  +fs = Sl.Blocks.each(bs)
  ((%Equal.sym(Nat, O.Weight.funs(Of(bs)), C.Len(bs), Equal.trans(Nat, O.Weight.funs(Of(bs)), List.length(&2, Nt.Fun, fs), C.Len(bs), O.funs(fs), S.funs.count(bs))) : {Nat.is_le(_, m) == True{} : Bool}; j : {Nat.is_le(O.Weight.funs(Of(bs)), m) == True{} : Bool}), O.labs(fs, xs, Few.funs(bs, xs, i)))

def sum.le(+x: Nat, +y: Nat, +z: Nat, +a: Nat, +b: Nat, +c: Nat, +n: Nat, +h: {Nat.is_le(x, a) == True{} : Bool}, +g: {Nat.is_le(y, b) == True{} : Bool}, +i: {Nat.is_le(z, c) == True{} : Bool}, j: {Nat.is_le(Nat.mul(2n, Nat.add(a, Nat.add(b, c))), n) == True{} : Bool}) -> {Nat.is_le(Nat.mul(2n, Nat.add(x, Nat.add(y, z))), n) == True{} : Bool}:
  L.lin([x, y, z, a, b, c, n], L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.C{0n}}}, L.V{6n}, [L.F{L.V{0n}, L.V{3n}}, L.F{L.V{0n}, L.V{3n}}, L.F{L.V{1n}, L.V{4n}}, L.F{L.V{1n}, L.V{4n}}, L.F{L.V{2n}, L.V{5n}}, L.F{L.V{2n}, L.V{5n}}, L.F{L.P{L.P{L.V{3n}, L.P{L.V{4n}, L.V{5n}}}, L.P{L.P{L.V{3n}, L.P{L.V{4n}, L.V{5n}}}, L.C{0n}}}, L.V{6n}}], (h, (h, (g, (g, (i, (i, (j, Unit{}))))))), {==})

def sum.four(+x: Nat, +y: Nat, +z: Nat, +a: Nat, +b: Nat, +c: Nat, +n: Nat, +h: {Nat.is_le(x, a) == True{} : Bool}, +g: {Nat.is_le(y, b) == True{} : Bool}, +i: {Nat.is_le(z, c) == True{} : Bool}, j: {Nat.is_le(Nat.mul(4n, Nat.add(a, Nat.add(b, c))), n) == True{} : Bool}) -> {Nat.is_le(Nat.mul(4n, Nat.add(x, Nat.add(y, z))), n) == True{} : Bool}:
  L.lin([x, y, z, a, b, c, n], L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.C{0n}}}}}, L.V{6n}, [L.F{L.V{0n}, L.V{3n}}, L.F{L.V{0n}, L.V{3n}}, L.F{L.V{0n}, L.V{3n}}, L.F{L.V{0n}, L.V{3n}}, L.F{L.V{1n}, L.V{4n}}, L.F{L.V{1n}, L.V{4n}}, L.F{L.V{1n}, L.V{4n}}, L.F{L.V{1n}, L.V{4n}}, L.F{L.V{2n}, L.V{5n}}, L.F{L.V{2n}, L.V{5n}}, L.F{L.V{2n}, L.V{5n}}, L.F{L.V{2n}, L.V{5n}}, L.F{L.P{L.P{L.V{3n}, L.P{L.V{4n}, L.V{5n}}}, L.P{L.P{L.V{3n}, L.P{L.V{4n}, L.V{5n}}}, L.P{L.P{L.V{3n}, L.P{L.V{4n}, L.V{5n}}}, L.P{L.P{L.V{3n}, L.P{L.V{4n}, L.V{5n}}}, L.C{0n}}}}}, L.V{6n}}], (h, (h, (h, (h, (g, (g, (g, (g, (i, (i, (i, (i, (j, Unit{}))))))))))))), {==})

def sum(a: Pl.Weight, b: Pl.Weight, c: Pl.Weight, +n: Nat, +f1: Nat, +f2: Nat, +f3: Nat, +l1: Nat, +l2: Nat, +l3: Nat, x: Light(a, f1, l1), y: Light(b, f2, l2), z: Light(c, f3, l3),
  g: {Nat.is_le(Nat.mul(2n, Nat.add(f1, Nat.add(f2, f3))), n) == True{} : Bool}, h: {Nat.is_le(Nat.mul(4n, Nat.add(l1, Nat.add(l2, l3))), n) == True{} : Bool}) -> {Pl.Weight.is_few(Pl.Weight.add(a, Pl.Weight.add(b, c)), n) == True{} : Bool}:
  match a b c:
    case Pl.Weight{+p1, _, +q1} Pl.Weight{+p2, _, +q2} Pl.Weight{+p3, _, +q3}:
      (x1, x2) = x
      (y1, y2) = y
      (z1, z2) = z
      K.and.i(Nat.is_le(Nat.mul(2n, Nat.add(p1, Nat.add(p2, p3))), n), Nat.is_le(Nat.mul(4n, Nat.add(q1, Nat.add(q2, q3))), n), sum.le(p1, p2, p3, f1, f2, f3, n, x1, y1, z1, g), sum.four(q1, q2, q3, l1, l2, l3, n, x2, y2, z2, h))

# Bodies
# ------

def Quans() -> N.Keys():
  [Cd.Name.quan(True{}), Cd.Name.quan(False{})]

# the labels that the code of a def of the body v may name
def Names(+v: Bk.Term) -> N.Keys():
  Con{Cd.Name.quan(True{}), Con{Cd.Name.quan(False{}), M.Term.names(v, Nil{})}}

def names.quans(+v: Bk.Term) -> S.Quans(Names(v)):
  Tuple{{==}, {==}}

def names.only(+v: Bk.Term) -> T.Term.only(v, Names(v)):
  +xs = M.Term.names(v, Nil{})
  +q1 = Cd.Name.quan(True{})
  +q2 = Cd.Name.quan(False{})
  K.p2.fst(T.Term.only(v, Names(v)), N.Sub(Nil{}, Names(v)), M.only(v, Nil{}, Names(v), N.sub.more(xs, q1, Con{q2, xs}, N.sub.more(xs, q2, xs, N.sub.refl(xs)))))

def out.code(o: Nv.Out, -ds: List<&2, Nv.Pend>, -xs: N.Keys(), -cap: Nat, h: R.Res(o, ds, xs, cap)) -> R.Good(Nv.Out.code(o), xs, Nat.add(R.Wait(ds), cap)):
  match o:
    case Nv.Out{_, _, _, _, _}:
      (i, _) = h
      i

def Body(+sg: Nm.Trie<Nv.Sig>, +k: N.Key(), +v: Bk.Term, +ds: List<&2, Nv.Pend>) -> Cd.Code:
  Nv.Out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, ds))

def body(+sg: Nm.Trie<Nv.Sig>, +k: N.Key(), +v: Bk.Term, +ds: List<&2, Nv.Pend>) -> R.Good(Body(sg, k, v, ds), Names(v), Nat.add(R.Wait(ds), T.Cap(v))):
  out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, ds), ds, Names(v), T.Cap(v), T.term(sg, v, Nil{}, Some{k}, None{}, ds, Names(v), names.quans(v), names.only(v)))

# Sums
# ----

# f: the functions of the code; c: its Cap; m: the Lams and Mats; s: the size of the body
def fun.funs(+a: Nat, +f: Nat, +c: Nat, +m: Nat, +s: Nat, +n: Nat, +ha: {Nat.is_le(a, 1n+m) == True{} : Bool}, hf: {Nat.is_le(1n+Nat.add(f, f), 2n+c) == True{} : Bool}, hc: {Nat.is_le(Nat.add(c, Nat.add(m, m)), s) == True{} : Bool}, hn: {Nat.is_le(21n+s, n) == True{} : Bool}) -> {Nat.is_le(Nat.mul(2n, Nat.add(1n, Nat.add(a, 4n+f))), n) == True{} : Bool}:
  L.lin([a, f, c, m, s, n], L.P{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.C{4n}, L.V{1n}}}}, L.P{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.C{4n}, L.V{1n}}}}, L.C{0n}}}, L.V{5n}, [L.F{L.V{0n}, L.P{L.C{1n}, L.V{3n}}}, L.F{L.V{0n}, L.P{L.C{1n}, L.V{3n}}}, L.F{L.P{L.C{1n}, L.P{L.V{1n}, L.V{1n}}}, L.P{L.C{2n}, L.V{2n}}}, L.F{L.P{L.V{2n}, L.P{L.V{3n}, L.V{3n}}}, L.V{4n}}, L.F{L.P{L.C{Nu.n21()}, L.V{4n}}, L.V{5n}}], (ha, (ha, (hf, (hc, (hn, Unit{}))))), {==})

def fun.labs(+l: Nat, +s: Nat, +n: Nat, h: {Nat.is_le(3n+M.Four(l), Nat.add(s, 0n)) == True{} : Bool}, hn: {Nat.is_le(21n+s, n) == True{} : Bool}) -> {Nat.is_le(Nat.mul(4n, Nat.add(2n, Nat.add(2n, 2n+l))), n) == True{} : Bool}:
  L.lin([l, s, n], L.P{L.P{L.C{2n}, L.P{L.C{2n}, L.P{L.C{2n}, L.V{0n}}}}, L.P{L.P{L.C{2n}, L.P{L.C{2n}, L.P{L.C{2n}, L.V{0n}}}}, L.P{L.P{L.C{2n}, L.P{L.C{2n}, L.P{L.C{2n}, L.V{0n}}}}, L.P{L.P{L.C{2n}, L.P{L.C{2n}, L.P{L.C{2n}, L.V{0n}}}}, L.C{0n}}}}}, L.V{2n}, [L.F{L.P{L.C{3n}, L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}}, L.P{L.V{1n}, L.C{0n}}}, L.F{L.P{L.C{Nu.n21()}, L.V{1n}}, L.V{2n}}], (h, (hn, Unit{})), {==})

def run.funs(+f: Nat, +c: Nat, +m: Nat, +s: Nat, +n: Nat, hf: {Nat.is_le(1n+Nat.add(f, f), c) == True{} : Bool}, hc: {Nat.is_le(Nat.add(c, Nat.add(m, m)), s) == True{} : Bool}, hn: {Nat.is_le(21n+s, n) == True{} : Bool}) -> {Nat.is_le(Nat.mul(2n, Nat.add(1n+f, Nat.add(0n, 0n))), n) == True{} : Bool}:
  L.lin([f, c, m, s, n], L.P{L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{0n}, L.C{0n}}}, L.P{L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{0n}, L.C{0n}}}, L.C{0n}}}, L.V{4n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{0n}}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.P{L.V{2n}, L.V{2n}}}, L.V{3n}}, L.F{L.P{L.C{Nu.n21()}, L.V{3n}}, L.V{4n}}], (hf, (hc, (hn, Unit{}))), {==})

def run.labs(+l: Nat, +s: Nat, +n: Nat, h: {Nat.is_le(3n+M.Four(l), Nat.add(s, 0n)) == True{} : Bool}, hn: {Nat.is_le(21n+s, n) == True{} : Bool}) -> {Nat.is_le(Nat.mul(4n, Nat.add(2n+l, Nat.add(0n, 0n))), n) == True{} : Bool}:
  L.lin([l, s, n], L.P{L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.C{0n}, L.C{0n}}}, L.P{L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.C{0n}, L.C{0n}}}, L.P{L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.C{0n}, L.C{0n}}}, L.P{L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.C{0n}, L.C{0n}}}, L.C{0n}}}}}, L.V{2n}, [L.F{L.P{L.C{3n}, L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}}, L.P{L.V{1n}, L.C{0n}}}, L.F{L.P{L.C{Nu.n21()}, L.V{1n}}, L.V{2n}}], (h, (hn, Unit{})), {==})

# Defs
# ----

# ns: what the calls know of the defs of the book; nt: what the code of the case tree knows
def Sides(+ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>, +c: Cd.Def) -> Pl.Weight:
  Pl.Weight.add(Of(Fa.Def.call(ns, ds, c)), Pl.Weight.add(Of(Fa.Def.value(ds, c)), Of(Fa.Def.tree(nt, c))))

def value(+ds: List<&2, Bool>, +k: N.Key(), -d: Bool, -c: Cd.Code) -> C.Few(Fa.Def.value(ds, Cd.Def.fun{k, d, c}), Quans(), List.length(&2, Bool, ds)):
  (D.value.only(ds, k, 0n, ds, Quans(), D.quans(ds, Quans(), ({==}, {==}))), L.le.eq(C.Len(Fa.Vals.blocks(ds, k, 0n, ds)), List.length(&2, Bool, ds), D.value.len(ds, k, 0n, ds)))

def fun(-g: Nat, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: N.Key(), +v: Bk.Term, +ds: List<&2, Bool>, +n: Nat, ha: {Nat.is_le(List.length(&2, Bool, ds), 1n+M.Arms(v)) == True{} : Bool}, +hn: {Nat.is_le(21n+M.Size(v), n) == True{} : Bool}) ->
  {Pl.Weight.is_few(Sides(ns, nt, ds, Nv.Def.code.of(Nv.Sig.fun{g}, sg, k, v)), n) == True{} : Bool}:
  +d = Nv.Term.is_dead_fun(v)
  +c = Body(sg, k, v, [Nv.Pend.arg{False{}}])
  +w = {Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.loc{0n}, Cd.Atom.loc{0n}], c} : Cd.Code}
  +f = F.Code.funs(c)
  +a = List.length(&2, Bool, ds)
  +l = M.Len(M.Term.names(v, Nil{}))
  +b = body(sg, k, v, [Nv.Pend.arg{False{}}])
  sum(Of(Fa.Def.call(ns, ds, Cd.Def.fun{k, d, w})), Of(Fa.Def.value(ds, Cd.Def.fun{k, d, w})), Of(Fa.Def.tree(nt, Cd.Def.fun{k, d, w})), n, 1n, a, 4n+f, 2n, 2n, 2n+l,
    obj(Fa.Def.call(ns, ds, Cd.Def.fun{k, d, w}), Quans(), 1n, D.call(ns, ds, k, d, w, Quans(), D.quans(ds, Quans(), ({==}, {==})))), obj(Fa.Def.value(ds, Cd.Def.fun{k, d, w}), Quans(), a, value(ds, k, d, w)),
    obj(Fa.Def.tree(nt, Cd.Def.fun{k, d, w}), Names(v), 4n+f, D.tree(nt, k, d, w, Names(v), names.quans(v), K.p2.fst(F.Code.only(c, Names(v)), {Nat.is_le(1n+Nat.add(f, f), 2n+T.Cap(v)) == True{} : Bool}, b))),
    fun.funs(a, f, T.Cap(v), M.Arms(v), M.Size(v), n, ha, R.good.le(c, Names(v), 2n+T.Cap(v), b), M.cap(v), hn), fun.labs(l, M.Size(v), n, M.room(v, Nil{}), hn))

def run.only(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +k: N.Key(), +v: Bk.Term) -> C.Few(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Body(sg, k, v, Nil{})}}), Names(v), 1n+F.Code.funs(Body(sg, k, v, Nil{}))):
  +c = Body(sg, k, v, Nil{})
  +f = F.Code.funs(c)
  D.run(ns, k, Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], c}, Names(v), K.p2.fst(F.Code.only(c, Names(v)), {Nat.is_le(1n+Nat.add(f, f), T.Cap(v)) == True{} : Bool}, body(sg, k, v, Nil{})))

def run(+sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: N.Key(), +v: Bk.Term, +n: Nat, +hn: {Nat.is_le(21n+M.Size(v), n) == True{} : Bool}) -> {Pl.Weight.is_few(Sides(ns, nt, Nil{}, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v)), n) == True{} : Bool}:
  +c = Body(sg, k, v, Nil{})
  +w = {Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], c} : Cd.Code}
  +f = F.Code.funs(c)
  +l = M.Len(M.Term.names(v, Nil{}))
  +b = body(sg, k, v, Nil{})
  sum(Of(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, w})), Of(Nil{}), Of(Nil{}), n, 1n+f, 0n, 0n, 2n+l, 0n, 0n,
    obj(Fa.Def.call(ns, Nil{}, Cd.Def.run{k, w}), Names(v), 1n+f, run.only(sg, ns, k, v)), ({==}, {==}), ({==}, {==}),
    run.funs(f, T.Cap(v), M.Arms(v), M.Size(v), n, R.good.le(c, Names(v), T.Cap(v), b), M.cap(v), hn), run.labs(l, M.Size(v), n, M.room(v, Nil{}), hn))

def any(takes: Bool, a: Maybe<&2, Nat>, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +nt: Nm.Trie<Fc.Info>, +k: N.Key(), +v: Bk.Term, +n: Nat, +hn: {Nat.is_le(21n+M.Size(v), n) == True{} : Bool}) ->
  {Pl.Weight.is_few(Sides(ns, nt, Fc.Def.args(takes, v), Nv.Def.code.of(Nv.Sig.of(takes, a), sg, k, v)), n) == True{} : Bool}:
  match takes a:
    case True{} Some{1n+(+m)}:
      fun(Nat.min(1n+m, Nv.Sig.limit()), sg, ns, nt, k, v, Fc.Def.args(True{}, v), n, M.args(True{}, v), hn)
    case True{} Some{0n}:
      fun(1n, sg, ns, nt, k, v, Fc.Def.args(True{}, v), n, M.args(True{}, v), hn)
    case True{} None{}:
      fun(1n, sg, ns, nt, k, v, Fc.Def.args(True{}, v), n, M.args(True{}, v), hn)
    case False{} _:
      run(sg, ns, nt, k, v, n, hn)

def W(+fs: List<&2, Nt.Fun>) -> Pl.Weight:
  Pla.Obj.weight(Ob.Obj.of(fs))

def funs.few(+a: C.Bks(), +b: C.Bks(), +c: C.Bks(), +n: Nat, +ea: Pe.Same(~Tune.limits(), a), +eb: Pe.Same(~Tune.limits(), b), +ec: Pe.Same(~Tune.limits(), c), h: {Pl.Weight.is_few(Pl.Weight.add(Of(a), Pl.Weight.add(Of(b), Of(c))), n) == True{} : Bool}) ->
  {Pl.Weight.is_few(Pl.Weight.add(W(Sl.Home.funs(~Tune.limits(), a)), Pl.Weight.add(W(Sl.Home.funs(~Tune.limits(), b)), W(Sl.Home.funs(~Tune.limits(), c)))), n) == True{} : Bool}:
  %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(~Tune.limits(), a), Sl.Blocks.each(a), ea) : {Pl.Weight.is_few(Pl.Weight.add(W(_), Pl.Weight.add(W(Sl.Home.funs(~Tune.limits(), b)), W(Sl.Home.funs(~Tune.limits(), c)))), n) == True{} : Bool}
  %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(~Tune.limits(), b), Sl.Blocks.each(b), eb) : {Pl.Weight.is_few(Pl.Weight.add(Of(a), Pl.Weight.add(W(_), W(Sl.Home.funs(~Tune.limits(), c)))), n) == True{} : Bool}
  %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(~Tune.limits(), c), Sl.Blocks.each(c), ec) : {Pl.Weight.is_few(Pl.Weight.add(Of(a), Pl.Weight.add(Of(b), W(_))), n) == True{} : Bool}
  h

def prs.few(sg, ns, d):
  match d:
    case Bk.Def{+k, +T1, +v, +o}:
      +d0 = {Bk.Def{k, T1, v, o} : Bk.Def}
      funs.few(Pl.Plain.blocks(Nt.Side.call{}, sg, ns, d0), Pl.Plain.blocks(Nt.Side.value{}, sg, ns, d0), Pl.Plain.blocks(Nt.Side.tree{}, sg, ns, d0), Pl.Def.nodes(d0),
        Pe.plain(~Tune.limits(), Nt.Side.call{}, sg, ns, d0), Pe.plain(~Tune.limits(), Nt.Side.value{}, sg, ns, d0), Pe.plain(~Tune.limits(), Nt.Side.tree{}, sg, ns, d0),
        any(Nv.Term.is_fun(v), Nv.Term.arity(v), sg, ns, ns, k, v, Pl.Def.nodes(d0), M.nodes(k, T1, v, o)))
