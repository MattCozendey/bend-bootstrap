# Drive: the names of the first values of a block
# ===============================================
#
# Dr.Tab.first gives the names of the values that a block captured for its environment. In
# a table that is right, each value has one name: so these names stand for values that have
# at most as many words as all that the block captured.

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_kit.bend as Vk
import ./tab_kit.bend as K
import ./tab_less.bend as L
import ./tab_names.bend as N
import ./tab_nat.bend as W
import ./tab_tpl.bend as P
import ./tab_view.bend as Tv
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/lin.bend as L1
import ../../../Shared/proofs/arith.bend as A
import ./code_sym.bend as Scode_s
import ./terms.bend as Te

def one(m: Maybe<&2, Cd.Val>) -> Nat:
  match m:
    case Some{v}:
      W.one(v)
    case None{}:
      0n

# the words of the values from lo to n, without n
def sum(+gs: D.Rho(), +lo: Nat, n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+(+j):
      Nat.add(Sd.Nat.only_if(Nat.is_le(lo, j), one(D.Rho.at(gs, j))), sum(gs, lo, j))

# each of these values is known
def Known(-gs: D.Rho(), +lo: Nat, n: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+(+j):
      K1.P2(K1.Data.if(Nat.is_le(lo, j), Sigma<&2, &2, Cd.Val, v => R.Is(D.Rho.at(gs, j), v)>, Unit), Known(gs, lo, j))

# Tables that are right
# ---------------------

# a table of 1+p names that is right, taken apart at its last name e: it is the last value, or not built
def right.use(e: Maybe<&2, Dr.Ent>, +es: Dr.Ix, +p: Nat, +n: Nat, -G: Maybe<&2, Dr.Ent> -> Nat -> Type, +h: K1.Yes(D.Ent.right(e, es, p, n, j => D.Ents.are_right(es, p, j))),
  f: @+j: Nat -> @+so: Dr.Sort -> @+k: D.Yes.are_right(es, p, j) -> G(Some{Te.Ent.loc(j, so)}, 1n+j),
  g: @+nd: Dr.Node -> @+so: Dr.Sort -> @+a: K1.Yes(Dr.Sort.is_eq(so, Dr.Node.sort(nd, so, Dr.Tab{es, p, n}))) -> @+k: D.Yes.are_right(es, p, n) -> G(Some{Dr.Ent{None{}, nd, so, None{}}}, n)) -> G(e, n):
  match e:
    case Some{Dr.Ent{Some{Fl.Atom.loc{+j}}, Dr.Node.any{}, +so, None{}}}:
      %Equal.sym(Nat, n, 1n+j, K1.eq.nat(n, 1n+j, K1.and.l(Nat.is_eq(n, 1n+j), D.Ents.are_right(es, p, j), h))) : G(e, _)
      f(j, so, K1.and.r(Nat.is_eq(n, 1n+j), D.Ents.are_right(es, p, j), h))
    case Some{Dr.Ent{None{}, +nd, +so, None{}}}:
      +t1 = Dr.Sort.is_eq(so, Dr.Node.sort(nd, so, Dr.Tab{es, p, n}))
      g(nd, so, K1.and.l(t1, D.Ents.are_right(es, p, n), h), K1.and.r(t1, D.Ents.are_right(es, p, n), h))
    case None{}:
      K1.ff(G(e, n), h)
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.any{}, _, Some{_}}}:
      K1.ff(G(e, n), h)
    case Some{Dr.Ent{None{}, _, _, Some{_}}}:
      K1.ff(G(e, n), h)
    case Some{Dr.Ent{Some{Fl.Atom.imm{_}}, _, _, _}}:
      K1.ff(G(e, n), h)
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.tup{_, _, _}, _, _}}:
      K1.ff(G(e, n), h)
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.row{_}, _, _}}:
      K1.ff(G(e, n), h)
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.ctor{_, _}, _, _}}:
      K1.ff(G(e, n), h)
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.norm{_}, _, _}}:
      K1.ff(G(e, n), h)
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.view{_, _}, _, _}}:
      K1.ff(G(e, n), h)
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.two{_, _, _}, _, _}}:
      K1.ff(G(e, n), h)
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.fun{_, _, _}, _, _}}:
      K1.ff(G(e, n), h)
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.pap{_, _, _}, _, _}}:
      K1.ff(G(e, n), h)
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.exp{_, _}, _, _}}:
      K1.ff(G(e, n), h)
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.part{_, _, _}, _, _}}:
      K1.ff(G(e, n), h)
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.rest{_, _}, _, _}}:
      K1.ff(G(e, n), h)
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.tail{_, _, _}, _, _}}:
      K1.ff(G(e, n), h)
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.open{_}, _, _}}:
      K1.ff(G(e, n), h)
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.prim{_, _, _}, _, _}}:
      K1.ff(G(e, n), h)
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.pick{_, _, _, _, _}, _, _}}:
      K1.ff(G(e, n), h)

# the list of es has as many entries as m says
def right.length(+es: Dr.Ix, m: Nat, -n: Nat, -h: D.Yes.are_right(es, m, n)) -> {m == D.length.of2(es, m) : Nat}:
  Tv.list.length(es, m)

# The names of the first values
# -----------------------------

# the names ss stand for values with at most w words
def Few(-kd: List<&2, Cd.Def>, -p: D.Rho(), -ss: List<&2, Dr.Sym>, -w: Nat) -> Data:
  Sigma<&2, &2, Cd.Val, zs => K1.P2(R.Is(D.Syms.den(kd, p, ss), zs), W.Le(W.cost(zs), w))>

def few.more(+kd: List<&2, Cd.Def>, +p: D.Rho(), +q: D.Rho(), +l: L.Less(p, q), +ss: List<&2, Dr.Sym>, +w: Nat, +w2: Nat, m: W.Le(w, w2), h: Few(kd, p, ss, w)) -> Few(kd, q, ss, w2):
  (+zs, (d, k)) = h
  (zs, (L.syms(kd, p, q, l, ss, zs, d), K1.le.trans(W.cost(zs), w, w2, k, m)))

# the name i, which is the last one and stands for the value j, when it is one of these values
def first.if(b: Bool, c: Bool, +i: Nat, +F: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +gs: D.Rho(), +j: Nat, +p: D.Rho(), +w: Nat, e: {i == D.Rho.length(p) : Nat}, k: K1.Data.if(b, Sigma<&2, &2, Cd.Val, v => R.Is(D.Rho.at(gs, j), v)>, Unit), h: Few(kd, p, F, w)) ->
  Few(kd, D.Rho.snoc(p, D.Rho.at(gs, j)), Dr.First.if(Bool.and(b, c), i, F), Nat.add(Sd.Nat.only_if(b, one(D.Rho.at(gs, j))), w)):
  match b c:
    case True{} True{}:
      (+v, a0) = k
      (+zs, (d, l)) = h
      +t2 = D.Rho.at(gs, j)
      +t1 = D.Rho.snoc(p, t2)
      +a = {a0 : R.Is(t2, v)}
      (Cd.Val.con{v, zs}, (Scode_s.con.mk(D.Rho.at(t1, i), D.Syms.den(kd, t1, F), v, zs, (%Equal.sym(Nat, i, D.Rho.length(p), e) : R.Is(D.Rho.at(t1, _), v);
            (%a : {D.Rho.at(t1, D.Rho.length(p)) == _ : Maybe<&2, Cd.Val>}; N.rho.last(p, t2))), L.syms(kd, p, t1, N.less.snoc(p, t2), F, zs, d)),
        (%Equal.sym(Maybe<&2, Cd.Val>, t2, Some{v}, a) : W.Le(W.cost(Cd.Val.con{v, zs}), Nat.add(one(_), w));
          W.le.from(W.cost(Cd.Val.con{v, zs}), Nat.add(W.one(v), W.cost(zs)), Nat.add(W.one(v), w), W.entry.add(v, W.own(v), W.cost(zs)), L1.le.sum(W.one(v), W.one(v), W.cost(zs), w, K1.le.refl(W.one(v)), l)))))
    case True{} False{}:
      few.more(kd, p, D.Rho.snoc(p, D.Rho.at(gs, j)), N.less.snoc(p, D.Rho.at(gs, j)), F, w, Nat.add(one(D.Rho.at(gs, j)), w), L1.le.up(one(D.Rho.at(gs, j)), w), h)
    case False{} _:
      few.more(kd, p, D.Rho.snoc(p, D.Rho.at(gs, j)), N.less.snoc(p, D.Rho.at(gs, j)), F, w, w, K1.le.refl(w), h)

def first.den(+es: Dr.Ix, m: Nat, +n: Nat, +kd: List<&2, Cd.Def>, +gs: D.Rho(), +lo: Nat, +hi: Nat, h: D.Yes.are_right(es, m, n), k: Known(gs, lo, n)) ->
  Few(kd, D.Ents.eval(kd, D.Ix.list(es, m), gs), Dr.Ents.first(es, m, lo, hi), sum(gs, lo, n)):
  match m:
    case 0n:
      (Cd.Val.nil{}, ({==}, K1.le.of_zero(sum(gs, lo, n))))
    case 1n+(+p):
      +t2 = Dr.Ents.first(es, p, lo, hi)
      +t1 = D.Ents.eval(kd, D.Ix.list(es, p), gs)
      {right.use(Dr.Ix.get(es, p), es, p, n, e0 => n0 => Known(gs, lo, n0) -> Few(kd, D.Eval.snoc(kd, Tv.Entry(e0), gs, t1), Dr.First.con(Dr.Ent.place.of(e0), p, lo, hi, t2), sum(gs, lo, n0)), h,
        +j => so => i => k0 => {\{Tuple: a2 => b => first.if(Nat.is_le(lo, j), Nat.is_lt(j, hi), p, t2, kd, gs, j, t1, sum(gs, lo, j), (%Equal.sym(Nat, D.Rho.length(t1), D.length.of2(es, p), P.eval.length(D.Ix.list(es, p), kd, gs)) : {p == _ : Nat}; Tv.list.length(es, p)), a2, first.den(es, p, j, kd, gs, lo, hi, i, b)); \{}} : @k2: Known(gs, lo, 1n+j) -> Few(kd, D.Rho.snoc(t1, D.Rho.at(gs, j)), Dr.First.if(Bool.and(Nat.is_le(lo, j), Nat.is_lt(j, hi)), p, t2), sum(gs, lo, 1n+j))}(k0),
        nd => so => a => i => k0 => few.more(kd, t1, D.Rho.snoc(t1, D.Node.den(kd, t1, nd)), N.less.snoc(t1, D.Node.den(kd, t1, nd)),
          t2, sum(gs, lo, n), sum(gs, lo, n), K1.le.refl(sum(gs, lo, n)), first.den(es, p, n, kd, gs, lo, hi, i, k0)))
        : Known(gs, lo, n) -> Few(kd, D.Ents.eval(kd, D.Ix.list(es, 1n+p), gs), Dr.Ents.first(es, 1n+p, lo, hi), sum(gs, lo, n))}(k)

# All values
# ----------

def known.at(ys: Cd.Val, j: Nat, h: K1.Yes(Nat.is_lt(j, D.Rho.length(D.Rho.of(ys))))) -> Sigma<&2, &2, Cd.Val, v => R.Is(D.Rho.at(D.Rho.of(ys), j), v)>:
  match ys j:
    case Cd.Val.con{a, _} 0n:
      (a, {==})
    case Cd.Val.con{_, b} 1n+i:
      known.at(b, i, h)
    case Cd.Val.nil{} i:
      K.lt.zero(Sigma<&2, &2, Cd.Val, v => R.Is(None{}, v)>, i, h)
    case Cd.Val.lab{_} i:
      K.lt.zero(Sigma<&2, &2, Cd.Val, v => R.Is(None{}, v)>, i, h)
    case Cd.Val.rfl{} i:
      K.lt.zero(Sigma<&2, &2, Cd.Val, v => R.Is(None{}, v)>, i, h)
    case Cd.Val.opq{} i:
      K.lt.zero(Sigma<&2, &2, Cd.Val, v => R.Is(None{}, v)>, i, h)
    case Cd.Val.tup{_, _, _} i:
      K.lt.zero(Sigma<&2, &2, Cd.Val, v => R.Is(None{}, v)>, i, h)
    case Cd.Val.fun{_, _, _} i:
      K.lt.zero(Sigma<&2, &2, Cd.Val, v => R.Is(None{}, v)>, i, h)
    case Cd.Val.exp{_, _} i:
      K.lt.zero(Sigma<&2, &2, Cd.Val, v => R.Is(None{}, v)>, i, h)
    case Cd.Val.pap{_, _, _} i:
      K.lt.zero(Sigma<&2, &2, Cd.Val, v => R.Is(None{}, v)>, i, h)

def known.of(+ys: Cd.Val, n: Nat, +h: W.Le(n, D.Rho.length(D.Rho.of(ys)))) -> Known(D.Rho.of(ys), 0n, n):
  match n:
    case 0n:
      Unit{}
    case 1n+(+j):
      ((%Equal.sym(Bool, Nat.is_le(0n, j), True{}, K1.le.of_zero(j)) : K1.Data.if(_, Sigma<&2, &2, Cd.Val, v => R.Is(D.Rho.at(D.Rho.of(ys), j), v)>, Unit); known.at(ys, j, K1.le.lt(j, D.Rho.length(D.Rho.of(ys)), h))),
        known.of(ys, j, K1.le.pred(j, D.Rho.length(D.Rho.of(ys)), h)))

# the same without the first value
def known.up(-g: Maybe<&2, Cd.Val>, -gs: D.Rho(), n: Nat, h: Known(gs, 0n, n)) -> Known(Con{g, gs}, 1n, 1n+n):
  match n:
    case 0n:
      (Unit{}, Unit{})
    case 1n+j:
      (a, b) = h
      (a, known.up(g, gs, j, b))

def known.one(-gs: D.Rho(), n: Nat, h: Known(gs, 0n, n)) -> Known(gs, 1n, n):
  match n:
    case 0n:
      Unit{}
    case 1n+(+j):
      (a, b) = h
      (By.bool(Nat.is_le(1n, j), b2 => K1.Data.if(b2, Sigma<&2, &2, Cd.Val, v => R.Is(D.Rho.at(gs, j), v)>, Unit), (%K1.le.of_zero(j) : K1.Data.if(_, Sigma<&2, &2, Cd.Val, v => R.Is(D.Rho.at(gs, j), v)>, Unit); a), Unit{}), known.one(gs, j, b))

def sum.up(-g: Maybe<&2, Cd.Val>, +gs: D.Rho(), n: Nat) -> {sum(Con{g, gs}, 1n, 1n+n) == sum(gs, 0n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(Nat, Nat, i => Nat.add(Sd.Nat.only_if(Nat.is_le(0n, j), one(D.Rho.at(gs, j))), i), sum(Con{g, gs}, 1n, 1n+j), sum(gs, 0n, j), sum.up(g, gs, j))

def sum.con(+g: Maybe<&2, Cd.Val>, +gs: D.Rho(), n: Nat) -> {sum(Con{g, gs}, 0n, 1n+n) == Nat.add(one(g), sum(gs, 0n, n)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+j):
      +t1 = D.Rho.at(gs, j)
      %Equal.sym(Bool, Nat.is_le(0n, j), True{}, K1.le.of_zero(j)) : {Nat.add(one(t1), sum(Con{g, gs}, 0n, 1n+j)) == Nat.add(one(g), Nat.add(Sd.Nat.only_if(_, one(t1)), sum(gs, 0n, j))) : Nat}
      %Equal.sym(Nat, sum(Con{g, gs}, 0n, 1n+j), Nat.add(one(g), sum(gs, 0n, j)), sum.con(g, gs, j)) : {Nat.add(one(t1), _) == Nat.add(one(g), Nat.add(one(t1), sum(gs, 0n, j))) : Nat}
      K1.add.swap(one(g), one(t1), sum(gs, 0n, j))

def sum.of(ys: Cd.Val) -> W.Le(sum(D.Rho.of(ys), 0n, D.Rho.length(D.Rho.of(ys))), W.cost(ys)):
  match ys:
    case Cd.Val.con{+a, +b}:
      -t1 = Nat.add(W.one(a), sum(D.Rho.of(b), 0n, D.Rho.length(D.Rho.of(b))))
      %Equal.sym(Nat, sum(Con{Some{a}, D.Rho.of(b)}, 0n, 1n+D.Rho.length(D.Rho.of(b))), t1, sum.con(Some{a}, D.Rho.of(b), D.Rho.length(D.Rho.of(b)))) : W.Le(_, W.cost(ys))
      A.le.to(t1, Nat.add(W.one(a), W.cost(b)), W.cost(ys), L1.le.sum(W.one(a), W.one(a), sum(D.Rho.of(b), 0n, D.Rho.length(D.Rho.of(b))), W.cost(b), K1.le.refl(W.one(a)), sum.of(b)), Equal.sym(Nat, W.cost(ys), Nat.add(W.one(a), W.cost(b)), W.entry.add(a, W.own(a), W.cost(b))))
    case Cd.Val.nil{}:
      K1.le.of_zero(W.cost(ys))
    case Cd.Val.lab{+k}:
      K1.le.of_zero(W.cost(ys))
    case Cd.Val.rfl{}:
      K1.le.of_zero(W.cost(ys))
    case Cd.Val.opq{}:
      K1.le.of_zero(W.cost(ys))
    case Cd.Val.tup{+q, +a, +b}:
      K1.le.of_zero(W.cost(ys))
    case Cd.Val.fun{+d, +f, +vs}:
      K1.le.of_zero(W.cost(ys))
    case Cd.Val.exp{+f, +vs}:
      K1.le.of_zero(W.cost(ys))
    case Cd.Val.pap{+k, +d, +vs}:
      K1.le.of_zero(W.cost(ys))

def sum.one(+gs: D.Rho(), n: Nat) -> W.Le(sum(gs, 1n, n), sum(gs, 0n, n)):
  match n:
    case 0n:
      {==}
    case 1n+(+j):
      +t1 = D.Rho.at(gs, j)
      %Equal.sym(Bool, Nat.is_le(0n, j), True{}, K1.le.of_zero(j)) : W.Le(sum(gs, 1n, 1n+j), Nat.add(Sd.Nat.only_if(_, one(t1)), sum(gs, 0n, j)))
      L1.le.sum(Sd.Nat.only_if(Nat.is_le(1n, j), one(t1)), one(t1), sum(gs, 1n, j), sum(gs, 0n, j), By.bool(Nat.is_le(1n, j), b => W.Le(Sd.Nat.only_if(b, one(t1)), one(t1)), K1.le.refl(one(t1)), K1.le.of_zero(one(t1))), sum.one(gs, j))

# the names of the values from lo on, in a block that knows all its values ys
def first.zero(+es: Dr.Ix, +m: Nat, +n: Nat, +hi: Nat, +kd: List<&2, Cd.Def>, +ys: Cd.Val, a: D.Yes.are_right(es, m, n), +e: {n == D.Rho.length(D.Rho.of(ys)) : Nat}) ->
  Few(kd, D.eval.list(kd, es, m, ys), Dr.Ents.first(es, m, 0n, hi), W.cost(ys)):
  +t1 = D.eval.list(kd, es, m, ys)
  few.more(kd, t1, t1, L.less.refl(t1), Dr.Ents.first(es, m, 0n, hi), sum(D.Rho.of(ys), 0n, n), W.cost(ys),
    (%Equal.sym(Nat, n, D.Rho.length(D.Rho.of(ys)), e) : W.Le(sum(D.Rho.of(ys), 0n, _), W.cost(ys)); sum.of(ys)), first.den(es, m, n, kd, D.Rho.of(ys), 0n, hi, a, known.of(ys, n, L1.eq.le(n, D.Rho.length(D.Rho.of(ys)), e))))

def first.one(+es: Dr.Ix, +m: Nat, +n: Nat, +hi: Nat, +kd: List<&2, Cd.Def>, +ys: Cd.Val, a: K1.Yes(D.Ents.are_right(es, m, n)), +e: {n == D.Rho.length(D.Rho.of(ys)) : Nat}) ->
  Few(kd, D.Ents.eval(kd, D.Ix.list(es, m), D.Rho.of(ys)), Dr.Ents.first(es, m, 1n, hi), W.cost(ys)):
  few.more(kd, D.Ents.eval(kd, D.Ix.list(es, m), D.Rho.of(ys)), D.Ents.eval(kd, D.Ix.list(es, m), D.Rho.of(ys)), L.less.refl(D.Ents.eval(kd, D.Ix.list(es, m), D.Rho.of(ys))), Dr.Ents.first(es, m, 1n, hi), sum(D.Rho.of(ys), 1n, n), W.cost(ys),
    K1.le.trans(sum(D.Rho.of(ys), 1n, n), sum(D.Rho.of(ys), 0n, n), W.cost(ys), sum.one(D.Rho.of(ys), n), (%Equal.sym(Nat, n, D.Rho.length(D.Rho.of(ys)), e) : W.Le(sum(D.Rho.of(ys), 0n, _), W.cost(ys)); sum.of(ys))),
    first.den(es, m, n, kd, D.Rho.of(ys), 1n, hi, a, known.one(D.Rho.of(ys), n, known.of(ys, n, L1.eq.le(n, D.Rho.length(D.Rho.of(ys)), e)))))
