# Drive: the names of the first values of a block
# ===============================================
#
# Dr.Tab.first gives the names of the values that a block captured for its environment. In
# a table that is right, each value has one name: so these names stand for values that have
# at most as many words as all that the block captured.

import Base
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_kit.bend as Vk
import ./tab_spec.bend as T
import ./tab_kit.bend as K
import ./tab_less.bend as L
import ./tab_names.bend as N
import ./tab_nat.bend as W
import ./tab_tpl.bend as P

def one(m: Maybe<&2, Cd.Val>) -> Nat:
  match m:
    case Some{v}:
      W.one(v)
    case None{}:
      0n

def one.if(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}:
      n
    case False{}:
      0n

# the words of the values from lo to n, without n
def sum(+gs: D.Rho(), +lo: Nat, n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+(+j):
      Nat.add(one.if(Nat.is_le(lo, j), one(D.Rho.at(gs, j))), sum(gs, lo, j))

# each of these values is known
def Known(-gs: D.Rho(), +lo: Nat, n: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+(+j):
      R.P2(R.Data.if(Nat.is_le(lo, j), Sigma<&2, &2, Cd.Val, v => R.Is(D.Rho.at(gs, j), v)>, Unit), Known(gs, lo, j))

# Tables that are right
# ---------------------

# a table that is right, taken apart at its last name: it is the last value, or not built
def right.use(e: Dr.Ent, m: Nat, +rest: List<&2, Dr.Ent>, +n: Nat, -G: Dr.Ent -> Nat -> Nat -> Type, +h: R.True(D.Ents.are_right(Con{e, rest}, m, n)),
  f: @+j: Nat -> @+so: Dr.Sort -> @+p: Nat -> @+k: R.True(D.Ents.are_right(rest, p, j)) -> G(Dr.Ent{Some{Fl.Atom.loc{j}}, Dr.Node.any{}, so, None{}}, 1n+p, 1n+j),
  g: @+nd: Dr.Node -> @+so: Dr.Sort -> @+p: Nat -> @+a: R.True(Dr.Sort.is_eq(so, Dr.Node.sort(nd, so, Dr.Tab{rest, p, n}))) -> @+k: R.True(D.Ents.are_right(rest, p, n)) -> G(Dr.Ent{None{}, nd, so, None{}}, 1n+p, n)) -> G(e, m, n):
  match e m:
    case Dr.Ent{Some{Fl.Atom.loc{+j}}, Dr.Node.any{}, +so, None{}} 1n+(+p):
      %Equal.sym(Nat, n, 1n+j, P.nat.eq(n, 1n+j, K.and.l(Nat.is_eq(n, 1n+j), D.Ents.are_right(rest, p, j), h))) : G(Dr.Ent{Some{Fl.Atom.loc{j}}, Dr.Node.any{}, so, None{}}, 1n+p, _)
      f(j, so, p, K.and.r(Nat.is_eq(n, 1n+j), D.Ents.are_right(rest, p, j), h))
    case Dr.Ent{None{}, +nd, +so, None{}} 1n+(+p):
      g(nd, so, p, K.and.l(Dr.Sort.is_eq(so, Dr.Node.sort(nd, so, Dr.Tab{rest, p, n})), D.Ents.are_right(rest, p, n), h), K.and.r(Dr.Sort.is_eq(so, Dr.Node.sort(nd, so, Dr.Tab{rest, p, n})), D.Ents.are_right(rest, p, n), h))
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.any{}, _, None{}} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{None{}, _, _, None{}} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.any{}, _, Some{_}} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.any{}, _, Some{_}} 1n+p:
      K.ff(G(e, 1n+p, n), h)
    case Dr.Ent{None{}, _, _, Some{_}} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{None{}, _, _, Some{_}} 1n+p:
      K.ff(G(e, 1n+p, n), h)
    case Dr.Ent{Some{Fl.Atom.imm{_}}, _, _, _} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{Some{Fl.Atom.imm{_}}, _, _, _} 1n+p:
      K.ff(G(e, 1n+p, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.tup{_, _, _}, _, _} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.tup{_, _, _}, _, _} 1n+p:
      K.ff(G(e, 1n+p, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.row{_}, _, _} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.row{_}, _, _} 1n+p:
      K.ff(G(e, 1n+p, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.ctor{_, _}, _, _} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.ctor{_, _}, _, _} 1n+p:
      K.ff(G(e, 1n+p, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.norm{_}, _, _} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.norm{_}, _, _} 1n+p:
      K.ff(G(e, 1n+p, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.view{_, _}, _, _} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.view{_, _}, _, _} 1n+p:
      K.ff(G(e, 1n+p, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.two{_, _, _}, _, _} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.two{_, _, _}, _, _} 1n+p:
      K.ff(G(e, 1n+p, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.fun{_, _, _}, _, _} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.fun{_, _, _}, _, _} 1n+p:
      K.ff(G(e, 1n+p, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.pap{_, _, _}, _, _} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.pap{_, _, _}, _, _} 1n+p:
      K.ff(G(e, 1n+p, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.exp{_, _}, _, _} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.exp{_, _}, _, _} 1n+p:
      K.ff(G(e, 1n+p, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.part{_, _, _}, _, _} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.part{_, _, _}, _, _} 1n+p:
      K.ff(G(e, 1n+p, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.rest{_, _}, _, _} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.rest{_, _}, _, _} 1n+p:
      K.ff(G(e, 1n+p, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.tail{_, _, _}, _, _} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.tail{_, _, _}, _, _} 1n+p:
      K.ff(G(e, 1n+p, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.open{_}, _, _} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.open{_}, _, _} 1n+p:
      K.ff(G(e, 1n+p, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.prim{_, _, _}, _, _} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.prim{_, _, _}, _, _} 1n+p:
      K.ff(G(e, 1n+p, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.pick{_, _, _, _, _}, _, _} 0n:
      K.ff(G(e, 0n, n), h)
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.pick{_, _, _, _, _}, _, _} 1n+p:
      K.ff(G(e, 1n+p, n), h)

# es has as many entries as m says
def right.length(es: List<&2, Dr.Ent>, m: Nat, +n: Nat, h: R.True(D.Ents.are_right(es, m, n))) -> {m == List.length(&2, Dr.Ent, es) : Nat}:
  match es:
    case Nil{}:
      match m:
        case 0n:
          {==}
        case 1n+p:
          K.ff({1n+p == 0n : Nat}, h)
    case Con{e, +rest}:
      right.use(e, m, rest, n, e0 => m0 => n0 => {m0 == 1n+List.length(&2, Dr.Ent, rest) : Nat}, h,
        j => so => p => k => Equal.cong(Nat, Nat, i => 1n+i, p, List.length(&2, Dr.Ent, rest), right.length(rest, p, j, k)),
        nd => so => p => a => k => Equal.cong(Nat, Nat, i => 1n+i, p, List.length(&2, Dr.Ent, rest), right.length(rest, p, n, k)))

# The names of the first values
# -----------------------------

# the names ss stand for values with at most w words
def Few(-kd: List<&2, Cd.Def>, -p: D.Rho(), -ss: List<&2, Dr.Sym>, -w: Nat) -> Data:
  Sigma<&2, &2, Cd.Val, zs => R.P2(R.Is(D.Syms.den(kd, p, ss), zs), W.Le(W.cost(zs), w))>

def few.more(+kd: List<&2, Cd.Def>, +p: D.Rho(), +q: D.Rho(), +l: L.Less(p, q), +ss: List<&2, Dr.Sym>, +w: Nat, +w2: Nat, m: W.Le(w, w2), h: Few(kd, p, ss, w)) -> Few(kd, q, ss, w2):
  (+zs, (d, k)) = h
  (zs, (L.syms(kd, p, q, l, ss, zs, d), W.le.trans(W.cost(zs), w, w2, k, m)))

# the name i, which is the last one and stands for the value j, when it is one of these values
def first.if(b: Bool, c: Bool, +i: Nat, +F: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +gs: D.Rho(), +j: Nat, +p: D.Rho(), +w: Nat, e: {i == D.Rho.length(p) : Nat}, k: R.Data.if(b, Sigma<&2, &2, Cd.Val, v => R.Is(D.Rho.at(gs, j), v)>, Unit), h: Few(kd, p, F, w)) ->
  Few(kd, D.Rho.snoc(p, D.Rho.at(gs, j)), Dr.First.if(Bool.and(b, c), i, F), Nat.add(one.if(b, one(D.Rho.at(gs, j))), w)):
  match b c:
    case True{} True{}:
      (+v, a0) = k
      (+zs, (d, l)) = h
      +a = {a0 : R.Is(D.Rho.at(gs, j), v)}
      (Cd.Val.con{v, zs}, (Vk.con.mk(D.Rho.at(D.Rho.snoc(p, D.Rho.at(gs, j)), i), D.Syms.den(kd, D.Rho.snoc(p, D.Rho.at(gs, j)), F), v, zs,
          (%Equal.sym(Nat, i, D.Rho.length(p), e) : R.Is(D.Rho.at(D.Rho.snoc(p, D.Rho.at(gs, j)), _), v);
            Equal.trans(Maybe<&2, Cd.Val>, D.Rho.at(D.Rho.snoc(p, D.Rho.at(gs, j)), D.Rho.length(p)), D.Rho.at(gs, j), Some{v}, N.rho.last(p, D.Rho.at(gs, j)), a)),
          L.syms(kd, p, D.Rho.snoc(p, D.Rho.at(gs, j)), N.less.snoc(p, D.Rho.at(gs, j)), F, zs, d)),
        (%Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(gs, j), Some{v}, a) : W.Le(W.cost(Cd.Val.con{v, zs}), Nat.add(one(_), w));
          W.le.from(W.cost(Cd.Val.con{v, zs}), Nat.add(W.one(v), W.cost(zs)), Nat.add(W.one(v), w), W.entry.add(v, W.own(v), W.cost(zs)), W.le.add(W.one(v), W.one(v), W.cost(zs), w, W.le.refl(W.one(v)), l)))))
    case True{} False{}:
      few.more(kd, p, D.Rho.snoc(p, D.Rho.at(gs, j)), N.less.snoc(p, D.Rho.at(gs, j)), F, w, Nat.add(one(D.Rho.at(gs, j)), w), W.le.more(one(D.Rho.at(gs, j)), w), h)
    case False{} _:
      few.more(kd, p, D.Rho.snoc(p, D.Rho.at(gs, j)), N.less.snoc(p, D.Rho.at(gs, j)), F, w, w, W.le.refl(w), h)

def first.loc(+j: Nat, +p: Nat, +rest: List<&2, Dr.Ent>, +kd: List<&2, Cd.Def>, +gs: D.Rho(), +lo: Nat, +hi: Nat, h: R.True(D.Ents.are_right(rest, p, j)), k: Known(gs, lo, 1n+j),
  f: Known(gs, lo, j) -> Few(kd, D.Ents.eval(kd, rest, gs), Dr.Ents.first(rest, p, lo, hi), sum(gs, lo, j))) ->
  Few(kd, D.Rho.snoc(D.Ents.eval(kd, rest, gs), D.Rho.at(gs, j)), Dr.First.if(Bool.and(Nat.is_le(lo, j), Nat.is_lt(j, hi)), p, Dr.Ents.first(rest, p, lo, hi)), sum(gs, lo, 1n+j)):
  (a, b) = k
  first.if(Nat.is_le(lo, j), Nat.is_lt(j, hi), p, Dr.Ents.first(rest, p, lo, hi), kd, gs, j, D.Ents.eval(kd, rest, gs), sum(gs, lo, j),
    Equal.trans(Nat, p, List.length(&2, Dr.Ent, rest), D.Rho.length(D.Ents.eval(kd, rest, gs)), right.length(rest, p, j, h), Equal.sym(Nat, D.Rho.length(D.Ents.eval(kd, rest, gs)), List.length(&2, Dr.Ent, rest), P.eval.length(rest, kd, gs))), a, f(b))

def first.den(es: List<&2, Dr.Ent>, m: Nat, +n: Nat, +kd: List<&2, Cd.Def>, +gs: D.Rho(), +lo: Nat, +hi: Nat, h: R.True(D.Ents.are_right(es, m, n)), k: Known(gs, lo, n)) -> Few(kd, D.Ents.eval(kd, es, gs), Dr.Ents.first(es, m, lo, hi), sum(gs, lo, n)):
  match es:
    case Nil{}:
      match m:
        case 0n:
          (Cd.Val.nil{}, ({==}, W.le.zero(sum(gs, lo, n))))
        case 1n+_:
          (Cd.Val.nil{}, ({==}, W.le.zero(sum(gs, lo, n))))
    case Con{e, +rest}:
      {right.use(e, m, rest, n, e0 => m0 => n0 => Known(gs, lo, n0) -> Few(kd, D.Ents.eval(kd, Con{e0, rest}, gs), Dr.Ents.first(Con{e0, rest}, m0, lo, hi), sum(gs, lo, n0)), h,
        j => so => p => i => k0 => first.loc(j, p, rest, kd, gs, lo, hi, i, k0, k1 => first.den(rest, p, j, kd, gs, lo, hi, i, k1)),
        nd => so => p => a => i => k0 => few.more(kd, D.Ents.eval(kd, rest, gs), D.Rho.snoc(D.Ents.eval(kd, rest, gs), D.Node.den(kd, D.Ents.eval(kd, rest, gs), nd)), N.less.snoc(D.Ents.eval(kd, rest, gs), D.Node.den(kd, D.Ents.eval(kd, rest, gs), nd)),
          Dr.Ents.first(rest, p, lo, hi), sum(gs, lo, n), sum(gs, lo, n), W.le.refl(sum(gs, lo, n)), first.den(rest, p, n, kd, gs, lo, hi, i, k0)))
        : Known(gs, lo, n) -> Few(kd, D.Ents.eval(kd, Con{e, rest}, gs), Dr.Ents.first(Con{e, rest}, m, lo, hi), sum(gs, lo, n))}(k)

# All values
# ----------

def zero.le(j: Nat) -> {Nat.is_le(0n, j) == True{} : Bool}:
  W.le.zero(j)

def known.at(ys: Cd.Val, j: Nat, h: R.True(Nat.is_lt(j, D.Rho.length(D.Rho.of(ys))))) -> Sigma<&2, &2, Cd.Val, v => R.Is(D.Rho.at(D.Rho.of(ys), j), v)>:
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
      ((%Equal.sym(Bool, Nat.is_le(0n, j), True{}, zero.le(j)) : R.Data.if(_, Sigma<&2, &2, Cd.Val, v => R.Is(D.Rho.at(D.Rho.of(ys), j), v)>, Unit); known.at(ys, j, N.lt.of_le(j, D.Rho.length(D.Rho.of(ys)), h))),
        known.of(ys, j, N.le.pred(j, D.Rho.length(D.Rho.of(ys)), h)))

# the same without the first value
def known.up(-g: Maybe<&2, Cd.Val>, -gs: D.Rho(), n: Nat, h: Known(gs, 0n, n)) -> Known(Con{g, gs}, 1n, 1n+n):
  match n:
    case 0n:
      (Unit{}, Unit{})
    case 1n+j:
      (a, b) = h
      (a, known.up(g, gs, j, b))

def known.one.if(b: Bool, -A: Data, h: A) -> R.Data.if(b, A, Unit):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def known.one(-gs: D.Rho(), n: Nat, h: Known(gs, 0n, n)) -> Known(gs, 1n, n):
  match n:
    case 0n:
      Unit{}
    case 1n+(+j):
      (a, b) = h
      (known.one.if(Nat.is_le(1n, j), Sigma<&2, &2, Cd.Val, v => R.Is(D.Rho.at(gs, j), v)>, (%zero.le(j) : R.Data.if(_, Sigma<&2, &2, Cd.Val, v => R.Is(D.Rho.at(gs, j), v)>, Unit); a)), known.one(gs, j, b))

def sum.up(-g: Maybe<&2, Cd.Val>, +gs: D.Rho(), n: Nat) -> {sum(Con{g, gs}, 1n, 1n+n) == sum(gs, 0n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(Nat, Nat, i => Nat.add(one.if(Nat.is_le(0n, j), one(D.Rho.at(gs, j))), i), sum(Con{g, gs}, 1n, 1n+j), sum(gs, 0n, j), sum.up(g, gs, j))

def sum.con(+g: Maybe<&2, Cd.Val>, +gs: D.Rho(), n: Nat) -> {sum(Con{g, gs}, 0n, 1n+n) == Nat.add(one(g), sum(gs, 0n, n)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+j):
      %Equal.sym(Bool, Nat.is_le(0n, j), True{}, zero.le(j)) : {Nat.add(one(D.Rho.at(gs, j)), sum(Con{g, gs}, 0n, 1n+j)) == Nat.add(one(g), Nat.add(one.if(_, one(D.Rho.at(gs, j))), sum(gs, 0n, j))) : Nat}
      %Equal.sym(Nat, sum(Con{g, gs}, 0n, 1n+j), Nat.add(one(g), sum(gs, 0n, j)), sum.con(g, gs, j)) : {Nat.add(one(D.Rho.at(gs, j)), _) == Nat.add(one(g), Nat.add(one(D.Rho.at(gs, j)), sum(gs, 0n, j))) : Nat}
      W.add.swap(one(D.Rho.at(gs, j)), one(g), sum(gs, 0n, j))

def sum.of(ys: Cd.Val) -> W.Le(sum(D.Rho.of(ys), 0n, D.Rho.length(D.Rho.of(ys))), W.cost(ys)):
  match ys:
    case Cd.Val.con{+a, +b}:
      %Equal.sym(Nat, sum(Con{Some{a}, D.Rho.of(b)}, 0n, 1n+D.Rho.length(D.Rho.of(b))), Nat.add(W.one(a), sum(D.Rho.of(b), 0n, D.Rho.length(D.Rho.of(b)))), sum.con(Some{a}, D.Rho.of(b), D.Rho.length(D.Rho.of(b)))) : W.Le(_, W.cost(Cd.Val.con{a, b}))
      W.le.to(Nat.add(W.one(a), sum(D.Rho.of(b), 0n, D.Rho.length(D.Rho.of(b)))), Nat.add(W.one(a), W.cost(b)), W.cost(Cd.Val.con{a, b}), W.le.add(W.one(a), W.one(a), sum(D.Rho.of(b), 0n, D.Rho.length(D.Rho.of(b))), W.cost(b), W.le.refl(W.one(a)), sum.of(b)),
        Equal.sym(Nat, W.cost(Cd.Val.con{a, b}), Nat.add(W.one(a), W.cost(b)), W.entry.add(a, W.own(a), W.cost(b))))
    case Cd.Val.nil{}:
      W.le.zero(W.cost(Cd.Val.nil{}))
    case Cd.Val.lab{+k}:
      W.le.zero(W.cost(Cd.Val.lab{k}))
    case Cd.Val.rfl{}:
      W.le.zero(W.cost(Cd.Val.rfl{}))
    case Cd.Val.opq{}:
      W.le.zero(W.cost(Cd.Val.opq{}))
    case Cd.Val.tup{+q, +a, +b}:
      W.le.zero(W.cost(Cd.Val.tup{q, a, b}))
    case Cd.Val.fun{+d, +f, +vs}:
      W.le.zero(W.cost(Cd.Val.fun{d, f, vs}))
    case Cd.Val.exp{+f, +vs}:
      W.le.zero(W.cost(Cd.Val.exp{f, vs}))
    case Cd.Val.pap{+k, +d, +vs}:
      W.le.zero(W.cost(Cd.Val.pap{k, d, vs}))

def one.if.le(b: Bool, +n: Nat) -> W.Le(one.if(b, n), n):
  match b:
    case True{}:
      W.le.refl(n)
    case False{}:
      W.le.zero(n)

def sum.one(+gs: D.Rho(), n: Nat) -> W.Le(sum(gs, 1n, n), sum(gs, 0n, n)):
  match n:
    case 0n:
      {==}
    case 1n+(+j):
      %Equal.sym(Bool, Nat.is_le(0n, j), True{}, zero.le(j)) : W.Le(sum(gs, 1n, 1n+j), Nat.add(one.if(_, one(D.Rho.at(gs, j))), sum(gs, 0n, j)))
      W.le.add(one.if(Nat.is_le(1n, j), one(D.Rho.at(gs, j))), one(D.Rho.at(gs, j)), sum(gs, 1n, j), sum(gs, 0n, j), one.if.le(Nat.is_le(1n, j), one(D.Rho.at(gs, j))), sum.one(gs, j))

# the names of the values from lo on, in a block that knows all its values ys
def first.zero(+es: List<&2, Dr.Ent>, +m: Nat, +n: Nat, +hi: Nat, +kd: List<&2, Cd.Def>, +ys: Cd.Val, a: R.True(D.Ents.are_right(es, m, n)), +e: {n == D.Rho.length(D.Rho.of(ys)) : Nat}) ->
  Few(kd, D.Ents.eval(kd, es, D.Rho.of(ys)), Dr.Ents.first(es, m, 0n, hi), W.cost(ys)):
  few.more(kd, D.Ents.eval(kd, es, D.Rho.of(ys)), D.Ents.eval(kd, es, D.Rho.of(ys)), L.less.refl(D.Ents.eval(kd, es, D.Rho.of(ys))), Dr.Ents.first(es, m, 0n, hi), sum(D.Rho.of(ys), 0n, n), W.cost(ys),
    (%Equal.sym(Nat, n, D.Rho.length(D.Rho.of(ys)), e) : W.Le(sum(D.Rho.of(ys), 0n, _), W.cost(ys)); sum.of(ys)), first.den(es, m, n, kd, D.Rho.of(ys), 0n, hi, a, known.of(ys, n, W.le.eq(n, D.Rho.length(D.Rho.of(ys)), e))))

def first.one(+es: List<&2, Dr.Ent>, +m: Nat, +n: Nat, +hi: Nat, +kd: List<&2, Cd.Def>, +ys: Cd.Val, a: R.True(D.Ents.are_right(es, m, n)), +e: {n == D.Rho.length(D.Rho.of(ys)) : Nat}) ->
  Few(kd, D.Ents.eval(kd, es, D.Rho.of(ys)), Dr.Ents.first(es, m, 1n, hi), W.cost(ys)):
  few.more(kd, D.Ents.eval(kd, es, D.Rho.of(ys)), D.Ents.eval(kd, es, D.Rho.of(ys)), L.less.refl(D.Ents.eval(kd, es, D.Rho.of(ys))), Dr.Ents.first(es, m, 1n, hi), sum(D.Rho.of(ys), 1n, n), W.cost(ys),
    W.le.trans(sum(D.Rho.of(ys), 1n, n), sum(D.Rho.of(ys), 0n, n), W.cost(ys), sum.one(D.Rho.of(ys), n), (%Equal.sym(Nat, n, D.Rho.length(D.Rho.of(ys)), e) : W.Le(sum(D.Rho.of(ys), 0n, _), W.cost(ys)); sum.of(ys))),
    first.den(es, m, n, kd, D.Rho.of(ys), 1n, hi, a, known.one(D.Rho.of(ys), n, known.of(ys, n, W.le.eq(n, D.Rho.length(D.Rho.of(ys)), e)))))

# the same when the first value is not one of ys: g is what is known of it
def first.up(+es: List<&2, Dr.Ent>, +m: Nat, +n: Nat, +hi: Nat, +kd: List<&2, Cd.Def>, +g: Maybe<&2, Cd.Val>, +ys: Cd.Val, a: R.True(D.Ents.are_right(es, m, n)), +e: {n == 1n+D.Rho.length(D.Rho.of(ys)) : Nat}) ->
  Few(kd, D.Ents.eval(kd, es, Con{g, D.Rho.of(ys)}), Dr.Ents.first(es, m, 1n, hi), W.cost(ys)):
  few.more(kd, D.Ents.eval(kd, es, Con{g, D.Rho.of(ys)}), D.Ents.eval(kd, es, Con{g, D.Rho.of(ys)}), L.less.refl(D.Ents.eval(kd, es, Con{g, D.Rho.of(ys)})), Dr.Ents.first(es, m, 1n, hi), sum(Con{g, D.Rho.of(ys)}, 1n, n), W.cost(ys),
    (%Equal.sym(Nat, n, 1n+D.Rho.length(D.Rho.of(ys)), e) : W.Le(sum(Con{g, D.Rho.of(ys)}, 1n, _), W.cost(ys));
      W.le.from(sum(Con{g, D.Rho.of(ys)}, 1n, 1n+D.Rho.length(D.Rho.of(ys))), sum(D.Rho.of(ys), 0n, D.Rho.length(D.Rho.of(ys))), W.cost(ys), sum.up(g, D.Rho.of(ys), D.Rho.length(D.Rho.of(ys))), sum.of(ys))),
    first.den(es, m, n, kd, Con{g, D.Rho.of(ys)}, 1n, hi, a,
      (%Equal.sym(Nat, n, 1n+D.Rho.length(D.Rho.of(ys)), e) : Known(Con{g, D.Rho.of(ys)}, 1n, _); known.up(g, D.Rho.of(ys), D.Rho.length(D.Rho.of(ys)), known.of(ys, D.Rho.length(D.Rho.of(ys)), W.le.refl(D.Rho.length(D.Rho.of(ys))))))))
