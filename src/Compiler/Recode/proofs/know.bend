# recode: what the walk knows of the values
# =========================================
#
# e: the values of the old code; g: those of the new one.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Select/impl.bend as Sl
import ../../Select/proofs/join_env.bend as E
import ../../Select/proofs/join_sym.bend as Y
import ../../Select/proofs/join_got.bend as G
import ../../Select/proofs/join_base.bend as Ba
import ../impl.bend as Rc
import ./eq.bend as Q
import ../../Native/proofs/same.bend as Sam

# Atoms
# -----

# a in e and b in g have the same value
def Both(+e: Fl.Val, +a: Fl.Atom, +g: Fl.Val, +b: Fl.Atom) -> Data:
  Hp.Ex(Fl.Val, +x => K.P2({Fl.Atom.val(e, a) == Some{x} : E.Mv()}, {Fl.Atom.val(g, b) == Some{x} : E.Mv()}))

def both.ext(+a: Fl.Atom, +b: Fl.Atom, +e: Fl.Val, +g: Fl.Val, +e2: Fl.Val, +g2: Fl.Val, x: E.Ext(e, e2), y: E.Ext(g, g2), h: Both(e, a, g, b)) -> Both(e2, a, g2, b):
  match h:
    case Tuple{+v, Tuple{p, q}}:
      (v, (E.ext.val(e, e2, a, v, x, p), E.ext.val(g, g2, b, v, y, q)))

def both.hold(+a: Fl.Atom, +b: Fl.Atom, +e: Fl.Val, +g: Fl.Val, h: Both(e, a, g, b)) -> E.Hold(Fl.Atom.val(e, a), g, b):
  match h:
    case Tuple{+v, Tuple{p, q}}:
      %Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{v}, p) : E.Hold(_, g, b)
      q

# the value of b, when that of a is known
def both.of(+a: Fl.Atom, +b: Fl.Atom, +e: Fl.Val, +g: Fl.Val, +x: Fl.Val, h: Both(e, a, g, b), p: {Fl.Atom.val(e, a) == Some{x} : E.Mv()}) -> {Fl.Atom.val(g, b) == Some{x} : E.Mv()}:
  E.hold.of(Fl.Atom.val(e, a), g, b, x, both.hold(a, b, e, g, h), p)

# the value of a, when that of b is known
def both.back(+a: Fl.Atom, +b: Fl.Atom, +e: Fl.Val, +g: Fl.Val, +x: Fl.Val, h: Both(e, a, g, b), p: {Fl.Atom.val(g, b) == Some{x} : E.Mv()}) -> {Fl.Atom.val(e, a) == Some{x} : E.Mv()}:
  match h:
    case Tuple{+v, Tuple{q, r}}:
      %K.some.inj(Fl.Val, v, x, Equal.trans(E.Mv(), Some{v}, Fl.Atom.val(g, b), Some{x}, Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, r), p)) : {Fl.Atom.val(e, a) == Some{_} : E.Mv()}
      q

# Levels
# ------

def Lev(l: Maybe<&2, Nat>, +e: Fl.Val, +i: Nat, +g: Fl.Val) -> Data:
  match l:
    case Some{+j}:
      Both(e, Fl.Atom.loc{i}, g, Fl.Atom.loc{j})
    case None{}:
      Unit

# ls are the levels of e from i on
def Levs(ls: Rc.Levels(), +e: Fl.Val, +i: Nat, +g: Fl.Val) -> Data:
  match ls:
    case Nil{}:
      {Fl.Val.length(e) == i : Nat}
    case Con{l, rest}:
      K.P2(Lev(l, e, i, g), Levs(rest, e, 1n+i, g))

def lev.ext(l: Maybe<&2, Nat>, +i: Nat, +e: Fl.Val, +g: Fl.Val, +e2: Fl.Val, +g2: Fl.Val, x: E.Ext(e, e2), y: E.Ext(g, g2), h: Lev(l, e, i, g)) -> Lev(l, e2, i, g2):
  match l:
    case Some{+j}:
      both.ext(Fl.Atom.loc{i}, Fl.Atom.loc{j}, e, g, e2, g2, x, y, h)
    case None{}:
      Unit{}

def levs.join(ls: Rc.Levels(), +ms: Rc.Levels(), +i: Nat, +e: Fl.Val, +g: Fl.Val, +e2: Fl.Val, +g2: Fl.Val, +x: E.Ext(e, e2), +y: E.Ext(g, g2), h: Levs(ls, e, i, g), k: Levs(ms, e2, Fl.Val.length(e), g2)) -> Levs(List.append(&2, Maybe<&2, Nat>, ls, ms), e2, i, g2):
  match ls:
    case Nil{}:
      %h : Levs(ms, e2, _, g2)
      k
    case Con{+l, +rest}:
      (p, q) = h
      (lev.ext(l, i, e, g, e2, g2, x, y, p), levs.join(rest, ms, 1n+i, e, g, e2, g2, x, y, q, k))

def Is.pos(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+_:
      True{}

def no.zero(-G: Type, +n: Nat, h: {1n+n == 0n : Nat}) -> G:
  K.ft(G, Equal.cong(Nat, Bool, m => Is.pos(m), 1n+n, 0n, h))

def less(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def Cut(+v: Fl.Val, +n: Nat) -> Data:
  Hp.Ex(Fl.Val, +x => Hp.Ex(Fl.Val, +y => K.P2({v == Fl.Val.con{x, y} : Fl.Val}, {n == Fl.Val.length(y) : Nat})))

def cut(v: Fl.Val, +n: Nat, h: {1n+n == Fl.Val.length(v) : Nat}) -> Cut(v, n):
  match v:
    case Fl.Val.con{+x, +y}:
      (x, (y, ({==}, Equal.cong(Nat, Nat, m => less(m), 1n+n, 1n+Fl.Val.length(y), h))))
    case Fl.Val.lab{+a0}:
      no.zero(Cut(Fl.Val.lab{a0}, n), n, h)
    case Fl.Val.rfl{}:
      no.zero(Cut(Fl.Val.rfl{}, n), n, h)
    case Fl.Val.opq{}:
      no.zero(Cut(Fl.Val.opq{}, n), n, h)
    case Fl.Val.tup{+a0, +a1, +a2}:
      no.zero(Cut(Fl.Val.tup{a0, a1, a2}, n), n, h)
    case Fl.Val.ctor{+a0, +a1}:
      no.zero(Cut(Fl.Val.ctor{a0, a1}, n), n, h)
    case Fl.Val.nat{+a0}:
      no.zero(Cut(Fl.Val.nat{a0}, n), n, h)
    case Fl.Val.u32{+a0}:
      no.zero(Cut(Fl.Val.u32{a0}, n), n, h)
    case Fl.Val.word{+a0, +a1}:
      no.zero(Cut(Fl.Val.word{a0, a1}, n), n, h)
    case Fl.Val.odd{+a0}:
      no.zero(Cut(Fl.Val.odd{a0}, n), n, h)
    case Fl.Val.fun{+a0, +a1}:
      no.zero(Cut(Fl.Val.fun{a0, a1}, n), n, h)
    case Fl.Val.exp{+a0, +a1}:
      no.zero(Cut(Fl.Val.exp{a0, a1}, n), n, h)
    case Fl.Val.nil{}:
      no.zero(Cut(Fl.Val.nil{}, n), n, h)

def from.step(+x: Fl.Val, +y: Fl.Val, +n: Nat, +e: Fl.Val, +g: Fl.Val, +m: Nat, +l: {Fl.Val.length(g) == m : Nat},
  k: Levs(Rc.Levels.from(n, 1n+m), Fl.Val.append(Fl.Val.snoc(e, x), y), Fl.Val.length(Fl.Val.snoc(e, x)), Fl.Val.append(Fl.Val.snoc(g, x), y))) -> Levs(Rc.Levels.from(1n+n, m), Fl.Val.append(e, Fl.Val.con{x, y}), Fl.Val.length(e), Fl.Val.append(g, Fl.Val.con{x, y})):
  ((x, (E.at.app(e, x, y), (%l : {Fl.Val.at(Fl.Val.append(g, Fl.Val.con{x, y}), _) == Some{x} : E.Mv()}; E.at.app(g, x, y)))),
    (%E.app.snoc(e, x, y) : Levs(Rc.Levels.from(n, 1n+m), _, 1n+Fl.Val.length(e), Fl.Val.append(g, Fl.Val.con{x, y}));
     %E.app.snoc(g, x, y) : Levs(Rc.Levels.from(n, 1n+m), Fl.Val.append(Fl.Val.snoc(e, x), y), 1n+Fl.Val.length(e), _);
     %E.len.snoc(e, x) : Levs(Rc.Levels.from(n, 1n+m), Fl.Val.append(Fl.Val.snoc(e, x), y), _, Fl.Val.append(Fl.Val.snoc(g, x), y)); k))

def from.cut(+vs: Fl.Val, +n: Nat, +e: Fl.Val, +g: Fl.Val, +m: Nat, +l: {Fl.Val.length(g) == m : Nat}, c: Cut(vs, n),
  k: @+x: Fl.Val -> @+y: Fl.Val -> @+k: {n == Fl.Val.length(y) : Nat} -> Levs(Rc.Levels.from(n, 1n+m), Fl.Val.append(Fl.Val.snoc(e, x), y), Fl.Val.length(Fl.Val.snoc(e, x)), Fl.Val.append(Fl.Val.snoc(g, x), y))) -> Levs(Rc.Levels.from(1n+n, m), Fl.Val.append(e, vs), Fl.Val.length(e), Fl.Val.append(g, vs)):
  match c:
    case Tuple{+x, Tuple{+y, Tuple{p, +q}}}:
      %Equal.sym(Fl.Val, vs, Fl.Val.con{x, y}, p) : Levs(Rc.Levels.from(1n+n, m), Fl.Val.append(e, _), Fl.Val.length(e), Fl.Val.append(g, _))
      from.step(x, y, n, e, g, m, l, k(x, y, q))

# r levels more in both codes
def levs.from(r: Nat, +vs: Fl.Val, +e: Fl.Val, +g: Fl.Val, +m: Nat, +l: {Fl.Val.length(g) == m : Nat}, +h: {r == Fl.Val.length(vs) : Nat}) -> Levs(Rc.Levels.from(r, m), Fl.Val.append(e, vs), Fl.Val.length(e), Fl.Val.append(g, vs)):
  match r:
    case 0n:
      Equal.trans(Nat, Fl.Val.length(Fl.Val.append(e, vs)), Nat.add(Fl.Val.length(e), Fl.Val.length(vs)), Fl.Val.length(e), E.len.app(e, vs), (%h : {Nat.add(Fl.Val.length(e), _) == Fl.Val.length(e) : Nat}; K.add.zero(Fl.Val.length(e))))
    case 1n+(+n):
      from.cut(vs, n, e, g, m, l, cut(vs, n, h), +x => +y => +k =>
        levs.from(n, y, Fl.Val.snoc(e, x), Fl.Val.snoc(g, x), 1n+m, G.len.level(g, x, m, l), k))

# What the tests say
# ------------------

def level.is(l: Maybe<&2, Nat>, +j: Nat, +e: Fl.Val, +i: Nat, +g: Fl.Val, h: Lev(l, e, i, g), t: Q.T(Rc.Level.is(l, j))) -> Both(e, Fl.Atom.loc{i}, g, Fl.Atom.loc{j}):
  match l:
    case Some{+k}:
      %K.eq.nat(k, j, t) : Both(e, Fl.Atom.loc{i}, g, Fl.Atom.loc{_})
      h
    case None{}:
      K.ff(Both(e, Fl.Atom.loc{i}, g, Fl.Atom.loc{j}), t)

def level.at(ls: Rc.Levels(), k: Nat, +j: Nat, +e: Fl.Val, +i: Nat, +g: Fl.Val, h: Levs(ls, e, i, g), t: Q.T(Rc.Level.at(ls, k, j))) -> Both(e, Fl.Atom.loc{Nat.add(k, i)}, g, Fl.Atom.loc{j}):
  match ls k:
    case Con{+l, +rest} 0n:
      (p, _) = h
      level.is(l, j, e, i, g, p, t)
    case Con{+l, +rest} 1n+(+p):
      (_, q) = h
      %K.add.succ(p, i) : Both(e, Fl.Atom.loc{_}, g, Fl.Atom.loc{j})
      level.at(rest, p, j, e, 1n+i, g, q, t)
    case Nil{} +k0:
      K.ff(Both(e, Fl.Atom.loc{Nat.add(k0, i)}, g, Fl.Atom.loc{j}), t)

def atom(+ls: Rc.Levels(), a: Fl.Atom, b: Fl.Atom, +e: Fl.Val, +g: Fl.Val, h: Levs(ls, e, 0n, g), t: Q.T(Rc.Atom.is(ls, a, b))) -> Both(e, a, g, b):
  match a b:
    case Fl.Atom.loc{+i} Fl.Atom.loc{+j}:
      %K.add.zero(i) : Both(e, Fl.Atom.loc{_}, g, Fl.Atom.loc{j})
      level.at(ls, i, j, e, 0n, g, h, t)
    case Fl.Atom.imm{+v} Fl.Atom.imm{+w}:
      (w, (Equal.cong(Fl.Val, E.Mv(), x => Some{x}, v, w, Q.val.eq(v, w, t)), {==}))
    case Fl.Atom.loc{+i} Fl.Atom.imm{+w}:
      K.ff(Both(e, Fl.Atom.loc{i}, g, Fl.Atom.imm{w}), t)
    case Fl.Atom.imm{+v} Fl.Atom.loc{+j}:
      K.ff(Both(e, Fl.Atom.imm{v}, g, Fl.Atom.loc{j}), t)

def atom.kept(+ls: Rc.Levels(), a: Fl.Atom, b: Fl.Atom, t: Q.T(Rc.Atom.is(ls, a, b))) -> E.Kept(a, b):
  match a b:
    case Fl.Atom.loc{+i} +b0:
      {==}
    case Fl.Atom.imm{+v} Fl.Atom.imm{+w}:
      %Q.val.eq(v, w, t) : E.Kept(Fl.Atom.imm{v}, Fl.Atom.imm{_})
      E.kept.self(Fl.Atom.imm{v})
    case Fl.Atom.imm{+v} Fl.Atom.loc{+j}:
      K.ff(E.Kept(Fl.Atom.imm{v}, Fl.Atom.loc{j}), t)

def Held(+e: Fl.Val, +a: Fl.Atom, +g: Fl.Val, +b: Fl.Atom) -> Data:
  K.P2(E.Hold(Fl.Atom.val(e, a), g, b), E.Kept(a, b))

def held(+ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, +e: Fl.Val, +g: Fl.Val, +h: Levs(ls, e, 0n, g), +t: Q.T(Rc.Atom.is(ls, a, b))) -> Held(e, a, g, b):
  (both.hold(a, b, e, g, atom(ls, a, b, e, g, h, t)), atom.kept(ls, a, b, t))

def atoms(+ls: Rc.Levels(), as: Y.Atms(), bs: Y.Atms(), +e: Fl.Val, +g: Fl.Val, +h: Levs(ls, e, 0n, g), +t: Q.T(Rc.Atoms.are(ls, as, bs))) -> E.Vals(as, e, bs, g):
  match as bs:
    case Nil{} Nil{}:
      Unit{}
    case Con{+a, +r} Con{+b, +s}:
      (held(ls, a, b, e, g, h, K.and.l(Rc.Atom.is(ls, a, b), Rc.Atoms.are(ls, r, s), t)), atoms(ls, r, s, e, g, h, K.and.r(Rc.Atom.is(ls, a, b), Rc.Atoms.are(ls, r, s), t)))
    case Nil{} Con{+b, +s}:
      K.ff(E.Vals(Nil{}, e, Con{b, s}, g), t)
    case Con{+a, +r} Nil{}:
      K.ff(E.Vals(Con{a, r}, e, Nil{}, g), t)

def two(+ls: Rc.Levels(), +a: Fl.Atom, +a1: Fl.Atom, +b: Fl.Atom, +b1: Fl.Atom, +e: Fl.Val, +g: Fl.Val, +h: Levs(ls, e, 0n, g), +t: Q.T(Rc.Atom.is(ls, a, b) && Rc.Atom.is(ls, a1, b1))) -> E.Vals([a, a1], e, [b, b1], g):
  (held(ls, a, b, e, g, h, K.and.l(Rc.Atom.is(ls, a, b), Rc.Atom.is(ls, a1, b1), t)), (held(ls, a1, b1, e, g, h, K.and.r(Rc.Atom.is(ls, a, b), Rc.Atom.is(ls, a1, b1), t)), Unit{}))

# the same operation, on atoms with the same values
def Ops(+o: Fl.Op, +p: Fl.Op, +e: Fl.Val, +g: Fl.Val) -> Data:
  Hp.Ex(Y.Atms(), +bs => K.P2(E.Vals(Sl.Op.atoms(o), e, bs, g), {Sl.Op.on(o, bs) == p : Fl.Op}))

def op(+ls: Rc.Levels(), o: Fl.Op, p: Fl.Op, +e: Fl.Val, +g: Fl.Val, +h: Levs(ls, e, 0n, g), +t: Q.T(Rc.Op.is(ls, o, p))) -> Ops(o, p, e, g):
  match o p:
    case Fl.Op.tup{+q0, +a0, +b0} Fl.Op.tup{+q1, +a1, +b1}:
      ([a1, b1], (two(ls, a0, b0, a1, b1, e, g, h, K.and.r(Nt.Quan.is_eq(q0, q1), Rc.Atom.is(ls, a0, a1) && Rc.Atom.is(ls, b0, b1), t)), Equal.cong(Bk.Quan, Fl.Op, z => Fl.Op.tup{z, a1, b1}, q0, q1, Q.quan.eq(q0, q1, K.and.l(Nt.Quan.is_eq(q0, q1), Rc.Atom.is(ls, a0, a1) && Rc.Atom.is(ls, b0, b1), t)))))
    case Fl.Op.tup{+q0, +a0, +b0} Fl.Op.con{+a1, +b1}:
      K.ff(Ops(Fl.Op.tup{q0, a0, b0}, Fl.Op.con{a1, b1}, e, g), t)
    case Fl.Op.tup{+q0, +a0, +b0} Fl.Op.ctor{+k1, +l1}:
      K.ff(Ops(Fl.Op.tup{q0, a0, b0}, Fl.Op.ctor{k1, l1}, e, g), t)
    case Fl.Op.tup{+q0, +a0, +b0} Fl.Op.fun{+f1, +l1}:
      K.ff(Ops(Fl.Op.tup{q0, a0, b0}, Fl.Op.fun{f1, l1}, e, g), t)
    case Fl.Op.tup{+q0, +a0, +b0} Fl.Op.exp{+f1, +l1}:
      K.ff(Ops(Fl.Op.tup{q0, a0, b0}, Fl.Op.exp{f1, l1}, e, g), t)
    case Fl.Op.tup{+q0, +a0, +b0} Fl.Op.prim{+p1, +a1, +b1}:
      K.ff(Ops(Fl.Op.tup{q0, a0, b0}, Fl.Op.prim{p1, a1, b1}, e, g), t)
    case Fl.Op.tup{+q0, +a0, +b0} Fl.Op.pick{+r1, +a1, +b1, +x1, +y1}:
      K.ff(Ops(Fl.Op.tup{q0, a0, b0}, Fl.Op.pick{r1, a1, b1, x1, y1}, e, g), t)
    case Fl.Op.con{+a0, +b0} Fl.Op.tup{+q1, +a1, +b1}:
      K.ff(Ops(Fl.Op.con{a0, b0}, Fl.Op.tup{q1, a1, b1}, e, g), t)
    case Fl.Op.con{+a0, +b0} Fl.Op.con{+a1, +b1}:
      ([a1, b1], (two(ls, a0, b0, a1, b1, e, g, h, t), {==}))
    case Fl.Op.con{+a0, +b0} Fl.Op.ctor{+k1, +l1}:
      K.ff(Ops(Fl.Op.con{a0, b0}, Fl.Op.ctor{k1, l1}, e, g), t)
    case Fl.Op.con{+a0, +b0} Fl.Op.fun{+f1, +l1}:
      K.ff(Ops(Fl.Op.con{a0, b0}, Fl.Op.fun{f1, l1}, e, g), t)
    case Fl.Op.con{+a0, +b0} Fl.Op.exp{+f1, +l1}:
      K.ff(Ops(Fl.Op.con{a0, b0}, Fl.Op.exp{f1, l1}, e, g), t)
    case Fl.Op.con{+a0, +b0} Fl.Op.prim{+p1, +a1, +b1}:
      K.ff(Ops(Fl.Op.con{a0, b0}, Fl.Op.prim{p1, a1, b1}, e, g), t)
    case Fl.Op.con{+a0, +b0} Fl.Op.pick{+r1, +a1, +b1, +x1, +y1}:
      K.ff(Ops(Fl.Op.con{a0, b0}, Fl.Op.pick{r1, a1, b1, x1, y1}, e, g), t)
    case Fl.Op.ctor{+k0, +l0} Fl.Op.tup{+q1, +a1, +b1}:
      K.ff(Ops(Fl.Op.ctor{k0, l0}, Fl.Op.tup{q1, a1, b1}, e, g), t)
    case Fl.Op.ctor{+k0, +l0} Fl.Op.con{+a1, +b1}:
      K.ff(Ops(Fl.Op.ctor{k0, l0}, Fl.Op.con{a1, b1}, e, g), t)
    case Fl.Op.ctor{+k0, +l0} Fl.Op.ctor{+k1, +l1}:
      (l1, (atoms(ls, l0, l1, e, g, h, K.and.r(Nm.Name.same(k0, k1), Rc.Atoms.are(ls, l0, l1), t)), Equal.cong(List<&2, Word(8n)>, Fl.Op, z => Fl.Op.ctor{z, l1}, k0, k1, Np.same.eq(k0, k1, K.and.l(Nm.Name.same(k0, k1), Rc.Atoms.are(ls, l0, l1), t)))))
    case Fl.Op.ctor{+k0, +l0} Fl.Op.fun{+f1, +l1}:
      K.ff(Ops(Fl.Op.ctor{k0, l0}, Fl.Op.fun{f1, l1}, e, g), t)
    case Fl.Op.ctor{+k0, +l0} Fl.Op.exp{+f1, +l1}:
      K.ff(Ops(Fl.Op.ctor{k0, l0}, Fl.Op.exp{f1, l1}, e, g), t)
    case Fl.Op.ctor{+k0, +l0} Fl.Op.prim{+p1, +a1, +b1}:
      K.ff(Ops(Fl.Op.ctor{k0, l0}, Fl.Op.prim{p1, a1, b1}, e, g), t)
    case Fl.Op.ctor{+k0, +l0} Fl.Op.pick{+r1, +a1, +b1, +x1, +y1}:
      K.ff(Ops(Fl.Op.ctor{k0, l0}, Fl.Op.pick{r1, a1, b1, x1, y1}, e, g), t)
    case Fl.Op.fun{+f0, +l0} Fl.Op.tup{+q1, +a1, +b1}:
      K.ff(Ops(Fl.Op.fun{f0, l0}, Fl.Op.tup{q1, a1, b1}, e, g), t)
    case Fl.Op.fun{+f0, +l0} Fl.Op.con{+a1, +b1}:
      K.ff(Ops(Fl.Op.fun{f0, l0}, Fl.Op.con{a1, b1}, e, g), t)
    case Fl.Op.fun{+f0, +l0} Fl.Op.ctor{+k1, +l1}:
      K.ff(Ops(Fl.Op.fun{f0, l0}, Fl.Op.ctor{k1, l1}, e, g), t)
    case Fl.Op.fun{+f0, +l0} Fl.Op.fun{+f1, +l1}:
      (l1, (atoms(ls, l0, l1, e, g, h, K.and.r(Nt.Fn.is_eq(f0, f1), Rc.Atoms.are(ls, l0, l1), t)), Equal.cong(Nt.Fn, Fl.Op, z => Fl.Op.fun{z, l1}, f0, f1, Sam.fn.eq(f0, f1, K.and.l(Nt.Fn.is_eq(f0, f1), Rc.Atoms.are(ls, l0, l1), t)))))
    case Fl.Op.fun{+f0, +l0} Fl.Op.exp{+f1, +l1}:
      K.ff(Ops(Fl.Op.fun{f0, l0}, Fl.Op.exp{f1, l1}, e, g), t)
    case Fl.Op.fun{+f0, +l0} Fl.Op.prim{+p1, +a1, +b1}:
      K.ff(Ops(Fl.Op.fun{f0, l0}, Fl.Op.prim{p1, a1, b1}, e, g), t)
    case Fl.Op.fun{+f0, +l0} Fl.Op.pick{+r1, +a1, +b1, +x1, +y1}:
      K.ff(Ops(Fl.Op.fun{f0, l0}, Fl.Op.pick{r1, a1, b1, x1, y1}, e, g), t)
    case Fl.Op.exp{+f0, +l0} Fl.Op.tup{+q1, +a1, +b1}:
      K.ff(Ops(Fl.Op.exp{f0, l0}, Fl.Op.tup{q1, a1, b1}, e, g), t)
    case Fl.Op.exp{+f0, +l0} Fl.Op.con{+a1, +b1}:
      K.ff(Ops(Fl.Op.exp{f0, l0}, Fl.Op.con{a1, b1}, e, g), t)
    case Fl.Op.exp{+f0, +l0} Fl.Op.ctor{+k1, +l1}:
      K.ff(Ops(Fl.Op.exp{f0, l0}, Fl.Op.ctor{k1, l1}, e, g), t)
    case Fl.Op.exp{+f0, +l0} Fl.Op.fun{+f1, +l1}:
      K.ff(Ops(Fl.Op.exp{f0, l0}, Fl.Op.fun{f1, l1}, e, g), t)
    case Fl.Op.exp{+f0, +l0} Fl.Op.exp{+f1, +l1}:
      (l1, (atoms(ls, l0, l1, e, g, h, K.and.r(Nt.Fn.is_eq(f0, f1), Rc.Atoms.are(ls, l0, l1), t)), Equal.cong(Nt.Fn, Fl.Op, z => Fl.Op.exp{z, l1}, f0, f1, Sam.fn.eq(f0, f1, K.and.l(Nt.Fn.is_eq(f0, f1), Rc.Atoms.are(ls, l0, l1), t)))))
    case Fl.Op.exp{+f0, +l0} Fl.Op.prim{+p1, +a1, +b1}:
      K.ff(Ops(Fl.Op.exp{f0, l0}, Fl.Op.prim{p1, a1, b1}, e, g), t)
    case Fl.Op.exp{+f0, +l0} Fl.Op.pick{+r1, +a1, +b1, +x1, +y1}:
      K.ff(Ops(Fl.Op.exp{f0, l0}, Fl.Op.pick{r1, a1, b1, x1, y1}, e, g), t)
    case Fl.Op.prim{+p0, +a0, +b0} Fl.Op.tup{+q1, +a1, +b1}:
      K.ff(Ops(Fl.Op.prim{p0, a0, b0}, Fl.Op.tup{q1, a1, b1}, e, g), t)
    case Fl.Op.prim{+p0, +a0, +b0} Fl.Op.con{+a1, +b1}:
      K.ff(Ops(Fl.Op.prim{p0, a0, b0}, Fl.Op.con{a1, b1}, e, g), t)
    case Fl.Op.prim{+p0, +a0, +b0} Fl.Op.ctor{+k1, +l1}:
      K.ff(Ops(Fl.Op.prim{p0, a0, b0}, Fl.Op.ctor{k1, l1}, e, g), t)
    case Fl.Op.prim{+p0, +a0, +b0} Fl.Op.fun{+f1, +l1}:
      K.ff(Ops(Fl.Op.prim{p0, a0, b0}, Fl.Op.fun{f1, l1}, e, g), t)
    case Fl.Op.prim{+p0, +a0, +b0} Fl.Op.exp{+f1, +l1}:
      K.ff(Ops(Fl.Op.prim{p0, a0, b0}, Fl.Op.exp{f1, l1}, e, g), t)
    case Fl.Op.prim{+p0, +a0, +b0} Fl.Op.prim{+p1, +a1, +b1}:
      ([a1, b1], (two(ls, a0, b0, a1, b1, e, g, h, K.and.r(Rc.Prim.same(p0, p1), Rc.Atom.is(ls, a0, a1) && Rc.Atom.is(ls, b0, b1), t)), Equal.cong(Nt.Prim, Fl.Op, z => Fl.Op.prim{z, a1, b1}, p0, p1, Q.prim.eq(p0, p1, K.and.l(Rc.Prim.same(p0, p1), Rc.Atom.is(ls, a0, a1) && Rc.Atom.is(ls, b0, b1), t)))))
    case Fl.Op.prim{+p0, +a0, +b0} Fl.Op.pick{+r1, +a1, +b1, +x1, +y1}:
      K.ff(Ops(Fl.Op.prim{p0, a0, b0}, Fl.Op.pick{r1, a1, b1, x1, y1}, e, g), t)
    case Fl.Op.pick{+r0, +a0, +b0, +x0, +y0} Fl.Op.tup{+q1, +a1, +b1}:
      K.ff(Ops(Fl.Op.pick{r0, a0, b0, x0, y0}, Fl.Op.tup{q1, a1, b1}, e, g), t)
    case Fl.Op.pick{+r0, +a0, +b0, +x0, +y0} Fl.Op.con{+a1, +b1}:
      K.ff(Ops(Fl.Op.pick{r0, a0, b0, x0, y0}, Fl.Op.con{a1, b1}, e, g), t)
    case Fl.Op.pick{+r0, +a0, +b0, +x0, +y0} Fl.Op.ctor{+k1, +l1}:
      K.ff(Ops(Fl.Op.pick{r0, a0, b0, x0, y0}, Fl.Op.ctor{k1, l1}, e, g), t)
    case Fl.Op.pick{+r0, +a0, +b0, +x0, +y0} Fl.Op.fun{+f1, +l1}:
      K.ff(Ops(Fl.Op.pick{r0, a0, b0, x0, y0}, Fl.Op.fun{f1, l1}, e, g), t)
    case Fl.Op.pick{+r0, +a0, +b0, +x0, +y0} Fl.Op.exp{+f1, +l1}:
      K.ff(Ops(Fl.Op.pick{r0, a0, b0, x0, y0}, Fl.Op.exp{f1, l1}, e, g), t)
    case Fl.Op.pick{+r0, +a0, +b0, +x0, +y0} Fl.Op.prim{+p1, +a1, +b1}:
      K.ff(Ops(Fl.Op.pick{r0, a0, b0, x0, y0}, Fl.Op.prim{p1, a1, b1}, e, g), t)
    case Fl.Op.pick{+r0, +a0, +b0, +x0, +y0} Fl.Op.pick{+r1, +a1, +b1, +x1, +y1}:
      +t1 = {K.and.r(Rc.Rel.same(r0, r1), (Rc.Atom.is(ls, a0, a1) && (Rc.Atom.is(ls, b0, b1) && (Rc.Atom.is(ls, x0, x1) && Rc.Atom.is(ls, y0, y1)))), t) : Q.T((Rc.Atom.is(ls, a0, a1) && (Rc.Atom.is(ls, b0, b1) && (Rc.Atom.is(ls, x0, x1) && Rc.Atom.is(ls, y0, y1)))))}
      +t2 = {K.and.r(Rc.Atom.is(ls, a0, a1), (Rc.Atom.is(ls, b0, b1) && (Rc.Atom.is(ls, x0, x1) && Rc.Atom.is(ls, y0, y1))), t1) : Q.T((Rc.Atom.is(ls, b0, b1) && (Rc.Atom.is(ls, x0, x1) && Rc.Atom.is(ls, y0, y1))))}
      ([a1, b1, x1, y1], ((held(ls, a0, a1, e, g, h, K.and.l(Rc.Atom.is(ls, a0, a1), (Rc.Atom.is(ls, b0, b1) && (Rc.Atom.is(ls, x0, x1) && Rc.Atom.is(ls, y0, y1))), t1)), (held(ls, b0, b1, e, g, h, K.and.l(Rc.Atom.is(ls, b0, b1), (Rc.Atom.is(ls, x0, x1) && Rc.Atom.is(ls, y0, y1)), t2)), two(ls, x0, y0, x1, y1, e, g, h, K.and.r(Rc.Atom.is(ls, b0, b1), (Rc.Atom.is(ls, x0, x1) && Rc.Atom.is(ls, y0, y1)), t2)))), Equal.cong(Nt.Rel, Fl.Op, z => Fl.Op.pick{z, a1, b1, x1, y1}, r0, r1, Q.rel.eq(r0, r1, K.and.l(Rc.Rel.same(r0, r1), (Rc.Atom.is(ls, a0, a1) && (Rc.Atom.is(ls, b0, b1) && (Rc.Atom.is(ls, x0, x1) && Rc.Atom.is(ls, y0, y1)))), t)))))
    case Fl.Op.tup{+q0, +a0, +b0} Fl.Op.whole{+x1}:
      K.ff(Ops(Fl.Op.tup{q0, a0, b0}, Fl.Op.whole{x1}, e, g), t)
    case Fl.Op.whole{+x0} Fl.Op.tup{+q1, +a1, +b1}:
      K.ff(Ops(Fl.Op.whole{x0}, Fl.Op.tup{q1, a1, b1}, e, g), t)
    case Fl.Op.con{+a0, +b0} Fl.Op.whole{+x1}:
      K.ff(Ops(Fl.Op.con{a0, b0}, Fl.Op.whole{x1}, e, g), t)
    case Fl.Op.whole{+x0} Fl.Op.con{+a1, +b1}:
      K.ff(Ops(Fl.Op.whole{x0}, Fl.Op.con{a1, b1}, e, g), t)
    case Fl.Op.ctor{+k0, +l0} Fl.Op.whole{+x1}:
      K.ff(Ops(Fl.Op.ctor{k0, l0}, Fl.Op.whole{x1}, e, g), t)
    case Fl.Op.whole{+x0} Fl.Op.ctor{+k1, +l1}:
      K.ff(Ops(Fl.Op.whole{x0}, Fl.Op.ctor{k1, l1}, e, g), t)
    case Fl.Op.fun{+f0, +l0} Fl.Op.whole{+x1}:
      K.ff(Ops(Fl.Op.fun{f0, l0}, Fl.Op.whole{x1}, e, g), t)
    case Fl.Op.whole{+x0} Fl.Op.fun{+f1, +l1}:
      K.ff(Ops(Fl.Op.whole{x0}, Fl.Op.fun{f1, l1}, e, g), t)
    case Fl.Op.exp{+f0, +l0} Fl.Op.whole{+x1}:
      K.ff(Ops(Fl.Op.exp{f0, l0}, Fl.Op.whole{x1}, e, g), t)
    case Fl.Op.whole{+x0} Fl.Op.exp{+f1, +l1}:
      K.ff(Ops(Fl.Op.whole{x0}, Fl.Op.exp{f1, l1}, e, g), t)
    case Fl.Op.prim{+p0, +a0, +b0} Fl.Op.whole{+x1}:
      K.ff(Ops(Fl.Op.prim{p0, a0, b0}, Fl.Op.whole{x1}, e, g), t)
    case Fl.Op.whole{+x0} Fl.Op.prim{+p1, +a1, +b1}:
      K.ff(Ops(Fl.Op.whole{x0}, Fl.Op.prim{p1, a1, b1}, e, g), t)
    case Fl.Op.pick{+r0, +a0, +b0, +x0, +y0} Fl.Op.whole{+x1}:
      K.ff(Ops(Fl.Op.pick{r0, a0, b0, x0, y0}, Fl.Op.whole{x1}, e, g), t)
    case Fl.Op.whole{+x0} Fl.Op.pick{+r1, +a1, +b1, +x1, +y1}:
      K.ff(Ops(Fl.Op.whole{x0}, Fl.Op.pick{r1, a1, b1, x1, y1}, e, g), t)
    case Fl.Op.whole{+x0} Fl.Op.whole{+x1}:
      ([x1], ((held(ls, x0, x1, e, g, h, t), Unit{}), {==}))

# what the operation gives is the same
def ops.run(+o: Fl.Op, +p: Fl.Op, +e: Fl.Val, +g: Fl.Val, +x: Fl.Val, h: Ops(o, p, e, g), r: {Fl.Op.run(o, e) == Some{x} : E.Mv()}) -> {Fl.Op.run(p, g) == Some{x} : E.Mv()}:
  match h:
    case Tuple{+bs, Tuple{v, q}}:
      %q : {Fl.Op.run(_, g) == Some{x} : E.Mv()}
      Y.op.hold(o, e, bs, g, x, v, r)

def ops.fine(+o: Fl.Op, +p: Fl.Op, +e: Fl.Val, +g: Fl.Val, h: Ops(o, p, e, g), t: E.T(Fl.Op.is_fine(o, e))) -> E.T(Fl.Op.is_fine(p, g)):
  match h:
    case Tuple{+bs, Tuple{v, q}}:
      %q : E.T(Fl.Op.is_fine(_, g))
      Y.op.fine(o, e, bs, g, v, t)

# What the new code has done
# --------------------------

def Sees(ks: Rc.Seens(), +g: Fl.Val) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{Rc.Seen{+p, +j}, rest}:
      K.P2(Hp.Ex(Fl.Val, +v => K.P2({Fl.Op.run(p, g) == Some{v} : E.Mv()}, {Fl.Val.at(g, j) == Some{v} : E.Mv()})), Sees(rest, g))

def sees.ext(ks: Rc.Seens(), +g: Fl.Val, +g2: Fl.Val, +y: E.Ext(g, g2), h: Sees(ks, g)) -> Sees(ks, g2):
  match ks:
    case Nil{}:
      Unit{}
    case Con{Rc.Seen{+p, +j}, +rest}:
      match h:
        case Tuple{Tuple{+v, Tuple{a, b}}, r}:
          ((v, (Y.op.ext(p, g, g2, v, y, a), E.ext.at(g, g2, j, v, y, b))), sees.ext(rest, g, g2, y, r))

def sees.more(p: Fl.Op, +ks: Rc.Seens(), +j: Nat, +g: Fl.Val, +v: Fl.Val, a: {Fl.Op.run(p, g) == Some{v} : E.Mv()}, b: {Fl.Val.at(g, j) == Some{v} : E.Mv()}, h: Sees(ks, g)) -> Sees(Rc.Seens.more(ks, p, j), g):
  match p:
    case Fl.Op.tup{+q0, +a0, +b0}:
      h
    case Fl.Op.con{+a0, +b0}:
      h
    case Fl.Op.ctor{+k0, +l0}:
      h
    case Fl.Op.fun{+f0, +l0}:
      h
    case Fl.Op.exp{+f0, +l0}:
      h
    case Fl.Op.whole{+x0}:
      h
    case Fl.Op.prim{+p0, +a0, +b0}:
      ((v, (a, b)), h)
    case Fl.Op.pick{+r0, +a0, +b0, +x0, +y0}:
      ((v, (a, b)), h)

# the level that is found has what o gives
def Has(m: Maybe<&2, Nat>, +x: Fl.Val, +g: Fl.Val) -> Data:
  match m:
    case Some{+j}:
      {Fl.Val.at(g, j) == Some{x} : E.Mv()}
    case None{}:
      Unit

def seen.if(b: Bool, +j: Nat, +m: Maybe<&2, Nat>, +x: Fl.Val, +g: Fl.Val, h: @t: Q.T(b) -> {Fl.Val.at(g, j) == Some{x} : E.Mv()}, k: Has(m, x, g)) -> Has(Rc.Seen.if(b, j, u => m), x, g):
  match b:
    case True{}:
      h({==})
    case False{}:
      k

def seen.eq(+a: E.Mv(), +b: E.Mv(), +v: Fl.Val, +x: Fl.Val, p: {a == Some{v} : E.Mv()}, q: {a == Some{x} : E.Mv()}, r: {b == Some{v} : E.Mv()}) -> {b == Some{x} : E.Mv()}:
  Equal.trans(E.Mv(), b, Some{v}, Some{x}, r, Equal.trans(E.Mv(), Some{v}, a, Some{x}, Equal.sym(E.Mv(), a, Some{v}, p), q))

def find(ks: Rc.Seens(), +ls: Rc.Levels(), +o: Fl.Op, +e: Fl.Val, +g: Fl.Val, +x: Fl.Val, +i: Levs(ls, e, 0n, g), +r: {Fl.Op.run(o, e) == Some{x} : E.Mv()}, h: Sees(ks, g)) -> Has(Rc.Seens.find(ks, ls, o), x, g):
  match ks:
    case Nil{}:
      Unit{}
    case Con{Rc.Seen{+p, +j}, +rest}:
      match h:
        case Tuple{Tuple{+v, Tuple{a, b}}, s}:
          seen.if(Rc.Op.is(ls, o, p), j, Rc.Seens.find(rest, ls, o), x, g,
            t => seen.eq(Fl.Op.run(p, g), Fl.Val.at(g, j), v, x, a, ops.run(o, p, e, g, x, op(ls, o, p, e, g, i, t), r), b),
            find(rest, ls, o, e, g, x, i, r, s))

# The two codes
# -------------

def Inv(+ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val) -> Data:
  K.P2({Fl.Val.length(g) == m : Nat}, K.P2(Levs(ls, e, 0n, g), Sees(ks, g)))

def inv.len(-ls: Rc.Levels(), -m: Nat, -ks: Rc.Seens(), -e: Fl.Val, -g: Fl.Val, i: Inv(ls, m, ks, e, g)) -> {Fl.Val.length(g) == m : Nat}:
  match i:
    case Tuple{a, _}:
      a

def inv.ls(-ls: Rc.Levels(), -m: Nat, -ks: Rc.Seens(), -e: Fl.Val, -g: Fl.Val, i: Inv(ls, m, ks, e, g)) -> Levs(ls, e, 0n, g):
  match i:
    case Tuple{_, Tuple{b, _}}:
      b

def inv.ks(-ls: Rc.Levels(), -m: Nat, -ks: Rc.Seens(), -e: Fl.Val, -g: Fl.Val, i: Inv(ls, m, ks, e, g)) -> Sees(ks, g):
  match i:
    case Tuple{_, Tuple{_, c}}:
      c

# r values more in both
def inv.app(+r: Nat, +vs: Fl.Val, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +i: Inv(ls, m, ks, e, g), +h: {r == Fl.Val.length(vs) : Nat}) -> Inv(Rc.Levels.more(ls, r, m), Nat.add(r, m), ks, Fl.Val.append(e, vs), Fl.Val.append(g, vs)):
  +l = {inv.len(ls, m, ks, e, g, i) : {Fl.Val.length(g) == m : Nat}}
  (Equal.trans(Nat, Fl.Val.length(Fl.Val.append(g, vs)), Nat.add(Fl.Val.length(g), Fl.Val.length(vs)), Nat.add(r, m), E.len.app(g, vs),
      (%l : {Nat.add(Fl.Val.length(g), Fl.Val.length(vs)) == Nat.add(r, _) : Nat}; %h : {Nat.add(Fl.Val.length(g), _) == Nat.add(r, Fl.Val.length(g)) : Nat}; K.add.comm(Fl.Val.length(g), r))),
    (levs.join(ls, Rc.Levels.from(r, m), 0n, e, g, Fl.Val.append(e, vs), Fl.Val.append(g, vs), E.ext.app(e, vs), E.ext.app(g, vs), inv.ls(ls, m, ks, e, g, i), levs.from(r, vs, e, g, m, l, h)),
      sees.ext(ks, g, Fl.Val.append(g, vs), E.ext.app(g, vs), inv.ks(ls, m, ks, e, g, i))))

def Snoc2(+g: Fl.Val, +x: Fl.Val, +y: Fl.Val) -> Fl.Val:
  Fl.Val.snoc(Fl.Val.snoc(g, x), y)

def Snoc3(+g: Fl.Val, +x: Fl.Val, +y: Fl.Val, +w: Fl.Val) -> Fl.Val:
  Fl.Val.snoc(Snoc2(g, x, y), w)

def inv.one(+x: Fl.Val, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +i: Inv(ls, m, ks, e, g)) -> Inv(Rc.Levels.more(ls, 1n, m), 1n+m, ks, Fl.Val.snoc(e, x), Fl.Val.snoc(g, x)):
  %E.snoc.app(e, x) : Inv(Rc.Levels.more(ls, 1n, m), 1n+m, ks, _, Fl.Val.snoc(g, x))
  %E.snoc.app(g, x) : Inv(Rc.Levels.more(ls, 1n, m), 1n+m, ks, Fl.Val.append(e, Ba.One(x)), _)
  inv.app(1n, Ba.One(x), ls, m, ks, e, g, i, {==})

def inv.two(+x: Fl.Val, +y: Fl.Val, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +i: Inv(ls, m, ks, e, g)) -> Inv(Rc.Levels.more(ls, 2n, m), 2n+m, ks, Snoc2(e, x, y), Snoc2(g, x, y)):
  %Ba.app.two(e, x, y) : Inv(Rc.Levels.more(ls, 2n, m), 2n+m, ks, _, Snoc2(g, x, y))
  %Ba.app.two(g, x, y) : Inv(Rc.Levels.more(ls, 2n, m), 2n+m, ks, Fl.Val.append(e, Fl.Val.con{x, Ba.One(y)}), _)
  inv.app(2n, Fl.Val.con{x, Ba.One(y)}, ls, m, ks, e, g, i, {==})

def inv.three(+x: Fl.Val, +y: Fl.Val, +w: Fl.Val, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +i: Inv(ls, m, ks, e, g)) -> Inv(Rc.Levels.more(ls, 3n, m), 3n+m, ks, Snoc3(e, x, y, w), Snoc3(g, x, y, w)):
  %Ba.app.three(e, x, y, w) : Inv(Rc.Levels.more(ls, 3n, m), 3n+m, ks, _, Snoc3(g, x, y, w))
  %Ba.app.three(g, x, y, w) : Inv(Rc.Levels.more(ls, 3n, m), 3n+m, ks, Fl.Val.append(e, Fl.Val.con{x, Fl.Val.con{y, Ba.One(w)}}), _)
  inv.app(3n, Fl.Val.con{x, Fl.Val.con{y, Ba.One(w)}}, ls, m, ks, e, g, i, {==})

def lev.has(m: Maybe<&2, Nat>, +x: Fl.Val, +e: Fl.Val, +g: Fl.Val, h: Has(m, x, g)) -> Lev(m, Fl.Val.snoc(e, x), Fl.Val.length(e), g):
  match m:
    case Some{+j}:
      (x, (G.at.level(e, x, Fl.Val.length(e), {==}), h))
    case None{}:
      Unit{}

# a value of the old code that the new one has at l, or not at all
def inv.old(+l: Maybe<&2, Nat>, +x: Fl.Val, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +i: Inv(ls, m, ks, e, g), h: Has(l, x, g)) -> Inv(Rc.Levels.add(ls, l), m, ks, Fl.Val.snoc(e, x), g):
  (inv.len(ls, m, ks, e, g, i), (levs.join(ls, [l], 0n, e, g, Fl.Val.snoc(e, x), g, E.ext.snoc(e, x), E.ext.refl(g), inv.ls(ls, m, ks, e, g, i), (lev.has(l, x, e, g, h), E.len.snoc(e, x))), inv.ks(ls, m, ks, e, g, i)))
