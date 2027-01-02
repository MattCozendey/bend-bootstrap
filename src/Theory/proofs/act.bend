import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../../Solver/Core/proofs/meaning.bend as Mg
import ../impl.bend as Th

# Acts on a term
# ==============
#
# A shift, a substitution and a bound (Term.bound) do one thing: they keep the form of a term, and change its leaves, each
# by the number of binders around it. So two lists of acts are equal on a term when they are equal on each leaf (same).

# A bound: the names of free variables become indexes
# ---------------------------------------------------

def Next(m: Maybe<Nat>) -> Maybe<Nat>:
  match m:
    case None{}:
      m
    case Some{i}:
      Some{1n+i}

def Top.if(last: Bool, r: Maybe<Nat>) -> Maybe<Nat>:
  match last:
    case True{}:
      Some{0n}
    case False{}:
      Next(r)

# the index of the level j under n binders, the first one of the level 0
def Top(n: Nat, +j: Nat) -> Maybe<Nat>:
  match n:
    case 0n:
      None{}
    case 1n++p:
      Top.if(Nat.is_eq(j, p), Top(p, j))

# the index of the level j under n binders, the first one of the level lo
def Pass(lo: Nat, n: Nat, j: Nat) -> Maybe<Nat>:
  match lo n j:
    case 0n n j:
      Top(n, j)
    case 1n+l n 0n:
      None{}
    case 1n+l n 1n+i:
      Pass(l, n, i)

def Index.if(free: Bool, lo: Nat, n: Nat, j: Nat) -> Maybe<Nat>:
  match free:
    case True{}:
      Pass(lo, n, j)
    case False{}:
      None{}

# the index of the name k, or none when it is no free variable of these levels
def Index(k: Mg.Name, lo: Nat, n: Nat) -> Maybe<Nat>:
  match k:
    case Nil{}:
      None{}
    case Con{b, rest}:
      Index.if(Nat.is_eq(Word.to_nat(8n, b), 0n), lo, n, List.length(&2, Word(8n), rest))

# d: the binders of the term around it
def Ref.bound(m: Maybe<Nat>, k: Mg.Name, d: Nat) -> Bk.Term:
  match m:
    case None{}:
      Bk.Term.Ref{k}
    case Some{i}:
      Bk.Term.Var{Nat.add(i, d)}

# t under n binders more, whose indexes are in place of the free variables of the n levels from lo on
def Term.bound(t: Bk.Term, +lo: Nat, +n: Nat, +d: Nat) -> Bk.Term:
  match t:
    case Bk.Term.Var{+p0}:
      Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(p0, d), p0, n)}
    case Bk.Term.Ref{+p0}:
      Ref.bound(Index(p0, lo, n), p0, d)
    case Bk.Term.Ann{p0, p1}:
      Bk.Term.Ann{Term.bound(p0, lo, n, d), Term.bound(p1, lo, n, d)}
    case Bk.Term.Let{p0, p1, p2}:
      Bk.Term.Let{p0, Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, 1n+d)}
    case Bk.Term.Typ{p0}:
      Bk.Term.Typ{Term.bound(p0, lo, n, d)}
    case Bk.Term.Min{p0, p1}:
      Bk.Term.Min{Term.bound(p0, lo, n, d), Term.bound(p1, lo, n, d)}
    case Bk.Term.All{p0, p1, p2}:
      Bk.Term.All{p0, Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, 1n+d)}
    case Bk.Term.Lam{p0, p1}:
      Bk.Term.Lam{p0, Term.bound(p1, lo, n, 1n+d)}
    case Bk.Term.App{p0, p1, p2}:
      Bk.Term.App{p0, Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, d)}
    case Bk.Term.Sig{p0, p1, p2}:
      Bk.Term.Sig{p0, Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, 1n+d)}
    case Bk.Term.Tup{p0, p1, p2}:
      Bk.Term.Tup{p0, Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, d)}
    case Bk.Term.Prj{p0}:
      Bk.Term.Prj{Term.bound(p0, lo, n, d)}
    case Bk.Term.Enu{_}:
      t
    case Bk.Term.Lab{_}:
      t
    case Bk.Term.Mat{p0, p1, p2}:
      Bk.Term.Mat{p0, Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, d)}
    case Bk.Term.Efq{}:
      t
    case Bk.Term.Eql{p0, p1, p2}:
      Bk.Term.Eql{Term.bound(p0, lo, n, d), Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, d)}
    case Bk.Term.Rfl{}:
      t
    case Bk.Term.Rwt{p0, p1, p2}:
      Bk.Term.Rwt{Term.bound(p0, lo, n, d), Term.bound(p1, lo, n, 2n+d), Term.bound(p2, lo, n, d)}

# Forms
# -----

# the forms of a term with no part, one part, two and three
type F0 is Data:
  F0.enu{ks: List<&2, Mg.Name>}
  F0.lab{k: Mg.Name}
  F0.efq{}
  F0.rfl{}

type F1 is Data:
  F1.typ{}
  F1.lam{q: Bk.Quan}
  F1.prj{}

type F2 is Data:
  F2.ann{}
  F2.let{q: Bk.Quan}
  F2.min{}
  F2.all{q: Bk.Quan}
  F2.app{q: Bk.Quan}
  F2.sig{q: Bk.Quan}
  F2.tup{q: Bk.Quan}
  F2.mat{k: Mg.Name}

type F3 is Data:
  F3.eql{}
  F3.rwt{}

def of0(f: F0) -> Bk.Term:
  match f:
    case F0.enu{ks}:
      Bk.Term.Enu{ks}
    case F0.lab{k}:
      Bk.Term.Lab{k}
    case F0.efq{}:
      Bk.Term.Efq{}
    case F0.rfl{}:
      Bk.Term.Rfl{}

def of1(f: F1, a: Bk.Term) -> Bk.Term:
  match f:
    case F1.typ{}:
      Bk.Term.Typ{a}
    case F1.lam{q}:
      Bk.Term.Lam{q, a}
    case F1.prj{}:
      Bk.Term.Prj{a}

def of2(f: F2, a: Bk.Term, b: Bk.Term) -> Bk.Term:
  match f:
    case F2.ann{}:
      Bk.Term.Ann{a, b}
    case F2.let{q}:
      Bk.Term.Let{q, a, b}
    case F2.min{}:
      Bk.Term.Min{a, b}
    case F2.all{q}:
      Bk.Term.All{q, a, b}
    case F2.app{q}:
      Bk.Term.App{q, a, b}
    case F2.sig{q}:
      Bk.Term.Sig{q, a, b}
    case F2.tup{q}:
      Bk.Term.Tup{q, a, b}
    case F2.mat{k}:
      Bk.Term.Mat{k, a, b}

def of3(f: F3, a: Bk.Term, b: Bk.Term, c: Bk.Term) -> Bk.Term:
  match f:
    case F3.eql{}:
      Bk.Term.Eql{a, b, c}
    case F3.rwt{}:
      Bk.Term.Rwt{a, b, c}

# the binders around a part, with x of them around the term: of the one part, of the last of two, of the second of three
def up1(f: F1, x: Nat) -> Nat:
  match f:
    case F1.lam{_}:
      1n+x
    case _:
      x

def up2(f: F2, x: Nat) -> Nat:
  match f:
    case F2.let{_}:
      1n+x
    case F2.all{_}:
      1n+x
    case F2.sig{_}:
      1n+x
    case _:
      x

def up3(f: F3, x: Nat) -> Nat:
  match f:
    case F3.eql{}:
      x
    case F3.rwt{}:
      2n+x

# Places
# ------

# a place: x, and then 1 more or k more, in this order
type Off is Data:
  Off.up{}
  Off.add{k: Nat}

def Off.of(o: Off, x: Nat) -> Nat:
  match o:
    case Off.up{}:
      1n+x
    case Off.add{k}:
      Nat.add(x, k)

def at(ks: List<&2, Off>, x: Nat) -> Nat:
  match ks:
    case Nil{}:
      x
    case Con{o, rest}:
      at(rest, Off.of(o, x))

def Off.up(o: Off, -x: Nat) -> {Off.of(o, 1n+x) == 1n+Off.of(o, x) : Nat}:
  match o:
    case Off.up{}:
      {==}
    case Off.add{_}:
      {==}

def at_up(ks: List<&2, Off>, +x: Nat) -> {1n+at(ks, x) == at(ks, 1n+x) : Nat}:
  match ks:
    case Nil{}:
      {==}
    case Con{+o, +rest}:
      %Equal.sym(Nat, Off.of(o, 1n+x), 1n+Off.of(o, x), Off.up(o, x)) : {1n+at(Con{o, rest}, x) == at(rest, _) : Nat}
      at_up(rest, Off.of(o, x))

def at1(f: F1, +x: Nat, +ks: List<&2, Off>) -> {up1(f, at(ks, x)) == at(ks, up1(f, x)) : Nat}:
  match f:
    case F1.typ{}:
      {==}
    case F1.lam{_}:
      at_up(ks, x)
    case F1.prj{}:
      {==}

def at2(f: F2, +x: Nat, +ks: List<&2, Off>) -> {up2(f, at(ks, x)) == at(ks, up2(f, x)) : Nat}:
  match f:
    case F2.ann{}:
      {==}
    case F2.let{_}:
      at_up(ks, x)
    case F2.min{}:
      {==}
    case F2.all{_}:
      at_up(ks, x)
    case F2.app{_}:
      {==}
    case F2.sig{_}:
      at_up(ks, x)
    case F2.tup{_}:
      {==}
    case F2.mat{_}:
      {==}

def at3(f: F3, +x: Nat, +ks: List<&2, Off>) -> {up3(f, at(ks, x)) == at(ks, up3(f, x)) : Nat}:
  match f:
    case F3.eql{}:
      {==}
    case F3.rwt{}:
      %at_up(ks, 1n+x) : {2n+at(ks, x) == _ : Nat}
      %at_up(ks, x) : {1n+1n+at(ks, x) == 1n+_ : Nat}
      {==}

# Acts
# ----

type Act is Data:
  Act.shift{d: Nat, ks: List<&2, Off>}
  Act.subst{e: List<&2, Bk.Term>, ks: List<&2, Off>}
  Act.bound{lo: Nat, n: Nat, ks: List<&2, Off>}

def Act.ks(a: Act) -> List<&2, Off>:
  match a:
    case Act.shift{_, ks}:
      ks
    case Act.subst{_, ks}:
      ks
    case Act.bound{_, _, ks}:
      ks

# the act with the place c
def go(a: Act, +t: Bk.Term, +c: Nat) -> Bk.Term:
  match a:
    case Act.shift{+d, _}:
      Ev.Term.shift(t, d, c)
    case Act.subst{+e, _}:
      Ev.Term.subst(t, e, c)
    case Act.bound{+lo, +n, _}:
      Term.bound(t, lo, n, c)

def on(+a: Act, +x: Nat, +t: Bk.Term) -> Bk.Term:
  go(a, t, at(Act.ks(a), x))

def go0(a: Act, f: F0, -c: Nat) -> {go(a, of0(f), c) == of0(f) : Bk.Term}:
  match a f:
    case Act.shift{_, _} F0.enu{_}:
      {==}
    case _ F0.lab{_}:
      {==}
    case _ F0.efq{}:
      {==}
    case _ F0.rfl{}:
      {==}
    case Act.subst{_, _} F0.enu{_}:
      {==}
    case Act.bound{_, _, _} F0.enu{_}:
      {==}
def go1(a: Act, f: F1, -t: Bk.Term, -c: Nat) -> {go(a, of1(f, t), c) == of1(f, go(a, t, up1(f, c))) : Bk.Term}:
  match a f:
    case Act.shift{_, _} F1.typ{}:
      {==}
    case _ F1.lam{_}:
      {==}
    case _ F1.prj{}:
      {==}
    case Act.subst{_, _} F1.typ{}:
      {==}
    case Act.bound{_, _, _} F1.typ{}:
      {==}
def go2(a: Act, f: F2, -t: Bk.Term, -u: Bk.Term, -c: Nat) -> {go(a, of2(f, t, u), c) == of2(f, go(a, t, c), go(a, u, up2(f, c))) : Bk.Term}:
  match a f:
    case Act.shift{_, _} F2.ann{}:
      {==}
    case _ F2.let{_}:
      {==}
    case _ F2.min{}:
      {==}
    case _ F2.all{_}:
      {==}
    case _ F2.app{_}:
      {==}
    case _ F2.sig{_}:
      {==}
    case _ F2.tup{_}:
      {==}
    case _ F2.mat{_}:
      {==}
    case Act.subst{_, _} F2.ann{}:
      {==}
    case Act.bound{_, _, _} F2.ann{}:
      {==}
def go3(a: Act, f: F3, -t: Bk.Term, -u: Bk.Term, -v: Bk.Term, -c: Nat) -> {go(a, of3(f, t, u, v), c) == of3(f, go(a, t, c), go(a, u, up3(f, c)), go(a, v, c)) : Bk.Term}:
  match a f:
    case Act.shift{_, _} F3.eql{}:
      {==}
    case _ F3.rwt{}:
      {==}
    case Act.subst{_, _} F3.eql{}:
      {==}
    case Act.bound{_, _, _} F3.eql{}:
      {==}
# the acts, one after the other
def ons(as: List<&2, Act>, +x: Nat, +t: Bk.Term) -> Bk.Term:
  match as:
    case Nil{}:
      t
    case Con{+a, rest}:
      ons(rest, x, on(a, x, t))

def ons0(as: List<&2, Act>, +x: Nat, +f: F0) -> {ons(as, x, of0(f)) == of0(f) : Bk.Term}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      %Equal.sym(Bk.Term, on(a, x, of0(f)), of0(f), go0(a, f, at(Act.ks(a), x))) : {ons(rest, x, _) == of0(f) : Bk.Term}
      ons0(rest, x, f)

def ons1(as: List<&2, Act>, +x: Nat, +f: F1, +t: Bk.Term) -> {ons(as, x, of1(f, t)) == of1(f, ons(as, up1(f, x), t)) : Bk.Term}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +t1 = go(a, t, up1(f, at(Act.ks(a), x)))
      %at1(f, x, Act.ks(a)) : {ons(rest, x, on(a, x, of1(f, t))) == of1(f, ons(rest, up1(f, x), go(a, t, _))) : Bk.Term}
      %Equal.sym(Bk.Term, on(a, x, of1(f, t)), of1(f, t1), go1(a, f, t, at(Act.ks(a), x))) : {ons(rest, x, _) == of1(f, ons(rest, up1(f, x), t1)) : Bk.Term}
      ons1(rest, x, f, t1)

def ons2(as: List<&2, Act>, +x: Nat, +f: F2, +t: Bk.Term, +u: Bk.Term) -> {ons(as, x, of2(f, t, u)) == of2(f, ons(as, x, t), ons(as, up2(f, x), u)) : Bk.Term}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +c = at(Act.ks(a), x)
      %at2(f, x, Act.ks(a)) : {ons(rest, x, on(a, x, of2(f, t, u))) == of2(f, ons(rest, x, go(a, t, c)), ons(rest, up2(f, x), go(a, u, _))) : Bk.Term}
      %Equal.sym(Bk.Term, on(a, x, of2(f, t, u)), of2(f, go(a, t, c), go(a, u, up2(f, c))), go2(a, f, t, u, c)) : {ons(rest, x, _) == of2(f, ons(rest, x, go(a, t, c)), ons(rest, up2(f, x), go(a, u, up2(f, c)))) : Bk.Term}
      ons2(rest, x, f, go(a, t, c), go(a, u, up2(f, c)))

def ons3(as: List<&2, Act>, +x: Nat, +f: F3, +t: Bk.Term, +u: Bk.Term, +v: Bk.Term) -> {ons(as, x, of3(f, t, u, v)) == of3(f, ons(as, x, t), ons(as, up3(f, x), u), ons(as, x, v)) : Bk.Term}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +c = at(Act.ks(a), x)
      %at3(f, x, Act.ks(a)) : {ons(rest, x, on(a, x, of3(f, t, u, v))) == of3(f, ons(rest, x, go(a, t, c)), ons(rest, up3(f, x), go(a, u, _)), ons(rest, x, go(a, v, c))) : Bk.Term}
      %Equal.sym(Bk.Term, on(a, x, of3(f, t, u, v)), of3(f, go(a, t, c), go(a, u, up3(f, c)), go(a, v, c)), go3(a, f, t, u, v, c)) : {ons(rest, x, _) == of3(f, ons(rest, x, go(a, t, c)), ons(rest, up3(f, x), go(a, u, up3(f, c))), ons(rest, x, go(a, v, c))) : Bk.Term}
      ons3(rest, x, f, go(a, t, c), go(a, u, up3(f, c)), go(a, v, c))

# What a term must be
# -------------------

# any: the trivial one, which a template needs as an example
type Cond is Data:
  Cond.any{}
  Cond.closed{ks: List<&2, Off>}
  Cond.below{l: Nat}
  Cond.lacks{ks: List<&2, Off>}
  Cond.loose{ks: List<&2, Off>}

def Cond.ks(c: Cond) -> List<&2, Off>:
  match c:
    case Cond.any{}:
      Nil{}
    case Cond.closed{ks}:
      ks
    case Cond.below{_}:
      Nil{}
    case Cond.lacks{ks}:
      ks
    case Cond.loose{ks}:
      ks

def ok(c: Cond, +t: Bk.Term, +p: Nat) -> Bool:
  match c:
    case Cond.any{}:
      True{}
    case Cond.closed{_}:
      Th.Term.is_closed(t, p)
    case Cond.below{l}:
      Mg.Term.below(t, l)
    case Cond.lacks{_}:
      Mg.Term.lacks(t, p)
    case Cond.loose{_}:
      Mg.is_le.of2(t, p)

def le_sub(k: Nat, a: Nat, d: Nat, h: K.Yes(Nat.is_le(Nat.sub(a, k), d))) -> K.Yes.of5(a, k, d):
  match k a:
    case 0n a:
      %K.sub.zero(a) : K.Yes(Nat.is_le(_, d))
      h
    case 1n+k 0n:
      {==}
    case 1n+k 1n+a:
      le_sub(k, a, d, h)

def most_is(a: Nat, +b: Nat, +d: Nat) -> {Nat.is_le(Nat.max(a, b), d) == Bool.and(Nat.is_le(a, d), Nat.is_le(b, d)) : Bool}:
  match a b d:
    case 0n b d:
      (%Equal.sym(Bool, Nat.is_le(0n, d), True{}, K.le.of_zero(d)) : {Nat.is_le(b, d) == Bool.and(_, Nat.is_le(b, d)) : Bool}; {==})
    case 1n++a 0n d:
      %Equal.sym(Bool, Nat.is_le(0n, d), True{}, K.le.of_zero(d)) : {Nat.is_le(1n+a, d) == Bool.and(Nat.is_le(1n+a, d), _) : Bool}
      Equal.sym(Bool, Bool.and(Nat.is_le(1n+a, d), True{}), Nat.is_le(1n+a, d), K.and.t(Nat.is_le(1n+a, d)))
    case 1n+a 1n+b 0n:
      {==}
    case 1n+a 1n+b 1n+d:
      most_is(a, b, d)

def under_is(k: Nat, a: Nat, d: Nat) -> {Nat.is_le(Nat.sub(a, k), d) == Nat.is_le(a, Nat.add(k, d)) : Bool}:
  match k a:
    case 0n +a:
      %Equal.sym(Nat, Nat.sub(a, 0n), a, K.sub.zero(a)) : {Nat.is_le(_, d) == Nat.is_le(a, d) : Bool}
      {==}
    case 1n+k 0n:
      K.le.of_zero(d)
    case 1n+k 1n+a:
      under_is(k, a, d)

def most_two(k: Nat, +a: Nat, +b: Nat, +d: Nat) -> {Nat.is_le(Nat.max(a, Nat.sub(b, k)), d) == Bool.and(Nat.is_le(a, d), Nat.is_le(b, Nat.add(k, d))) : Bool}:
  +k = k
  %under_is(k, b, d) : {Nat.is_le(Nat.max(a, Nat.sub(b, k)), d) == Bool.and(Nat.is_le(a, d), _) : Bool}
  most_is(a, Nat.sub(b, k), d)

def ok0(c: Cond, f: F0, p: Nat) -> K.Yes(ok(c, of0(f), p)):
  match c f:
    case Cond.any{} F0.enu{_}:
      {==}
    case Cond.any{} F0.lab{_}:
      {==}
    case Cond.any{} F0.efq{}:
      {==}
    case Cond.any{} F0.rfl{}:
      {==}
    case Cond.closed{_} F0.enu{_}:
      {==}
    case Cond.closed{_} F0.lab{_}:
      {==}
    case Cond.closed{_} F0.efq{}:
      {==}
    case Cond.closed{_} F0.rfl{}:
      {==}
    case Cond.below{_} F0.enu{_}:
      {==}
    case Cond.below{_} F0.lab{_}:
      {==}
    case Cond.below{_} F0.efq{}:
      {==}
    case Cond.below{_} F0.rfl{}:
      {==}
    case Cond.lacks{_} F0.enu{_}:
      {==}
    case Cond.lacks{_} F0.lab{_}:
      {==}
    case Cond.lacks{_} F0.efq{}:
      {==}
    case Cond.lacks{_} F0.rfl{}:
      {==}
    case Cond.loose{_} F0.enu{_}:
      K.le.of_zero(p)
    case Cond.loose{_} F0.lab{_}:
      K.le.of_zero(p)
    case Cond.loose{_} F0.efq{}:
      K.le.of_zero(p)
    case Cond.loose{_} F0.rfl{}:
      K.le.of_zero(p)

def six(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: K.Yes(Bool.and(a, Bool.and(b, c))), +h: K.Yes(Bool.and(d, Bool.and(e, f)))) -> K.Yes(Bool.and(Bool.and(a, d), Bool.and(Bool.and(b, e), Bool.and(c, f)))):
  +bc = Bool.and(b, c)
  +ef = Bool.and(e, f)
  +g2 = K.and.r(a, bc, g)
  +h2 = K.and.r(d, ef, h)
  K.and.i(Bool.and(a, d), Bool.and(Bool.and(b, e), Bool.and(c, f)), K.and.i(a, d, K.and.l(a, bc, g), K.and.l(d, ef, h)), K.and.i(Bool.and(b, e), Bool.and(c, f), K.and.i(b, e, K.and.l(b, c, g2), K.and.l(e, f, h2)), K.and.i(c, f, K.and.r(b, c, g2), K.and.r(e, f, h2))))

def ok1(c: Cond, f: F1, +t: Bk.Term, +p: Nat) -> {ok(c, of1(f, t), p) == ok(c, t, up1(f, p)) : Bool}:
  match c f:
    case Cond.any{} F1.typ{}:
      {==}
    case Cond.any{} F1.lam{_}:
      {==}
    case Cond.any{} F1.prj{}:
      {==}
    case Cond.closed{_} F1.typ{}:
      {==}
    case Cond.closed{_} F1.lam{_}:
      {==}
    case Cond.closed{_} F1.prj{}:
      {==}
    case Cond.below{_} F1.typ{}:
      {==}
    case Cond.below{_} F1.lam{_}:
      {==}
    case Cond.below{_} F1.prj{}:
      {==}
    case Cond.lacks{_} F1.typ{}:
      {==}
    case Cond.lacks{_} F1.lam{_}:
      {==}
    case Cond.lacks{_} F1.prj{}:
      {==}
    case Cond.loose{_} F1.typ{}:
      {==}
    case Cond.loose{_} F1.lam{_}:
      under_is(1n, Mg.Term.loose(t), p)
    case Cond.loose{_} F1.prj{}:
      {==}

def ok2(c: Cond, f: F2, +t: Bk.Term, +u: Bk.Term, +p: Nat) -> {ok(c, of2(f, t, u), p) == Bool.and(ok(c, t, p), ok(c, u, up2(f, p))) : Bool}:
  match c f:
    case Cond.any{} F2.ann{}:
      {==}
    case Cond.any{} F2.let{_}:
      {==}
    case Cond.any{} F2.min{}:
      {==}
    case Cond.any{} F2.all{_}:
      {==}
    case Cond.any{} F2.app{_}:
      {==}
    case Cond.any{} F2.sig{_}:
      {==}
    case Cond.any{} F2.tup{_}:
      {==}
    case Cond.any{} F2.mat{_}:
      {==}
    case Cond.closed{_} F2.ann{}:
      {==}
    case Cond.closed{_} F2.let{_}:
      {==}
    case Cond.closed{_} F2.min{}:
      {==}
    case Cond.closed{_} F2.all{_}:
      {==}
    case Cond.closed{_} F2.app{_}:
      {==}
    case Cond.closed{_} F2.sig{_}:
      {==}
    case Cond.closed{_} F2.tup{_}:
      {==}
    case Cond.closed{_} F2.mat{_}:
      {==}
    case Cond.below{_} F2.ann{}:
      {==}
    case Cond.below{_} F2.let{_}:
      {==}
    case Cond.below{_} F2.min{}:
      {==}
    case Cond.below{_} F2.all{_}:
      {==}
    case Cond.below{_} F2.app{_}:
      {==}
    case Cond.below{_} F2.sig{_}:
      {==}
    case Cond.below{_} F2.tup{_}:
      {==}
    case Cond.below{_} F2.mat{_}:
      {==}
    case Cond.lacks{_} F2.ann{}:
      {==}
    case Cond.lacks{_} F2.let{_}:
      {==}
    case Cond.lacks{_} F2.min{}:
      {==}
    case Cond.lacks{_} F2.all{_}:
      {==}
    case Cond.lacks{_} F2.app{_}:
      {==}
    case Cond.lacks{_} F2.sig{_}:
      {==}
    case Cond.lacks{_} F2.tup{_}:
      {==}
    case Cond.lacks{_} F2.mat{_}:
      {==}
    case Cond.loose{_} F2.ann{}:
      most_is(Mg.Term.loose(t), Mg.Term.loose(u), p)
    case Cond.loose{_} F2.let{_}:
      most_two(1n, Mg.Term.loose(t), Mg.Term.loose(u), p)
    case Cond.loose{_} F2.min{}:
      most_is(Mg.Term.loose(t), Mg.Term.loose(u), p)
    case Cond.loose{_} F2.all{_}:
      most_two(1n, Mg.Term.loose(t), Mg.Term.loose(u), p)
    case Cond.loose{_} F2.app{_}:
      most_is(Mg.Term.loose(t), Mg.Term.loose(u), p)
    case Cond.loose{_} F2.sig{_}:
      most_two(1n, Mg.Term.loose(t), Mg.Term.loose(u), p)
    case Cond.loose{_} F2.tup{_}:
      most_is(Mg.Term.loose(t), Mg.Term.loose(u), p)
    case Cond.loose{_} F2.mat{_}:
      most_is(Mg.Term.loose(t), Mg.Term.loose(u), p)

def ok3(c: Cond, f: F3, +t: Bk.Term, +u: Bk.Term, +v: Bk.Term, +p: Nat) -> {ok(c, of3(f, t, u, v), p) == Bool.and(ok(c, t, p), Bool.and(ok(c, u, up3(f, p)), ok(c, v, p))) : Bool}:
  match c f:
    case Cond.any{} F3.eql{}:
      {==}
    case Cond.any{} F3.rwt{}:
      {==}
    case Cond.closed{_} F3.eql{}:
      K.assoc(Th.Term.is_closed(t, p), Th.Term.is_closed(u, p), Th.Term.is_closed(v, p))
    case Cond.closed{_} F3.rwt{}:
      K.assoc(Th.Term.is_closed(t, p), Th.Term.is_closed(u, 2n+p), Th.Term.is_closed(v, p))
    case Cond.below{_} F3.eql{}:
      {==}
    case Cond.below{_} F3.rwt{}:
      {==}
    case Cond.lacks{_} F3.eql{}:
      {==}
    case Cond.lacks{_} F3.rwt{}:
      {==}
    case Cond.loose{_} F3.eql{}:
      -t3 = Mg.is_le.of2(v, p)
      -t2 = Nat.is_le(Nat.max(Mg.Term.loose(t), Mg.Term.loose(u)), p)
      -t1 = Bool.and(Mg.is_le.of2(t, p), Bool.and(Mg.is_le.of2(u, p), t3))
      (%Equal.sym(Bool, Nat.is_le(Nat.max(Nat.max(Mg.Term.loose(t), Mg.Term.loose(u)), Mg.Term.loose(v)), p), Bool.and(t2, t3), most_is(Nat.max(Mg.Term.loose(t), Mg.Term.loose(u)), Mg.Term.loose(v), p)) : {_ == t1 : Bool}; %Equal.sym(Bool, t2, Bool.and(Mg.is_le.of2(t, p), Mg.is_le.of2(u, p)), most_is(Mg.Term.loose(t), Mg.Term.loose(u), p)) : {Bool.and(_, t3) == t1 : Bool}; K.assoc(Mg.is_le.of2(t, p), Mg.is_le.of2(u, p), t3))
    case Cond.loose{_} F3.rwt{}:
      -t6 = Mg.is_le.of2(v, p)
      -t5 = Nat.is_le(Nat.max(Mg.Term.loose(t), Nat.sub(Mg.Term.loose(u), 2n)), p)
      -t4 = Nat.is_le(Mg.Term.loose(u), 2n+p)
      -t7 = Bool.and(Mg.is_le.of2(t, p), Bool.and(t4, t6))
      (%Equal.sym(Bool, Nat.is_le(Nat.max(Nat.max(Mg.Term.loose(t), Nat.sub(Mg.Term.loose(u), 2n)), Mg.Term.loose(v)), p), Bool.and(t5, t6), most_is(Nat.max(Mg.Term.loose(t), Nat.sub(Mg.Term.loose(u), 2n)), Mg.Term.loose(v), p)) : {_ == t7 : Bool}; %Equal.sym(Bool, t5, Bool.and(Mg.is_le.of2(t, p), t4), most_two(2n, Mg.Term.loose(t), Mg.Term.loose(u), p)) : {Bool.and(_, t6) == t7 : Bool}; K.assoc(Mg.is_le.of2(t, p), t4, t6))

# each of cs holds of t, with x binders around it
def oks(cs: List<&2, Cond>, +x: Nat, +t: Bk.Term) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{+c, rest}:
      Bool.and(ok(c, t, at(Cond.ks(c), x)), oks(rest, x, t))

def Oks(cs: List<&2, Cond>, +x: Nat, +t: Bk.Term) -> Data:
  K.Yes(oks(cs, x, t))

def oks1(cs: List<&2, Cond>, +x: Nat, +f: F1, +t: Bk.Term, +h: Oks(cs, x, of1(f, t))) -> Oks(cs, up1(f, x), t):
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +p = at(Cond.ks(c), x)
      +w = of1(f, t)
      K.and.i(ok(c, t, at(Cond.ks(c), up1(f, x))), oks(rest, up1(f, x), t), (%at1(f, x, Cond.ks(c)) : K.Yes(ok(c, t, _)); %ok1(c, f, t, p) : K.Yes(_); K.and.l(ok(c, w, p), oks(rest, x, w), h)), oks1(rest, x, f, t, K.and.r(ok(c, w, p), oks(rest, x, w), h)))

def oks2.a(cs: List<&2, Cond>, +x: Nat, +f: F2, +t: Bk.Term, +u: Bk.Term, +h: Oks(cs, x, of2(f, t, u))) -> Oks(cs, x, t):
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +p = at(Cond.ks(c), x)
      +w = of2(f, t, u)
      K.and.i(ok(c, t, p), oks(rest, x, t), K.and.l(ok(c, t, p), ok(c, u, up2(f, p)), (%ok2(c, f, t, u, p) : K.Yes(_); K.and.l(ok(c, w, p), oks(rest, x, w), h))), oks2.a(rest, x, f, t, u, K.and.r(ok(c, w, p), oks(rest, x, w), h)))

def oks2.b(cs: List<&2, Cond>, +x: Nat, +f: F2, +t: Bk.Term, +u: Bk.Term, +h: Oks(cs, x, of2(f, t, u))) -> Oks(cs, up2(f, x), u):
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +p = at(Cond.ks(c), x)
      +w = of2(f, t, u)
      K.and.i(ok(c, u, at(Cond.ks(c), up2(f, x))), oks(rest, up2(f, x), u), (%at2(f, x, Cond.ks(c)) : K.Yes(ok(c, u, _)); K.and.r(ok(c, t, p), ok(c, u, up2(f, p)), (%ok2(c, f, t, u, p) : K.Yes(_); K.and.l(ok(c, w, p), oks(rest, x, w), h)))), oks2.b(rest, x, f, t, u, K.and.r(ok(c, w, p), oks(rest, x, w), h)))

# the three parts, as a form of two: the first, and the others in turn
def oks3(cs: List<&2, Cond>, +x: Nat, +f: F3, +t: Bk.Term, +u: Bk.Term, +v: Bk.Term, +h: Oks(cs, x, of3(f, t, u, v))) -> K.Yes(Bool.and(oks(cs, x, t), Bool.and(oks(cs, up3(f, x), u), oks(cs, x, v)))):
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +p = at(Cond.ks(c), x)
      +w = of3(f, t, u, v)
      %at3(f, x, Cond.ks(c)) : K.Yes(Bool.and(Bool.and(ok(c, t, p), oks(rest, x, t)), Bool.and(Bool.and(ok(c, u, _), oks(rest, up3(f, x), u)), Bool.and(ok(c, v, p), oks(rest, x, v)))))
      six(ok(c, t, p), ok(c, u, up3(f, p)), ok(c, v, p), oks(rest, x, t), oks(rest, up3(f, x), u), oks(rest, x, v), (%ok3(c, f, t, u, v, p) : K.Yes(_); K.and.l(ok(c, w, p), oks(rest, x, w), h)), oks3(rest, x, f, t, u, v, K.and.r(ok(c, w, p), oks(rest, x, w), h)))

# Of the leaves, so of each term
# ------------------------------
# what a law or a leaf is about
type G is Data:
  G{a: Nat, b: Nat, c: Nat, d: Nat, e: List<&2, Bk.Term>, u: Bk.Term, v: Bk.Term}

# the one that says nothing
def G0() -> G:
  G{0n, 0n, 0n, 0n, Nil{}, Bk.Term.Efq{}, Bk.Term.Efq{}}

type Leaf is Data:
  Leaf.var{i: Nat}
  Leaf.ref{k: Mg.Name}

def Leaf.tm(l: Leaf) -> Bk.Term:
  match l:
    case Leaf.var{i}:
      Bk.Term.Var{i}
    case Leaf.ref{k}:
      Bk.Term.Ref{k}

# a term that is cs is c after the acts as
type Imp is Data:
  Imp{as: List<&2, Act>, cs: List<&2, Cond>, c: Cond}

def Imp.as(w: Imp) -> List<&2, Act>:
  match w:
    case Imp{as, _, _}:
      as

def Imp.cs(w: Imp) -> List<&2, Cond>:
  match w:
    case Imp{_, cs, _}:
      cs

def Imp.c(w: Imp) -> Cond:
  match w:
    case Imp{_, _, c}:
      c

def Given(+w: Imp, +x: Nat, +t: Bk.Term) -> Data:
  Oks(Imp.cs(w), x, t)

def Has(+w: Imp, +x: Nat, +t: Bk.Term) -> Data:
  K.Yes(ok(Imp.c(w), ons(Imp.as(w), x, t), at(Cond.ks(Imp.c(w)), x)))

def has0(+w: Imp, +f: F0, +x: Nat) -> Has(w, x, of0(f)):
  %Equal.sym(Bk.Term, ons(Imp.as(w), x, of0(f)), of0(f), ons0(Imp.as(w), x, f)) : K.Yes(ok(Imp.c(w), _, at(Cond.ks(Imp.c(w)), x)))
  ok0(Imp.c(w), f, at(Cond.ks(Imp.c(w)), x))

def has1(+w: Imp, +f: F1, +t: Bk.Term, +x: Nat, h: Has(w, up1(f, x), t)) -> Has(w, x, of1(f, t)):
  +t1 = Cond.ks(Imp.c(w))
  +a = ons(Imp.as(w), up1(f, x), t)
  %Equal.sym(Bk.Term, ons(Imp.as(w), x, of1(f, t)), of1(f, a), ons1(Imp.as(w), x, f, t)) : K.Yes(ok(Imp.c(w), _, at(t1, x)))
  +p = at(t1, x)
  %Equal.sym(Bool, ok(Imp.c(w), of1(f, a), p), ok(Imp.c(w), a, up1(f, p)), ok1(Imp.c(w), f, a, p)) : K.Yes(_)
  %Equal.sym(Nat, up1(f, p), at(t1, up1(f, x)), at1(f, x, t1)) : K.Yes(ok(Imp.c(w), a, _))
  h

def has2(+w: Imp, +f: F2, +t: Bk.Term, +u: Bk.Term, +x: Nat, h: Has(w, x, t), g: Has(w, up2(f, x), u)) -> Has(w, x, of2(f, t, u)):
  +t1 = Cond.ks(Imp.c(w))
  +a = ons(Imp.as(w), x, t)
  +b = ons(Imp.as(w), up2(f, x), u)
  %Equal.sym(Bk.Term, ons(Imp.as(w), x, of2(f, t, u)), of2(f, a, b), ons2(Imp.as(w), x, f, t, u)) : K.Yes(ok(Imp.c(w), _, at(t1, x)))
  +p = at(t1, x)
  %Equal.sym(Bool, ok(Imp.c(w), of2(f, a, b), p), Bool.and(ok(Imp.c(w), a, p), ok(Imp.c(w), b, up2(f, p))), ok2(Imp.c(w), f, a, b, p)) : K.Yes(_)
  %Equal.sym(Nat, up2(f, p), at(t1, up2(f, x)), at2(f, x, t1)) : K.Yes(Bool.and(ok(Imp.c(w), a, p), ok(Imp.c(w), b, _)))
  K.and.i(ok(Imp.c(w), a, p), ok(Imp.c(w), b, at(t1, up2(f, x))), h, g)

def has3(+w: Imp, +f: F3, +t: Bk.Term, +u: Bk.Term, +v: Bk.Term, +x: Nat, h: Has(w, x, t), g: Has(w, up3(f, x), u), k: Has(w, x, v)) -> Has(w, x, of3(f, t, u, v)):
  +t1 = Cond.ks(Imp.c(w))
  +a = ons(Imp.as(w), x, t)
  +b = ons(Imp.as(w), up3(f, x), u)
  +c = ons(Imp.as(w), x, v)
  %Equal.sym(Bk.Term, ons(Imp.as(w), x, of3(f, t, u, v)), of3(f, a, b, c), ons3(Imp.as(w), x, f, t, u, v)) : K.Yes(ok(Imp.c(w), _, at(t1, x)))
  +p = at(t1, x)
  -t2 = ok(Imp.c(w), c, p)
  %Equal.sym(Bool, ok(Imp.c(w), of3(f, a, b, c), p), Bool.and(ok(Imp.c(w), a, p), Bool.and(ok(Imp.c(w), b, up3(f, p)), t2)), ok3(Imp.c(w), f, a, b, c, p)) : K.Yes(_)
  %Equal.sym(Nat, up3(f, p), at(t1, up3(f, x)), at3(f, x, t1)) : K.Yes(Bool.and(ok(Imp.c(w), a, p), Bool.and(ok(Imp.c(w), b, _), t2)))
  K.and.i(ok(Imp.c(w), a, p), Bool.and(ok(Imp.c(w), b, at(t1, up3(f, x))), t2), h, K.and.i(ok(Imp.c(w), b, at(t1, up3(f, x))), t2, g, k))

def hold(~Z: Data, ~lw: Z -> Imp, ~leaf: @+g: Z -> @+x: Nat -> @+l: Leaf -> @h: Given(lw(g), x, Leaf.tm(l)) -> Has(lw(g), x, Leaf.tm(l)), t: Bk.Term, +z: Z, +d: Nat, +h: Given(lw(z), d, t)) -> Has(lw(z), d, t):
  match t:
    case Bk.Term.Var{+i}:
      leaf(z, d, Leaf.var{i}, h)
    case Bk.Term.Ref{+k}:
      leaf(z, d, Leaf.ref{k}, h)
    case Bk.Term.Ann{+x, +T}:
      has2(lw(z), F2.ann{}, x, T, d, hold(~Z, ~lw, ~leaf, x, z, d, oks2.a(Imp.cs(lw(z)), d, F2.ann{}, x, T, h)), hold(~Z, ~lw, ~leaf, T, z, d, oks2.b(Imp.cs(lw(z)), d, F2.ann{}, x, T, h)))
    case Bk.Term.Let{+q, +v, +f}:
      has2(lw(z), F2.let{q}, v, f, d, hold(~Z, ~lw, ~leaf, v, z, d, oks2.a(Imp.cs(lw(z)), d, F2.let{q}, v, f, h)), hold(~Z, ~lw, ~leaf, f, z, 1n+d, oks2.b(Imp.cs(lw(z)), d, F2.let{q}, v, f, h)))
    case Bk.Term.Typ{+x}:
      has1(lw(z), F1.typ{}, x, d, hold(~Z, ~lw, ~leaf, x, z, d, oks1(Imp.cs(lw(z)), d, F1.typ{}, x, h)))
    case Bk.Term.Min{+a, +b}:
      has2(lw(z), F2.min{}, a, b, d, hold(~Z, ~lw, ~leaf, a, z, d, oks2.a(Imp.cs(lw(z)), d, F2.min{}, a, b, h)), hold(~Z, ~lw, ~leaf, b, z, d, oks2.b(Imp.cs(lw(z)), d, F2.min{}, a, b, h)))
    case Bk.Term.All{+q, +A, +B}:
      has2(lw(z), F2.all{q}, A, B, d, hold(~Z, ~lw, ~leaf, A, z, d, oks2.a(Imp.cs(lw(z)), d, F2.all{q}, A, B, h)), hold(~Z, ~lw, ~leaf, B, z, 1n+d, oks2.b(Imp.cs(lw(z)), d, F2.all{q}, A, B, h)))
    case Bk.Term.Lam{+q, +f}:
      has1(lw(z), F1.lam{q}, f, d, hold(~Z, ~lw, ~leaf, f, z, 1n+d, oks1(Imp.cs(lw(z)), d, F1.lam{q}, f, h)))
    case Bk.Term.App{+q, +f, +x}:
      has2(lw(z), F2.app{q}, f, x, d, hold(~Z, ~lw, ~leaf, f, z, d, oks2.a(Imp.cs(lw(z)), d, F2.app{q}, f, x, h)), hold(~Z, ~lw, ~leaf, x, z, d, oks2.b(Imp.cs(lw(z)), d, F2.app{q}, f, x, h)))
    case Bk.Term.Sig{+q, +A, +B}:
      has2(lw(z), F2.sig{q}, A, B, d, hold(~Z, ~lw, ~leaf, A, z, d, oks2.a(Imp.cs(lw(z)), d, F2.sig{q}, A, B, h)), hold(~Z, ~lw, ~leaf, B, z, 1n+d, oks2.b(Imp.cs(lw(z)), d, F2.sig{q}, A, B, h)))
    case Bk.Term.Tup{+q, +a, +b}:
      has2(lw(z), F2.tup{q}, a, b, d, hold(~Z, ~lw, ~leaf, a, z, d, oks2.a(Imp.cs(lw(z)), d, F2.tup{q}, a, b, h)), hold(~Z, ~lw, ~leaf, b, z, d, oks2.b(Imp.cs(lw(z)), d, F2.tup{q}, a, b, h)))
    case Bk.Term.Prj{+x}:
      has1(lw(z), F1.prj{}, x, d, hold(~Z, ~lw, ~leaf, x, z, d, oks1(Imp.cs(lw(z)), d, F1.prj{}, x, h)))
    case Bk.Term.Enu{+ks}:
      has0(lw(z), F0.enu{ks}, d)
    case Bk.Term.Lab{+k}:
      has0(lw(z), F0.lab{k}, d)
    case Bk.Term.Mat{+k, +g, +w}:
      has2(lw(z), F2.mat{k}, g, w, d, hold(~Z, ~lw, ~leaf, g, z, d, oks2.a(Imp.cs(lw(z)), d, F2.mat{k}, g, w, h)), hold(~Z, ~lw, ~leaf, w, z, d, oks2.b(Imp.cs(lw(z)), d, F2.mat{k}, g, w, h)))
    case Bk.Term.Efq{}:
      has0(lw(z), F0.efq{}, d)
    case Bk.Term.Eql{+a, +b, +T}:
      -t2 = oks(Imp.cs(lw(z)), d, T)
      -t1 = Bool.and(oks(Imp.cs(lw(z)), d, b), t2)
      has3(lw(z), F3.eql{}, a, b, T, d, hold(~Z, ~lw, ~leaf, a, z, d, K.and.l(oks(Imp.cs(lw(z)), d, a), t1, oks3(Imp.cs(lw(z)), d, F3.eql{}, a, b, T, h))), hold(~Z, ~lw, ~leaf, b, z, d, K.and.l(oks(Imp.cs(lw(z)), d, b), t2, K.and.r(oks(Imp.cs(lw(z)), d, a), t1, oks3(Imp.cs(lw(z)), d, F3.eql{}, a, b, T, h)))), hold(~Z, ~lw, ~leaf, T, z, d, K.and.r(oks(Imp.cs(lw(z)), d, b), t2, K.and.r(oks(Imp.cs(lw(z)), d, a), t1, oks3(Imp.cs(lw(z)), d, F3.eql{}, a, b, T, h)))))
    case Bk.Term.Rfl{}:
      has0(lw(z), F0.rfl{}, d)
    case Bk.Term.Rwt{+y, +P, +f}:
      -t4 = oks(Imp.cs(lw(z)), d, f)
      -t3 = Bool.and(oks(Imp.cs(lw(z)), 2n+d, P), t4)
      has3(lw(z), F3.rwt{}, y, P, f, d, hold(~Z, ~lw, ~leaf, y, z, d, K.and.l(oks(Imp.cs(lw(z)), d, y), t3, oks3(Imp.cs(lw(z)), d, F3.rwt{}, y, P, f, h))), hold(~Z, ~lw, ~leaf, P, z, 2n+d, K.and.l(oks(Imp.cs(lw(z)), 2n+d, P), t4, K.and.r(oks(Imp.cs(lw(z)), d, y), t3, oks3(Imp.cs(lw(z)), d, F3.rwt{}, y, P, f, h)))), hold(~Z, ~lw, ~leaf, f, z, d, K.and.r(oks(Imp.cs(lw(z)), 2n+d, P), t4, K.and.r(oks(Imp.cs(lw(z)), d, y), t3, oks3(Imp.cs(lw(z)), d, F3.rwt{}, y, P, f, h)))))

# Equal on the leaves, so equal
# -----------------------------

# the acts as and bs do the same to a term that is cs
type Law is Data:
  Law{as: List<&2, Act>, bs: List<&2, Act>, cs: List<&2, Cond>}

def Law.as(w: Law) -> List<&2, Act>:
  match w:
    case Law{as, _, _}:
      as

def Law.bs(w: Law) -> List<&2, Act>:
  match w:
    case Law{_, bs, _}:
      bs

def Law.cs(w: Law) -> List<&2, Cond>:
  match w:
    case Law{_, _, cs}:
      cs

def Is(+w: Law, +x: Nat, +t: Bk.Term) -> Data:
  {ons(Law.as(w), x, t) == ons(Law.bs(w), x, t) : Bk.Term}

def Of(+w: Law, +x: Nat, +t: Bk.Term) -> Data:
  Oks(Law.cs(w), x, t)

def is0(+w: Law, +x: Nat, +f: F0) -> Is(w, x, of0(f)):
  %Equal.sym(Bk.Term, ons(Law.bs(w), x, of0(f)), of0(f), ons0(Law.bs(w), x, f)) : {ons(Law.as(w), x, of0(f)) == _ : Bk.Term}
  ons0(Law.as(w), x, f)

def is1(+w: Law, +x: Nat, +f: F1, +t: Bk.Term, e: Is(w, up1(f, x), t)) -> Is(w, x, of1(f, t)):
  +a = ons(Law.as(w), up1(f, x), t)
  %Equal.sym(Bk.Term, ons(Law.as(w), x, of1(f, t)), of1(f, a), ons1(Law.as(w), x, f, t)) : {_ == ons(Law.bs(w), x, of1(f, t)) : Bk.Term}
  %Equal.sym(Bk.Term, ons(Law.bs(w), x, of1(f, t)), of1(f, ons(Law.bs(w), up1(f, x), t)), ons1(Law.bs(w), x, f, t)) : {of1(f, a) == _ : Bk.Term}
  %e : {of1(f, a) == of1(f, _) : Bk.Term}
  {==}

def is2(+w: Law, +x: Nat, +f: F2, +t: Bk.Term, +u: Bk.Term, et: Is(w, x, t), eu: Is(w, up2(f, x), u)) -> Is(w, x, of2(f, t, u)):
  +a = ons(Law.as(w), x, t)
  +b = ons(Law.as(w), up2(f, x), u)
  %Equal.sym(Bk.Term, ons(Law.as(w), x, of2(f, t, u)), of2(f, a, b), ons2(Law.as(w), x, f, t, u)) : {_ == ons(Law.bs(w), x, of2(f, t, u)) : Bk.Term}
  %Equal.sym(Bk.Term, ons(Law.bs(w), x, of2(f, t, u)), of2(f, ons(Law.bs(w), x, t), ons(Law.bs(w), up2(f, x), u)), ons2(Law.bs(w), x, f, t, u)) : {of2(f, a, b) == _ : Bk.Term}
  %et : {of2(f, a, b) == of2(f, _, ons(Law.bs(w), up2(f, x), u)) : Bk.Term}
  %eu : {of2(f, a, b) == of2(f, a, _) : Bk.Term}
  {==}

def is3(+w: Law, +x: Nat, +f: F3, +t: Bk.Term, +u: Bk.Term, +v: Bk.Term, et: Is(w, x, t), eu: Is(w, up3(f, x), u), ev: Is(w, x, v)) -> Is(w, x, of3(f, t, u, v)):
  +a = ons(Law.as(w), x, t)
  +b = ons(Law.as(w), up3(f, x), u)
  +c = ons(Law.as(w), x, v)
  -t1 = of3(f, a, b, c)
  %Equal.sym(Bk.Term, ons(Law.as(w), x, of3(f, t, u, v)), t1, ons3(Law.as(w), x, f, t, u, v)) : {_ == ons(Law.bs(w), x, of3(f, t, u, v)) : Bk.Term}
  %Equal.sym(Bk.Term, ons(Law.bs(w), x, of3(f, t, u, v)), of3(f, ons(Law.bs(w), x, t), ons(Law.bs(w), up3(f, x), u), ons(Law.bs(w), x, v)), ons3(Law.bs(w), x, f, t, u, v)) : {t1 == _ : Bk.Term}
  %et : {t1 == of3(f, _, ons(Law.bs(w), up3(f, x), u), ons(Law.bs(w), x, v)) : Bk.Term}
  %eu : {t1 == of3(f, a, _, ons(Law.bs(w), x, v)) : Bk.Term}
  %ev : {t1 == of3(f, a, b, _) : Bk.Term}
  {==}

# a law that holds of the leaves holds of each term
def same(~lw: G -> Law, ~leaf: @+g: G -> @+x: Nat -> @+l: Leaf -> @h: Of(lw(g), x, Leaf.tm(l)) -> Is(lw(g), x, Leaf.tm(l)), t: Bk.Term, +z: G, +d: Nat, +h: Of(lw(z), d, t)) -> Is(lw(z), d, t):
  match t:
    case Bk.Term.Var{+i}:
      leaf(z, d, Leaf.var{i}, h)
    case Bk.Term.Ref{+k}:
      leaf(z, d, Leaf.ref{k}, h)
    case Bk.Term.Ann{+x, +T}:
      is2(lw(z), d, F2.ann{}, x, T, same(~lw, ~leaf, x, z, d, oks2.a(Law.cs(lw(z)), d, F2.ann{}, x, T, h)), same(~lw, ~leaf, T, z, d, oks2.b(Law.cs(lw(z)), d, F2.ann{}, x, T, h)))
    case Bk.Term.Let{+q, +v, +f}:
      is2(lw(z), d, F2.let{q}, v, f, same(~lw, ~leaf, v, z, d, oks2.a(Law.cs(lw(z)), d, F2.let{q}, v, f, h)), same(~lw, ~leaf, f, z, 1n+d, oks2.b(Law.cs(lw(z)), d, F2.let{q}, v, f, h)))
    case Bk.Term.Typ{+x}:
      is1(lw(z), d, F1.typ{}, x, same(~lw, ~leaf, x, z, d, oks1(Law.cs(lw(z)), d, F1.typ{}, x, h)))
    case Bk.Term.Min{+a, +b}:
      is2(lw(z), d, F2.min{}, a, b, same(~lw, ~leaf, a, z, d, oks2.a(Law.cs(lw(z)), d, F2.min{}, a, b, h)), same(~lw, ~leaf, b, z, d, oks2.b(Law.cs(lw(z)), d, F2.min{}, a, b, h)))
    case Bk.Term.All{+q, +A, +B}:
      is2(lw(z), d, F2.all{q}, A, B, same(~lw, ~leaf, A, z, d, oks2.a(Law.cs(lw(z)), d, F2.all{q}, A, B, h)), same(~lw, ~leaf, B, z, 1n+d, oks2.b(Law.cs(lw(z)), d, F2.all{q}, A, B, h)))
    case Bk.Term.Lam{+q, +f}:
      is1(lw(z), d, F1.lam{q}, f, same(~lw, ~leaf, f, z, 1n+d, oks1(Law.cs(lw(z)), d, F1.lam{q}, f, h)))
    case Bk.Term.App{+q, +f, +x}:
      is2(lw(z), d, F2.app{q}, f, x, same(~lw, ~leaf, f, z, d, oks2.a(Law.cs(lw(z)), d, F2.app{q}, f, x, h)), same(~lw, ~leaf, x, z, d, oks2.b(Law.cs(lw(z)), d, F2.app{q}, f, x, h)))
    case Bk.Term.Sig{+q, +A, +B}:
      is2(lw(z), d, F2.sig{q}, A, B, same(~lw, ~leaf, A, z, d, oks2.a(Law.cs(lw(z)), d, F2.sig{q}, A, B, h)), same(~lw, ~leaf, B, z, 1n+d, oks2.b(Law.cs(lw(z)), d, F2.sig{q}, A, B, h)))
    case Bk.Term.Tup{+q, +a, +b}:
      is2(lw(z), d, F2.tup{q}, a, b, same(~lw, ~leaf, a, z, d, oks2.a(Law.cs(lw(z)), d, F2.tup{q}, a, b, h)), same(~lw, ~leaf, b, z, d, oks2.b(Law.cs(lw(z)), d, F2.tup{q}, a, b, h)))
    case Bk.Term.Prj{+x}:
      is1(lw(z), d, F1.prj{}, x, same(~lw, ~leaf, x, z, d, oks1(Law.cs(lw(z)), d, F1.prj{}, x, h)))
    case Bk.Term.Enu{+ks}:
      is0(lw(z), d, F0.enu{ks})
    case Bk.Term.Lab{+k}:
      is0(lw(z), d, F0.lab{k})
    case Bk.Term.Mat{+k, +g, +w}:
      is2(lw(z), d, F2.mat{k}, g, w, same(~lw, ~leaf, g, z, d, oks2.a(Law.cs(lw(z)), d, F2.mat{k}, g, w, h)), same(~lw, ~leaf, w, z, d, oks2.b(Law.cs(lw(z)), d, F2.mat{k}, g, w, h)))
    case Bk.Term.Efq{}:
      is0(lw(z), d, F0.efq{})
    case Bk.Term.Eql{+a, +b, +T}:
      -t2 = oks(Law.cs(lw(z)), d, T)
      -t1 = Bool.and(oks(Law.cs(lw(z)), d, b), t2)
      is3(lw(z), d, F3.eql{}, a, b, T, same(~lw, ~leaf, a, z, d, K.and.l(oks(Law.cs(lw(z)), d, a), t1, oks3(Law.cs(lw(z)), d, F3.eql{}, a, b, T, h))), same(~lw, ~leaf, b, z, d, K.and.l(oks(Law.cs(lw(z)), d, b), t2, K.and.r(oks(Law.cs(lw(z)), d, a), t1, oks3(Law.cs(lw(z)), d, F3.eql{}, a, b, T, h)))), same(~lw, ~leaf, T, z, d, K.and.r(oks(Law.cs(lw(z)), d, b), t2, K.and.r(oks(Law.cs(lw(z)), d, a), t1, oks3(Law.cs(lw(z)), d, F3.eql{}, a, b, T, h)))))
    case Bk.Term.Rfl{}:
      is0(lw(z), d, F0.rfl{})
    case Bk.Term.Rwt{+y, +P, +f}:
      -t4 = oks(Law.cs(lw(z)), d, f)
      -t3 = Bool.and(oks(Law.cs(lw(z)), 2n+d, P), t4)
      is3(lw(z), d, F3.rwt{}, y, P, f, same(~lw, ~leaf, y, z, d, K.and.l(oks(Law.cs(lw(z)), d, y), t3, oks3(Law.cs(lw(z)), d, F3.rwt{}, y, P, f, h))), same(~lw, ~leaf, P, z, 2n+d, K.and.l(oks(Law.cs(lw(z)), 2n+d, P), t4, K.and.r(oks(Law.cs(lw(z)), d, y), t3, oks3(Law.cs(lw(z)), d, F3.rwt{}, y, P, f, h)))), same(~lw, ~leaf, f, z, d, K.and.r(oks(Law.cs(lw(z)), 2n+d, P), t4, K.and.r(oks(Law.cs(lw(z)), d, y), t3, oks3(Law.cs(lw(z)), d, F3.rwt{}, y, P, f, h)))))

# a term that needs d indexes at most is closed under d binders, and has not the index d
def loose_closed.law(g: G) -> Imp:
  match g:
    case G{_, _, _, _, _, _, _}:
      Imp{Nil{}, Con{Cond.loose{Nil{}}, Nil{}}, Cond.closed{Nil{}}}

def loose_closed.leaf(+g: G, +d: Nat, +l: Leaf, +h: Given(loose_closed.law(g), d, Leaf.tm(l))) -> Has(loose_closed.law(g), d, Leaf.tm(l)):
  match g l:
    case G{_, _, _, _, _, _, _} Leaf.var{+i}:
      K.le.lt(i, d, K.and.l(Nat.is_le(1n+i, d), True{}, h))
    case G{_, _, _, _, _, _, _} Leaf.ref{_}:
      {==}

def loose_closed(+t: Bk.Term, +d: Nat, +h: K.Yes(Mg.is_le.of2(t, d))) -> K.Yes(Th.Term.is_closed(t, d)):
  hold(~G, ~loose_closed.law, ~loose_closed.leaf, t, G0(), d, K.and.i(Mg.is_le.of2(t, d), True{}, h, {==}))

def lacks_high.law(g: G) -> Imp:
  match g:
    case G{_, _, _, _, _, _, _}:
      Imp{Nil{}, Con{Cond.loose{Nil{}}, Nil{}}, Cond.lacks{Nil{}}}

def lacks_high.leaf(+g: G, +d: Nat, +l: Leaf, +h: Given(lacks_high.law(g), d, Leaf.tm(l))) -> Has(lacks_high.law(g), d, Leaf.tm(l)):
  match g l:
    case G{_, _, _, _, _, _, _} Leaf.var{+i}:
      %Equal.sym(Bool, Nat.is_eq(i, d), False{}, K.lt.ne(i, d, K.le.lt(i, d, K.and.l(Nat.is_le(1n+i, d), True{}, h)))) : K.Yes(Bool.not(_))
      {==}
    case G{_, _, _, _, _, _, _} Leaf.ref{_}:
      {==}

def lacks_high(+t: Bk.Term, +d: Nat, +h: K.Yes(Mg.is_le.of2(t, d))) -> K.Yes(Mg.Term.lacks(t, d)):
  hold(~G, ~lacks_high.law, ~lacks_high.leaf, t, G0(), d, K.and.i(Mg.is_le.of2(t, d), True{}, h, {==}))
