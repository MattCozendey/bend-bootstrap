# collector: the young cells and the others
# =========================================
#
# The list of the old space has the young cells first, then a mark, then the others
# (gc_spec.bend). Here it comes apart, for a collection that moves the young ones only. A
# mark can also be taken out, and a new one can be put on top.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_ops.bend as O
import ./gc_sim.bend as Sm
import ./gc_marks.bend as Mk

# The parts
# ---------

def Young(ps: List<&2, Sp.Spot>) -> List<&2, Sp.Spot>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Sp.Spot{_, 0n}, _}:
      Nil{}
    case Con{Sp.Spot{a, 1n+n}, rest}:
      Con{Sp.Spot{a, 1n+n}, Young(rest)}

# the mark and what comes after it
def Under(ps: List<&2, Sp.Spot>) -> List<&2, Sp.Spot>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Sp.Spot{a, 0n}, rest}:
      Con{Sp.Spot{a, 0n}, rest}
    case Con{Sp.Spot{_, 1n+_}, rest}:
      Under(rest)

# such a part: its cells lie between lo and b, where its mark is; or it is empty, and b is lo
def Shut(ps: List<&2, Sp.Spot>, +lo: Nat, +b: Nat) -> Data:
  match ps:
    case Nil{}:
      {b == lo : Nat}
    case Con{Sp.Spot{+c, 0n}, rest}:
      Sp.And({b == c : Nat}, Sp.Spots.fit(rest, lo, c))
    case Con{Sp.Spot{_, 1n+_}, _}:
      Empty

def parts.app(ps: List<&2, Sp.Spot>) -> {Kp.app(Young(ps), Under(ps)) == ps : List<&2, Sp.Spot>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Sp.Spot{_, 0n}, _}:
      {==}
    case Con{Sp.Spot{+a, 1n+(+n)}, +rest}:
      Equal.cong(List<&2, Sp.Spot>, List<&2, Sp.Spot>, qs => Con{Sp.Spot{a, 1n+n}, qs}, Kp.app(Young(rest), Under(rest)), rest, parts.app(rest))

def parts.young(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +b: Nat, h: Sp.Spots.aged(ps, lo, hi, b)) -> Sp.Spots.fit(Young(ps), b, hi):
  match ps h:
    case Nil{} Tuple{e, le}:
      %Equal.sym(Nat, b, lo, e) : Sp.Le(_, hi)
      le
    case Con{Sp.Spot{+a, 0n}, _} Tuple{e, Tuple{le, _}}:
      %Equal.sym(Nat, b, a, e) : Sp.Le(_, hi)
      le
    case Con{Sp.Spot{+a, 1n+(+n)}, +rest} Tuple{le, f}:
      (K.le.of_zero(n), (le, parts.young(rest, lo, a, b, f)))

def parts.under(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +b: Nat, h: Sp.Spots.aged(ps, lo, hi, b)) -> Shut(Under(ps), lo, b):
  match ps h:
    case Nil{} Tuple{e, _}:
      e
    case Con{Sp.Spot{_, 0n}, _} Tuple{e, Tuple{_, f}}:
      (e, f)
    case Con{Sp.Spot{+a, 1n+_}, +rest} Tuple{_, f}:
      parts.under(rest, lo, a, b, f)

def shut.aged(ps: List<&2, Sp.Spot>, +lo: Nat, +b: Nat, h: Shut(ps, lo, b)) -> Sp.Spots.aged(ps, lo, b, b):
  match ps h:
    case Nil{} +e:
      (e, L.eq.le(lo, b, Equal.sym(Nat, b, lo, e)))
    case Con{Sp.Spot{+c, 0n}, _} Tuple{+e, f}:
      (e, (L.eq.le(c, b, Equal.sym(Nat, b, c, e)), f))
    case Con{Sp.Spot{_, 1n+_}, _} g:
      match g:

# the parts together
def join(+ns: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +lo: Nat, +b: Nat, +base: Nat, +hi: Nat, fit: Sp.Spots.fit(ns, base, hi), shut: Shut(ps, lo, b), le: Sp.Le(b, base)) -> Sp.Spots.aged(Kp.app(ns, ps), lo, hi, b):
  Wr.aged.app(ns, ps, lo, b, base, hi, b, fit, shut.aged(ps, lo, b, shut), le)

# the cells ps end below lo
def fit.out(ps: List<&2, Sp.Spot>, +lo0: Nat, +mid: Nat, +lo: Nat, +hi: Nat, +at: Nat, h: Sp.Spots.fit(ps, lo0, mid), +a: Sp.Le(mid, lo), +b: Sp.Le(mid, at)) -> Sm.Spots.out(ps, lo, hi, at):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+c, +k}, +rest} Tuple{_, Tuple{+e, f}}:
      +cm = K.le.trans(c, Nat.add(k, c), mid, L.le.up(k, c), e)
      (Inl{K.le.trans(Nat.add(k, c), mid, lo, e, a)}, (K.le.trans(Nat.add(k, c), mid, at, e, b), fit.out(rest, lo0, c, lo, hi, at, f, K.le.trans(c, mid, lo, cm, a), K.le.trans(c, mid, at, cm, b))))

def shut.out(ps: List<&2, Sp.Spot>, +lo0: Nat, +b: Nat, +lo: Nat, +hi: Nat, +at: Nat, h: Shut(ps, lo0, b), +lb: Sp.Le(b, lo), +ab: Sp.Le(b, at)) -> Sm.Spots.out(ps, lo, hi, at):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+c, 0n}, +rest} Tuple{+e, f}:
      +cl = {(%e : Sp.Le(_, lo); lb) : Sp.Le(c, lo)}
      +ca = {(%e : Sp.Le(_, at); ab) : Sp.Le(c, at)}
      (Inl{cl}, (ca, fit.out(rest, lo0, c, lo, hi, at, f, cl, ca)))
    case Con{Sp.Spot{_, 1n+_}, _} g:
      match g:

# What the cells of a part may point to
# -------------------------------------

def shut.below(ps: List<&2, Sp.Spot>, +lo: Nat, +b: Nat, +a: Nat, +k: Nat, +some: Sp.Le(1n, k), h: Shut(ps, lo, b), g: Sp.Spots.has(ps, a, k)) -> {Sp.Spots.below(ps, a) == True{} : Bool}:
  match ps h g:
    case Nil{} _ g0:
      match g0:
    case Con{Sp.Spot{+c, 0n}, _} _ Inl{Tuple{_, e}}:
      K.ff({Nat.is_lt(a, c) == True{} : Bool}, (%Equal.sym(Nat, 0n, k, e) : Sp.Le(1n, _); some : Sp.Le(1n, 0n)))
    case Con{Sp.Spot{+c, 0n}, +rest} Tuple{_, f} Inr{t}:
      K.le.lt(a, c, Wr.has.below(rest, lo, c, a, k, f, t))
    case Con{Sp.Spot{_, 1n+_}, _} e _:
      match e:

def past.app(ks: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, h: Sp.Spots.fit(ks, lo, hi)) -> {Sp.Spots.past(Kp.app(ks, ps)) == Sp.Spots.past(ps) : List<&2, Sp.Spot>}:
  match ks h:
    case Nil{} _:
      {==}
    case Con{Sp.Spot{+c, 0n}, +rest} Tuple{some, _}:
      K.ff({Sp.Spots.past(Kp.app(Con{Sp.Spot{c, 0n}, rest}, ps)) == Sp.Spots.past(ps) : List<&2, Sp.Spot>}, some)
    case Con{Sp.Spot{+c, 1n+_}, +rest} Tuple{_, Tuple{_, f}}:
      past.app(rest, ps, lo, c, f)

# a cell below the mark
def gen.under(+ns: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +a: Nat, +fit: Sp.Spots.fit(ns, lo, hi), +e: {Sp.Spots.below(ps, a) == True{} : Bool}) -> {Sp.Spots.gen(Kp.app(ns, ps), a) == Sp.Spots.gen(ps, a) : List<&2, Sp.Spot>}:
  %Equal.sym(Bool, Sp.Spots.below(Kp.app(ns, ps), a), True{}, Equal.trans(Bool, Sp.Spots.below(Kp.app(ns, ps), a), Sp.Spots.below(ps, a), True{}, Wr.below.app(ns, ps, lo, hi, a, fit), e)) :
    {Bool.pick(List<&2, Sp.Spot>, _, Sp.Spots.past(Kp.app(ns, ps)), Kp.app(ns, ps)) == Sp.Spots.gen(ps, a) : List<&2, Sp.Spot>}
  %Equal.sym(Bool, Sp.Spots.below(ps, a), True{}, e) : {Sp.Spots.past(Kp.app(ns, ps)) == Bool.pick(List<&2, Sp.Spot>, _, Sp.Spots.past(ps), ps) : List<&2, Sp.Spot>}
  past.app(ns, ps, lo, hi, fit)

# a cell from the mark on
def gen.over(+ns: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +lo0: Nat, +b: Nat, +lo: Nat, +hi: Nat, +a: Nat, +fit: Sp.Spots.fit(ns, lo, hi), +shut: Shut(ps, lo0, b), +le: Sp.Le(b, a)) -> {Sp.Spots.gen(Kp.app(ns, ps), a) == Kp.app(ns, ps) : List<&2, Sp.Spot>}:
  Wr.gen.all(Kp.app(ns, ps), a, Equal.trans(Bool, Sp.Spots.below(Kp.app(ns, ps), a), Sp.Spots.below(ps, a), False{}, Wr.below.app(ns, ps, lo, hi, a, fit), Wr.aged.young(ps, lo0, b, b, shut.aged(ps, lo0, b, shut), a, le)))

# Where a cell is
# ---------------

def either.up(-ks: List<&2, Sp.Spot>, -ps: List<&2, Sp.Spot>, -a: Nat, -k: Nat, -p: Data, h: Sp.Alt(Sp.Spots.has(ks, a, k), Sp.Spots.has(ps, a, k))) -> Sp.Alt(Sp.Alt(p, Sp.Spots.has(ks, a, k)), Sp.Spots.has(ps, a, k)):
  match h:
    case Inl{e}:
      Inl{Inr{e}}
    case Inr{e}:
      Inr{e}

def has.either(ks: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +a: Nat, +k: Nat, h: Sp.Spots.has(Kp.app(ks, ps), a, k)) -> Sp.Alt(Sp.Spots.has(ks, a, k), Sp.Spots.has(ps, a, k)):
  match ks h:
    case Nil{} g:
      Inr{g}
    case Con{Sp.Spot{_, _}, _} Inl{e}:
      Inl{Inl{e}}
    case Con{Sp.Spot{+b, +j}, +rest} Inr{g}:
      either.up(rest, ps, a, k, Sp.And({b == a : Nat}, {j == k : Nat}), has.either(rest, ps, a, k, g))

# The young ones as the cells that move
# -------------------------------------

def Turns(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>) -> Type:
  @+a: Nat -> Sp.Holds.list(xs, m, Nil{}, Kp.app(ns, ps), a) -> Sp.Holds.list(xs, m, ns, ps, a)

def turn.where(+xs: Sp.Tree, +t: Nt.Cell, +m: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +lo: Nat, +b: Nat, +hi: Nat, +fit: Sp.Spots.fit(ns, b, hi), +shut: Shut(ps, lo, b), +a: Nat, +some: Sp.Le(1n, Sp.Tree.count(xs)),
  has: Sp.Alt(Sp.Spots.has(ns, a, Sp.Tree.count(xs)), Sp.Spots.has(ps, a, Sp.Tree.count(xs))), kids: Sp.Holds.list(xs, m, Nil{}, Sp.Spots.gen(Kp.app(ns, ps), a), a), ih: Turns(xs, m, ns, ps)) -> Kp.Where(t, xs, m, ns, ps, a):
  match has:
    case Inl{+g}:
      Inl{(g, ih(a, (%gen.over(ns, ps, lo, b, b, hi, a, fit, shut, Wr.has.start(ns, b, hi, a, Sp.Tree.count(xs), fit, g)) : Sp.Holds.list(xs, m, Nil{}, _, a); kids)))}
    case Inr{+g}:
      Inr{Inl{(g, (%gen.under(ns, ps, b, hi, a, fit, shut.below(ps, lo, b, a, Sp.Tree.count(xs), some, shut, g)) : Sp.Holds.list(xs, m, Nil{}, _, a); kids))}}

def turn.cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +lo: Nat, +b: Nat, +hi: Nat, +fit: Sp.Spots.fit(ns, b, hi), +shut: Shut(ps, lo, b), +w: Nt.Wd,
  c: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, xs, m, Nil{}, Kp.app(ns, ps), a)))), ih: Turns(xs, m, ns, ps)) -> Sp.Holds(Sp.Tree.cell{t, d, xs}, m, ns, ps, w):
  (+a, (+o, (e, (size, (+some, wh))))) = c
  match wh:
    case Inl{(f, _)}:
      match f:
    case Inr{Inl{(has, kids)}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, ns, ps, _)
      Kp.cell.out(t, d, xs, m, ns, ps, a, o, (size, (some, turn.where(xs, t, m, ns, ps, lo, b, hi, fit, shut, a, some, has.either(ns, ps, a, Sp.Tree.count(xs), has), kids, ih))))
    case Inr{Inr{f}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, ns, ps, _)
      Kp.cell.out(t, d, xs, m, ns, ps, a, o, (size, (some, Inr{Inr{f}})))

# LAW: ns are the cells that move, and ps the others. None of these points to one of ns
def turn(x: Sp.Tree, +m: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +lo: Nat, +b: Nat, +hi: Nat, +fit: Sp.Spots.fit(ns, b, hi), +shut: Shut(ps, lo, b), p: Sp.At, h: Sp.Holds.at(x, m, Nil{}, Kp.app(ns, ps), p)) -> Sp.Holds.at(x, m, ns, ps, p):
  match x p h:
    case Sp.Tree.leaf{_} Sp.At.word{_} g:
      g
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w} g:
      turn.cell(t, d, xs, m, ns, ps, lo, b, hi, fit, shut, w, Kp.cell.inv(t, d, xs, m, Nil{}, Kp.app(ns, ps), w, g), +a => h0 => turn(xs, m, ns, ps, lo, b, hi, fit, shut, Sp.At.list{a}, h0))
    case Sp.Tree.nil{} Sp.At.list{_} _:
      Unit{}
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} Tuple{g, gs}:
      (turn(z, m, ns, ps, lo, b, hi, fit, shut, Sp.At.word{Nt.Mem.get(m, a)}, g), turn(xs, m, ns, ps, lo, b, hi, fit, shut, Sp.At.list{1n+a}, gs))
    case Sp.Tree.leaf{_} Sp.At.list{_} g:
      match g:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} g:
      match g:
    case Sp.Tree.nil{} Sp.At.word{_} g:
      match g:
    case Sp.Tree.con{_, _} Sp.At.word{_} g:
      match g:

# No mark
# -------

# the cells ps without their mark
def Plain(+ps: List<&2, Sp.Spot>) -> List<&2, Sp.Spot>:
  Kp.app(Young(ps), Sp.Spots.past(ps))

def plain.fit(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +b: Nat, h: Sp.Spots.aged(ps, lo, hi, b)) -> Sp.Spots.fit(Plain(ps), lo, hi):
  match ps h:
    case Nil{} Tuple{_, e}:
      e
    case Con{Sp.Spot{+a, 0n}, +rest} Tuple{_, Tuple{e, f}}:
      Wr.fit.up(rest, lo, a, hi, f, e)
    case Con{Sp.Spot{+a, 1n+(+n)}, +rest} Tuple{e, f}:
      (K.le.of_zero(n), (e, plain.fit(rest, lo, a, b, f)))

def plain.has(ps: List<&2, Sp.Spot>, +a: Nat, +k: Nat, some: Sp.Le(1n, k), h: Sp.Spots.has(ps, a, k)) -> Sp.Spots.has(Plain(ps), a, k):
  match ps h:
    case Nil{} g:
      match g:
    case Con{Sp.Spot{_, 0n}, +rest} Inl{Tuple{_, e}}:
      K.ff(Sp.Spots.has(rest, a, k), (%Equal.sym(Nat, 0n, k, e) : Sp.Le(1n, _); some : Sp.Le(1n, 0n)))
    case Con{Sp.Spot{_, 0n}, _} Inr{t}:
      t
    case Con{Sp.Spot{_, 1n+_}, _} Inl{e}:
      Inl{e}
    case Con{Sp.Spot{_, 1n+_}, +rest} Inr{t}:
      Inr{plain.has(rest, a, k, some, t)}

def fit.below(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +a: Nat, h: Sp.Spots.fit(ps, lo, hi)) -> {Sp.Spots.below(ps, a) == False{} : Bool}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Sp.Spot{+c, 0n}, _} Tuple{some, _}:
      K.ff({Nat.is_lt(a, c) == False{} : Bool}, some)
    case Con{Sp.Spot{+c, 1n+_}, +rest} Tuple{_, Tuple{_, f}}:
      fit.below(rest, lo, c, a, f)

# without a mark all cells are young
def fit.aged(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, h: Sp.Spots.fit(ps, lo, hi)) -> Sp.Spots.aged(ps, lo, hi, lo):
  match ps h:
    case Nil{} e:
      ({==}, e)
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{some, Tuple{e, f}}:
      Wr.aged.con(rest, lo, hi, lo, a, k, some, fit.aged(rest, lo, a, f), e)

def Plains(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +ps: List<&2, Sp.Spot>) -> Type:
  @+new: List<&2, Sp.Spot> -> @+a: Nat -> Sp.Holds.list(xs, m, new, ps, a) -> Sp.Holds.list(xs, m, new, Plain(ps), a)

def plain.pick(b: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +ps: List<&2, Sp.Spot>, +a: Nat, kids: Sp.Holds.list(xs, m, Nil{}, Bool.pick(List<&2, Sp.Spot>, b, Sp.Spots.past(ps), ps), a), ih: Plains(xs, m, ps)) -> Sp.Holds.list(xs, m, Nil{}, Plain(ps), a):
  match b:
    case True{}:
      +qs = Sp.Spots.past(ps)
      Hp.keep.list(xs, m, Nil{}, qs, m, Nil{}, Plain(ps), (Unit{}, (Kp.same.refl(qs, m), (Kp.more.refl(Nil{}), ((Young(ps), {==}), {==})))), a, {==}, kids)
    case False{}:
      ih(Nil{}, a, kids)

def plain.cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +fit: Sp.Spots.fit(Plain(ps), lo, hi), +w: Nt.Wd, c: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, xs, m, new, ps, a)))), ih: Plains(xs, m, ps)) ->
  Sp.Holds(Sp.Tree.cell{t, d, xs}, m, new, Plain(ps), w):
  (+a, (+o, (e, (size, (+some, wh))))) = c
  match wh:
    case Inl{(has, kids)}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, new, Plain(ps), _)
      Kp.cell.out(t, d, xs, m, new, Plain(ps), a, o, (size, (some, Inl{(has, ih(new, a, kids))})))
    case Inr{Inl{(has, kids)}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, new, Plain(ps), _)
      Kp.cell.out(t, d, xs, m, new, Plain(ps), a, o, (size, (some, Inr{Inl{(plain.has(ps, a, Sp.Tree.count(xs), some, has),
        (%Equal.sym(List<&2, Sp.Spot>, Sp.Spots.gen(Plain(ps), a), Plain(ps), Wr.gen.all(Plain(ps), a, fit.below(Plain(ps), lo, hi, a, fit))) : Sp.Holds.list(xs, m, Nil{}, _, a);
          plain.pick(Sp.Spots.below(ps, a), xs, m, ps, a, kids, ih) : Sp.Holds.list(xs, m, Nil{}, Sp.Spots.gen(Plain(ps), a), a)))}})))
    case Inr{Inr{f}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, new, Plain(ps), _)
      Kp.cell.out(t, d, xs, m, new, Plain(ps), a, o, (size, (some, Inr{Inr{f}})))

# LAW: what holds with a mark holds without it
def plain(x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +fit: Sp.Spots.fit(Plain(ps), lo, hi), p: Sp.At, h: Sp.Holds.at(x, m, new, ps, p)) -> Sp.Holds.at(x, m, new, Plain(ps), p):
  match x p h:
    case Sp.Tree.leaf{_} Sp.At.word{_} g:
      g
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w} g:
      plain.cell(t, d, xs, m, new, ps, lo, hi, fit, w, Kp.cell.inv(t, d, xs, m, new, ps, w, g), +new0 => +a => h0 => plain(xs, m, new0, ps, lo, hi, fit, Sp.At.list{a}, h0))
    case Sp.Tree.nil{} Sp.At.list{_} _:
      Unit{}
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} Tuple{g, gs}:
      (plain(z, m, new, ps, lo, hi, fit, Sp.At.word{Nt.Mem.get(m, a)}, g), plain(xs, m, new, ps, lo, hi, fit, Sp.At.list{1n+a}, gs))
    case Sp.Tree.leaf{_} Sp.At.list{_} g:
      match g:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} g:
      match g:
    case Sp.Tree.nil{} Sp.At.word{_} g:
      match g:
    case Sp.Tree.con{_, _} Sp.At.word{_} g:
      match g:

# A new mark
# ----------

def mark.cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +fit: Sp.Spots.fit(ps, lo, hi), +w: Nt.Wd, c: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, xs, m, Nil{}, ps, a))))) ->
  Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, Con{Sp.Spot{hi, 0n}, ps}, w):
  (+a, (+o, (e, (size, (+some, wh))))) = c
  match wh:
    case Inl{(f, _)}:
      match f:
    case Inr{Inl{(+has, kids)}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, Con{Sp.Spot{hi, 0n}, ps}, _)
      Kp.cell.out(t, d, xs, m, Nil{}, Con{Sp.Spot{hi, 0n}, ps}, a, o, (size, (some, Inr{Inl{(Inr{has},
        (%Equal.sym(Bool, Nat.is_lt(a, hi), True{}, K.le.lt(a, hi, Wr.has.below(ps, lo, hi, a, Sp.Tree.count(xs), fit, has))) : Sp.Holds.list(xs, m, Nil{}, Bool.pick(List<&2, Sp.Spot>, _, ps, Con{Sp.Spot{hi, 0n}, ps}), a);
          %Wr.gen.all(ps, a, fit.below(ps, lo, hi, a, fit)) : Sp.Holds.list(xs, m, Nil{}, _, a); kids))}})))
    case Inr{Inr{f}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, Con{Sp.Spot{hi, 0n}, ps}, _)
      Kp.cell.out(t, d, xs, m, Nil{}, Con{Sp.Spot{hi, 0n}, ps}, a, o, (size, (some, Inr{Inr{f}})))

# LAW: with a mark past all cells, none of them is young any more
def mark(x: Sp.Tree, +m: List<&2, Nt.Wd>, +ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +fit: Sp.Spots.fit(ps, lo, hi), +w: Nt.Wd, +h: Sp.Holds(x, m, Nil{}, ps, w)) -> Sp.Holds(x, m, Nil{}, Con{Sp.Spot{hi, 0n}, ps}, w):
  match x:
    case Sp.Tree.leaf{_}:
      h
    case Sp.Tree.cell{+t, +d, +xs}:
      mark.cell(t, d, xs, m, ps, lo, hi, fit, w, Kp.cell.inv(t, d, xs, m, Nil{}, ps, w, h))
    case Sp.Tree.nil{}:
      match h:
    case Sp.Tree.con{_, _}:
      match h:

# Sizes
# -----

def size.app(ks: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>) -> {Mk.Size(Kp.app(ks, ps)) == Nat.add(Mk.Size(ks), Mk.Size(ps)) : Nat}:
  match ks:
    case Nil{}:
      {==}
    case Con{Sp.Spot{_, +k}, +rest}:
      Equal.trans(Nat, Nat.add(k, Mk.Size(Kp.app(rest, ps))), Nat.add(k, Nat.add(Mk.Size(rest), Mk.Size(ps))), Nat.add(Nat.add(k, Mk.Size(rest)), Mk.Size(ps)),
        Equal.cong(Nat, Nat, n => Nat.add(k, n), Mk.Size(Kp.app(rest, ps)), Nat.add(Mk.Size(rest), Mk.Size(ps)), size.app(rest, ps)), Equal.sym(Nat, Nat.add(Nat.add(k, Mk.Size(rest)), Mk.Size(ps)), Nat.add(k, Nat.add(Mk.Size(rest), Mk.Size(ps))), K.add.assoc(k, Mk.Size(rest), Mk.Size(ps))))

def young.app(ks: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, h: Sp.Spots.fit(ks, lo, hi)) -> {Young(Kp.app(ks, ps)) == Kp.app(ks, Young(ps)) : List<&2, Sp.Spot>}:
  match ks h:
    case Nil{} _:
      {==}
    case Con{Sp.Spot{+c, 0n}, +rest} Tuple{some, _}:
      K.ff({Young(Kp.app(Con{Sp.Spot{c, 0n}, rest}, ps)) == Kp.app(Con{Sp.Spot{c, 0n}, rest}, Young(ps)) : List<&2, Sp.Spot>}, some)
    case Con{Sp.Spot{+c, 1n+(+n)}, +rest} Tuple{_, Tuple{_, f}}:
      Equal.cong(List<&2, Sp.Spot>, List<&2, Sp.Spot>, qs => Con{Sp.Spot{c, 1n+n}, qs}, Young(Kp.app(rest, ps)), Kp.app(rest, Young(ps)), young.app(rest, ps, lo, c, f))

# without a mark all cells are young
def young.all(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, h: Sp.Spots.fit(ps, lo, hi)) -> {Young(ps) == ps : List<&2, Sp.Spot>}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Sp.Spot{+c, 0n}, +rest} Tuple{some, _}:
      K.ff({Young(Con{Sp.Spot{c, 0n}, rest}) == Con{Sp.Spot{c, 0n}, rest} : List<&2, Sp.Spot>}, some)
    case Con{Sp.Spot{+c, 1n+(+n)}, +rest} Tuple{_, Tuple{_, f}}:
      Equal.cong(List<&2, Sp.Spot>, List<&2, Sp.Spot>, qs => Con{Sp.Spot{c, 1n+n}, qs}, Young(rest), rest, young.all(rest, lo, c, f))

# the cells that are not young lie between lo and b
def past.fit(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +b: Nat, h: Sp.Spots.aged(ps, lo, hi, b)) -> Sp.Spots.fit(Sp.Spots.past(ps), lo, b):
  match ps h:
    case Nil{} Tuple{+e, _}:
      L.eq.le(lo, b, Equal.sym(Nat, b, lo, e))
    case Con{Sp.Spot{+a, 0n}, +rest} Tuple{e, Tuple{_, f}}:
      Wr.fit.up(rest, lo, a, b, f, L.eq.le(a, b, Equal.sym(Nat, b, a, e)))
    case Con{Sp.Spot{+a, 1n+_}, +rest} Tuple{_, f}:
      past.fit(rest, lo, a, b, f)

# the n roots at r, and the cells ns that moved past them, have room in the old space up to top
def sum.new(+a: Nat, +c: Nat, +n: Nat, +r: Nat, +b: Nat, +top: Nat, +e: Sp.Le(Nat.add(a, Nat.add(n, r)), top), +g: Sp.Le(Nat.add(c, b), r)) -> Sp.Le(Nat.add(Nat.add(a, c), Nat.add(n, b)), top):
  L.le([a, c, n, r, b, top], [L.F{L.P{L.V{0n}, L.P{L.V{2n}, L.V{3n}}}, L.V{5n}}, L.F{L.P{L.V{1n}, L.V{4n}}, L.V{3n}}], L.P{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{4n}}}, L.V{5n}, (e, (g, {==})))

def size.new(+ns: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +lo: Nat, +n: Nat, +r: Nat, +b: Nat, +top: Nat, +fit: Sp.Spots.fit(ns, Nat.add(n, r), top), +ag: Sp.Spots.aged(ps, lo, r, b)) -> Sp.Le(Nat.add(Mk.Size(Young(Kp.app(ns, ps))), Nat.add(n, b)), top):
  %Equal.sym(List<&2, Sp.Spot>, Young(Kp.app(ns, ps)), Kp.app(ns, Young(ps)), young.app(ns, ps, Nat.add(n, r), top, fit)) : Sp.Le(Nat.add(Mk.Size(_), Nat.add(n, b)), top)
  %Equal.sym(Nat, Mk.Size(Kp.app(ns, Young(ps))), Nat.add(Mk.Size(ns), Mk.Size(Young(ps))), size.app(ns, Young(ps))) : Sp.Le(Nat.add(_, Nat.add(n, b)), top)
  sum.new(Mk.Size(ns), Mk.Size(Young(ps)), n, r, b, top, Mk.size.le(ns, Nat.add(n, r), top, fit), Mk.size.le(Young(ps), b, r, parts.young(ps, lo, r, b, ag)))

# the same when all cells are taken for young ones
def sum.all(+a: Nat, +c: Nat, +n: Nat, +lo: Nat, +b: Nat, +top: Nat, +e: Sp.Le(Nat.add(a, Nat.add(n, b)), top), +g: Sp.Le(Nat.add(c, lo), b)) -> Sp.Le(Nat.add(Nat.add(a, c), Nat.add(n, lo)), top):
  L.le([a, c, n, lo, b, top], [L.F{L.P{L.V{0n}, L.P{L.V{2n}, L.V{4n}}}, L.V{5n}}, L.F{L.P{L.V{1n}, L.V{3n}}, L.V{4n}}], L.P{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}}, L.V{5n}, (e, (g, {==})))

def size.all(+ps: List<&2, Sp.Spot>, +lo: Nat, +n: Nat, +b: Nat, +top: Nat, +ag: Sp.Spots.aged(ps, lo, top, b), +sz: Sp.Le(Nat.add(Mk.Size(Young(ps)), Nat.add(n, b)), top)) -> Sp.Le(Nat.add(Mk.Size(Young(Plain(ps))), Nat.add(n, lo)), top):
  %Equal.sym(List<&2, Sp.Spot>, Young(Plain(ps)), Plain(ps), young.all(Plain(ps), lo, top, plain.fit(ps, lo, top, b, ag))) : Sp.Le(Nat.add(Mk.Size(_), Nat.add(n, lo)), top)
  %Equal.sym(Nat, Mk.Size(Plain(ps)), Nat.add(Mk.Size(Young(ps)), Mk.Size(Sp.Spots.past(ps))), size.app(Young(ps), Sp.Spots.past(ps))) : Sp.Le(Nat.add(_, Nat.add(n, lo)), top)
  sum.all(Mk.Size(Young(ps)), Mk.Size(Sp.Spots.past(ps)), n, lo, b, top, sz, Mk.size.le(Sp.Spots.past(ps), lo, b, past.fit(ps, lo, top, b, ag)))

# Old cells past the nursery
# --------------------------

def over.con(+ps: List<&2, Sp.Spot>, +lo: Nat, +c: Nat, +f: Sp.Spots.fit(ps, lo, c), +l: Nat, +z: Nat, +at: Nat, +a: Sp.Le(z, lo), +k: Nat, +e: Sp.Le(Nat.add(k, c), at), ih: Sp.Spots.fit(ps, lo, c) -> Sp.Le(c, at) -> Sm.Spots.out(ps, l, z, at)) -> Sm.Spots.out(Con{Sp.Spot{c, k}, ps}, l, z, at):
  (Inr{K.le.trans(z, lo, c, a, Wr.fit.le(ps, lo, c, f))}, (e, ih(f, K.le.trans(c, Nat.add(k, c), at, L.le.up(k, c), e))))

def fit.over(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, h: Sp.Spots.fit(ps, lo, hi), +l: Nat, +z: Nat, +at: Nat, +a: Sp.Le(z, lo), +b: Sp.Le(hi, at)) -> Sm.Spots.out(ps, l, z, at):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+c, +k}, +rest} Tuple{_, Tuple{+e, f}}:
      over.con(rest, lo, c, f, l, z, at, a, k, K.le.trans(Nat.add(k, c), hi, at, e, b), g => i => fit.over(rest, lo, c, g, l, z, at, a, i))

def over.aged(+ps: List<&2, Sp.Spot>, +lo: Nat, +c: Nat, +b: Nat, +f: Sp.Spots.aged(ps, lo, c, b), +l: Nat, +z: Nat, +at: Nat, +a: Sp.Le(z, lo), +k: Nat, +e: Sp.Le(Nat.add(k, c), at), ih: Sp.Spots.aged(ps, lo, c, b) -> Sp.Le(c, at) -> Sm.Spots.out(ps, l, z, at)) -> Sm.Spots.out(Con{Sp.Spot{c, k}, ps}, l, z, at):
  (Inr{K.le.trans(z, lo, c, a, Wr.aged.le(ps, lo, c, b, f))}, (e, ih(f, K.le.trans(c, Nat.add(k, c), at, L.le.up(k, c), e))))

def aged.over(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +b: Nat, h: Sp.Spots.aged(ps, lo, hi, b), +l: Nat, +z: Nat, +at: Nat, +a: Sp.Le(z, lo), +t: Sp.Le(hi, at)) -> Sm.Spots.out(ps, l, z, at):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+c, 0n}, +rest} Tuple{_, Tuple{e, f}}:
      over.con(rest, lo, c, f, l, z, at, a, 0n, K.le.trans(c, hi, at, e, t), g => i => fit.over(rest, lo, c, g, l, z, at, a, i))
    case Con{Sp.Spot{+c, 1n+(+k)}, +rest} Tuple{e, f}:
      over.aged(rest, lo, c, b, f, l, z, at, a, 1n+k, K.le.trans(Nat.add(1n+k, c), hi, at, e, t), g => i => aged.over(rest, lo, c, b, g, l, z, at, a, i))
