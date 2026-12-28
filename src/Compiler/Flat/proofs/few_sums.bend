# flat: a term has enough nodes for its functions and its labels
# ==============================================================
#
# The data form of a term has a node for each unit of its Cap, two for each Lam and each
# Mat, and four for each name that its labels need.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Face/impl.bend as Fc
import ../../Select/impl.bend as Sl
import ../../Runtime/proofs/gc_lin.bend as L
import ./plain.bend as Pl
import ./few_names.bend as N
import ./few_emit.bend as E
import ./few_select.bend as S
import ./few_terms.bend as T

def Size(t: Bk.Term) -> Nat:
  Pg.Form.size.term(t)

def Double(+n: Nat) -> Nat:
  Nat.add(n, n)

def Four(+n: Nat) -> Nat:
  Nat.add(Nat.add(n, n), Nat.add(n, n))

def size.least(t: Bk.Term) -> {Nat.is_le(3n, Size(t)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

# Labels
# ------

# the names that the label k of a match needs, then r. The code of its fields may name True
# and False when k is WCon, and its test ALeaf and ANode when k is one of them, so not when it is
# empty
def Mat.names(k: N.Key(), r: N.Keys()) -> N.Keys():
  match k:
    case Nil{}:
      Con{Nil{}, r}
    case Con{b, rest}:
      Con{Con{b, rest}, Con{Nt.Name.bool(True{}), Con{Nt.Name.bool(False{}), Con{Sl.Name.leaf(), Con{Sl.Name.node(), r}}}}}

# those of the parts of t that run
def Term.names(t: Bk.Term, r: N.Keys()) -> N.Keys():
  match t:
    case Bk.Term.Ann{x, _}:
      Term.names(x, r)
    case Bk.Term.Let{_, v, f}:
      Term.names(v, Term.names(f, r))
    case Bk.Term.Min{a, b}:
      Term.names(a, Term.names(b, r))
    case Bk.Term.Lam{_, b}:
      Term.names(b, r)
    case Bk.Term.App{_, f, x}:
      Term.names(f, Term.names(x, r))
    case Bk.Term.Tup{_, a, b}:
      Term.names(a, Term.names(b, r))
    case Bk.Term.Prj{h}:
      Term.names(h, r)
    case Bk.Term.Mat{k, h, m}:
      Mat.names(k, Term.names(h, Term.names(m, r)))
    case Bk.Term.Lab{k}:
      Con{k, r}
    case Bk.Term.Rwt{e, _, f}:
      Term.names(e, Term.names(f, r))
    case _:
      r

def field.any(s: Nt.Special, +xs: N.Keys(), t: N.In(xs, Nt.Name.bool(True{})), f: N.In(xs, Nt.Name.bool(False{}))) -> E.Field.only(s, xs):
  match s:
    case Nt.Special.zero{}:
      Unit{}
    case Nt.Special.succ{}:
      Unit{}
    case Nt.Special.wnil{}:
      Unit{}
    case Nt.Special.wcon{}:
      Tuple{t, f}
    case Nt.Special.u32{}:
      Unit{}
    case Nt.Special.none{}:
      Unit{}

def seen.any(t: Sl.Tree, +xs: N.Keys(), l: N.In(xs, Sl.Name.leaf()), n: N.In(xs, Sl.Name.node())) -> S.Seen.only(t, xs):
  match t:
    case Sl.Tree.none{}:
      Unit{}
    case Sl.Tree.leaf{}:
      Tuple{l, n}
    case Sl.Tree.node{}:
      Tuple{l, n}

def mat.only(k: N.Key(), +r: N.Keys(), +xs: N.Keys(), h: N.Sub(Mat.names(k, r), xs)) -> K.P2(T.Label(k, xs), N.Sub(r, xs)):
  match k:
    case Nil{}:
      (a, b) = h
      ((a, (Unit{}, Unit{})), b)
    case Con{+b, +rest}:
      (a, h2) = h
      (t, h3) = h2
      (f, h4) = h3
      (l, h5) = h4
      (n, s) = h5
      ((a, (field.any(Nt.Special.of(Con{b, rest}), xs, t, f), seen.any(Sl.Tree.named(Con{b, rest}), xs, l, n))), s)

def pair(-A: Data, -B: Data, -S: Data, a: A, y: K.P2(B, S)) -> K.P2(K.P2(A, B), S):
  (b, s) = y
  ((a, b), s)

def then(-A: Data, -B: Data, -R: Data, -S: Data, x: K.P2(A, R), g: R -> K.P2(B, S)) -> K.P2(K.P2(A, B), S):
  (a, r) = x
  pair(A, B, S, a, g(r))

# FACT: a list with these names has the labels of t
def only(t: Bk.Term, +r: N.Keys(), +xs: N.Keys(), h: N.Sub(Term.names(t, r), xs)) -> K.P2(T.Term.only(t, xs), N.Sub(r, xs)):
  match t:
    case Bk.Term.Var{_}:
      (Unit{}, h)
    case Bk.Term.Ref{_}:
      (Unit{}, h)
    case Bk.Term.Efq{}:
      (Unit{}, h)
    case Bk.Term.Rfl{}:
      (Unit{}, h)
    case Bk.Term.Typ{_}:
      (Unit{}, h)
    case Bk.Term.All{_, _, _}:
      (Unit{}, h)
    case Bk.Term.Sig{_, _, _}:
      (Unit{}, h)
    case Bk.Term.Enu{_}:
      (Unit{}, h)
    case Bk.Term.Eql{_, _, _}:
      (Unit{}, h)
    case Bk.Term.Lab{_}:
      h
    case Bk.Term.Ann{+x, _}:
      only(x, r, xs, h)
    case Bk.Term.Lam{_, +x}:
      only(x, r, xs, h)
    case Bk.Term.Prj{+x}:
      only(x, r, xs, h)
    case Bk.Term.Let{_, +v, +f}:
      then(T.Term.only(v, xs), T.Term.only(f, xs), N.Sub(Term.names(f, r), xs), N.Sub(r, xs), only(v, Term.names(f, r), xs, h), s => only(f, r, xs, s))
    case Bk.Term.Min{+a, +b}:
      then(T.Term.only(a, xs), T.Term.only(b, xs), N.Sub(Term.names(b, r), xs), N.Sub(r, xs), only(a, Term.names(b, r), xs, h), s => only(b, r, xs, s))
    case Bk.Term.App{_, +f, +x}:
      then(T.Term.only(f, xs), T.Term.only(x, xs), N.Sub(Term.names(x, r), xs), N.Sub(r, xs), only(f, Term.names(x, r), xs, h), s => only(x, r, xs, s))
    case Bk.Term.Tup{_, +a, +b}:
      then(T.Term.only(a, xs), T.Term.only(b, xs), N.Sub(Term.names(b, r), xs), N.Sub(r, xs), only(a, Term.names(b, r), xs, h), s => only(b, r, xs, s))
    case Bk.Term.Rwt{+e, _, +f}:
      then(T.Term.only(e, xs), T.Term.only(f, xs), N.Sub(Term.names(f, r), xs), N.Sub(r, xs), only(e, Term.names(f, r), xs, h), s => only(f, r, xs, s))
    case Bk.Term.Mat{+k, +x, +y}:
      +r2 = Term.names(y, r)
      +r1 = Term.names(x, r2)
      then(T.Label(k, xs), K.P2(T.Term.only(x, xs), T.Term.only(y, xs)), N.Sub(r1, xs), N.Sub(r, xs), mat.only(k, r1, xs, h),
        s => then(T.Term.only(x, xs), T.Term.only(y, xs), N.Sub(r2, xs), N.Sub(r, xs), only(x, r2, xs, s), z => only(y, r, xs, z)))

def Len(xs: N.Keys()) -> Nat:
  List.length(&2, N.Key(), xs)

# r then has 4 * Len(r) more nodes than the names of t need
def Room(+t: Bk.Term, +r: N.Keys()) -> Data:
  {Nat.is_le(3n+Four(Len(Term.names(t, r))), Nat.add(Size(t), Four(Len(r)))) == True{} : Bool}

def room.one(+n: Nat, +l: Nat, h: {Nat.is_le(3n, n) == True{} : Bool}) -> {Nat.is_le(3n+l, Nat.add(n, l)) == True{} : Bool}:
  L.lin([n, l], L.P{L.C{3n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.C{3n}, L.V{0n}}], (h, Unit{}), {==})

# a node with one part, and with two
def room.up(+j: Nat, +l: Nat, +n: Nat, +s: Nat, h: {Nat.is_le(l, Nat.add(n, s)) == True{} : Bool}) -> {Nat.is_le(l, Nat.add(Nat.add(j, n), s)) == True{} : Bool}:
  L.lin([j, l, n, s], L.V{1n}, L.P{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}, [L.F{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}], (h, Unit{}), {==})

def room.two(+j: Nat, +l: Nat, +a: Nat, +m: Nat, +b: Nat, +s: Nat, h: {Nat.is_le(3n+l, Nat.add(a, m)) == True{} : Bool}, g: {Nat.is_le(3n+m, Nat.add(b, s)) == True{} : Bool}) -> {Nat.is_le(3n+l, Nat.add(Nat.add(j, Nat.add(a, b)), s)) == True{} : Bool}:
  L.lin([j, l, a, m, b, s], L.P{L.C{3n}, L.V{1n}}, L.P{L.P{L.V{0n}, L.P{L.V{2n}, L.V{4n}}}, L.V{5n}}, [L.F{L.P{L.C{3n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}}, L.F{L.P{L.C{3n}, L.V{3n}}, L.P{L.V{4n}, L.V{5n}}}], (h, (g, Unit{})), {==})

# a byte of a name has 72 nodes
def name.least(+l: Nat) -> {Nat.is_le(8n, Nat.add(l, Nat.mul(71n, 1n+l))) == True{} : Bool}:
  L.lin([l, Nat.mul(63n, 1n+l)], L.C{8n}, L.P{L.V{0n}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}}}}}}}}}, [], Unit{}, {==})

def mat.room(k: N.Key(), +r: N.Keys(), +a: Nat, +b: Nat, +s: Nat, h: {Nat.is_le(6n+Four(Len(r)), Nat.add(Nat.add(a, b), s)) == True{} : Bool}) -> {Nat.is_le(3n+Four(Len(Mat.names(k, r))), Nat.add(6n+Nat.add(Pg.Form.size.name(k), Nat.add(a, b)), s)) == True{} : Bool}:
  match k:
    case Nil{}:
      +l = Len(r)
      L.lin([l, a, b, s], L.P{L.C{3n}, L.P{L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{0n}}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{0n}}}}}, L.P{L.P{L.C{6n}, L.P{L.C{3n}, L.P{L.V{1n}, L.V{2n}}}}, L.V{3n}}, [L.F{L.P{L.C{6n}, L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}}, L.P{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}}], (h, Unit{}), {==})
    case Con{+c, +rest}:
      +l = Len(r)
      +w = Nat.add(List.length(&2, Word(8n), rest), Nat.mul(71n, 1n+List.length(&2, Word(8n), rest)))
      L.lin([l, a, b, s, w], L.P{L.C{3n}, L.P{L.P{L.P{L.C{5n}, L.V{0n}}, L.P{L.C{5n}, L.V{0n}}}, L.P{L.P{L.C{5n}, L.V{0n}}, L.P{L.C{5n}, L.V{0n}}}}}, L.P{L.P{L.C{6n}, L.P{L.P{L.C{4n}, L.V{4n}}, L.P{L.V{1n}, L.V{2n}}}}, L.V{3n}}, [L.F{L.P{L.C{6n}, L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}}, L.P{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}}, L.F{L.C{8n}, L.V{4n}}], (h, (name.least(List.length(&2, Word(8n), rest)), Unit{})), {==})

# FACT: a term has four nodes for each of its names
def room(t: Bk.Term, +r: N.Keys()) -> Room(t, r):
  match t:
    case Bk.Term.Var{+i}:
      room.one(Size(Bk.Term.Var{i}), Four(Len(r)), size.least(Bk.Term.Var{i}))
    case Bk.Term.Ref{+k}:
      room.one(Size(Bk.Term.Ref{k}), Four(Len(r)), size.least(Bk.Term.Ref{k}))
    case Bk.Term.Efq{}:
      room.one(Size(Bk.Term.Efq{}), Four(Len(r)), size.least(Bk.Term.Efq{}))
    case Bk.Term.Rfl{}:
      room.one(Size(Bk.Term.Rfl{}), Four(Len(r)), size.least(Bk.Term.Rfl{}))
    case Bk.Term.Typ{+q}:
      room.one(Size(Bk.Term.Typ{q}), Four(Len(r)), size.least(Bk.Term.Typ{q}))
    case Bk.Term.Enu{+ks}:
      room.one(Size(Bk.Term.Enu{ks}), Four(Len(r)), size.least(Bk.Term.Enu{ks}))
    case Bk.Term.All{+a, +b, +c}:
      room.one(Size(Bk.Term.All{a, b, c}), Four(Len(r)), size.least(Bk.Term.All{a, b, c}))
    case Bk.Term.Sig{+a, +b, +c}:
      room.one(Size(Bk.Term.Sig{a, b, c}), Four(Len(r)), size.least(Bk.Term.Sig{a, b, c}))
    case Bk.Term.Eql{+a, +b, +c}:
      room.one(Size(Bk.Term.Eql{a, b, c}), Four(Len(r)), size.least(Bk.Term.Eql{a, b, c}))
    case Bk.Term.Lab{+k}:
      +l = Len(r)
      +w = Nat.mul(72n, List.length(&2, Word(8n), k))
      L.lin([l, w], L.P{L.C{3n}, L.P{L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{0n}}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{0n}}}}}, L.P{L.P{L.C{4n}, L.P{L.C{3n}, L.V{1n}}}, L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}}, [], Unit{}, {==})
    case Bk.Term.Ann{+x, +U}:
      +a = Size(x)
      +b = Size(U)
      +l = Four(Len(Term.names(x, r)))
      +s = Four(Len(r))
      L.lin([a, b, l, s], L.P{L.C{3n}, L.V{2n}}, L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}}, [L.F{L.P{L.C{3n}, L.V{2n}}, L.P{L.V{0n}, L.V{3n}}}], (room(x, r), Unit{}), {==})
    case Bk.Term.Lam{_, +x}:
      room.up(8n, 3n+Four(Len(Term.names(x, r))), Size(x), Four(Len(r)), room(x, r))
    case Bk.Term.Prj{+x}:
      room.up(4n, 3n+Four(Len(Term.names(x, r))), Size(x), Four(Len(r)), room(x, r))
    case Bk.Term.Let{_, +v, +f}:
      +m = Term.names(f, r)
      room.two(9n, Four(Len(Term.names(v, m))), Size(v), Four(Len(m)), Size(f), Four(Len(r)), room(v, m), room(f, r))
    case Bk.Term.Min{+a, +b}:
      +m = Term.names(b, r)
      room.two(5n, Four(Len(Term.names(a, m))), Size(a), Four(Len(m)), Size(b), Four(Len(r)), room(a, m), room(b, r))
    case Bk.Term.App{_, +f, +x}:
      +m = Term.names(x, r)
      room.two(9n, Four(Len(Term.names(f, m))), Size(f), Four(Len(m)), Size(x), Four(Len(r)), room(f, m), room(x, r))
    case Bk.Term.Tup{_, +a, +b}:
      +m = Term.names(b, r)
      room.two(9n, Four(Len(Term.names(a, m))), Size(a), Four(Len(m)), Size(b), Four(Len(r)), room(a, m), room(b, r))
    case Bk.Term.Rwt{+x, +U, +y}:
      +m1 = Term.names(y, r)
      +a = Size(x)
      +b = Size(U)
      +c = Size(y)
      +l = Four(Len(Term.names(x, m1)))
      +m = Four(Len(m1))
      +s = Four(Len(r))
      L.lin([a, b, c, l, m, s], L.P{L.C{3n}, L.V{3n}}, L.P{L.P{L.C{6n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}}, L.V{5n}}, [L.F{L.P{L.C{3n}, L.V{3n}}, L.P{L.V{0n}, L.V{4n}}}, L.F{L.P{L.C{3n}, L.V{4n}}, L.P{L.V{2n}, L.V{5n}}}], (room(x, m1), (room(y, r), Unit{})), {==})
    case Bk.Term.Mat{+k, +x, +y}:
      +m1 = Term.names(y, r)
      +m2 = Term.names(x, m1)
      +a = Size(x)
      +b = Size(y)
      +l = Four(Len(m2))
      +m = Four(Len(m1))
      +s = Four(Len(r))
      mat.room(k, m2, a, b, s, L.lin([a, b, l, m, s], L.P{L.C{6n}, L.V{2n}}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{4n}}, [L.F{L.P{L.C{3n}, L.V{2n}}, L.P{L.V{0n}, L.V{3n}}}, L.F{L.P{L.C{3n}, L.V{3n}}, L.P{L.V{1n}, L.V{4n}}}], (room(x, m1), (room(y, r), Unit{})), {==}))

# Functions
# ---------

# how many Lams and Mats the parts of t have that run
def Arms(t: Bk.Term) -> Nat:
  match t:
    case Bk.Term.Ann{x, _}:
      Arms(x)
    case Bk.Term.Let{_, v, f}:
      Nat.add(Arms(v), Arms(f))
    case Bk.Term.Min{a, b}:
      Nat.add(Arms(a), Arms(b))
    case Bk.Term.Lam{_, b}:
      1n+Arms(b)
    case Bk.Term.App{_, f, x}:
      Nat.add(Arms(f), Arms(x))
    case Bk.Term.Tup{_, a, b}:
      Nat.add(Arms(a), Arms(b))
    case Bk.Term.Prj{h}:
      Arms(h)
    case Bk.Term.Mat{_, h, m}:
      1n+Nat.add(Arms(h), Arms(m))
    case Bk.Term.Rwt{e, _, f}:
      Nat.add(Arms(e), Arms(f))
    case _:
      0n

# FACT: a term has a node for each unit of its Cap, and two for each Lam and each Mat
def cap(t: Bk.Term) -> {Nat.is_le(Nat.add(T.Cap(t), Double(Arms(t))), Size(t)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Ann{+x, +U}:
      +ca = T.Cap(x)
      +ka = Arms(x)
      +na = Size(x)
      +u = Size(U)
      L.lin([ca, ka, na, u], L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.V{1n}, L.V{1n}}}, L.P{L.C{5n}, L.P{L.V{2n}, L.V{3n}}}, [L.F{L.P{L.V{0n}, L.P{L.V{1n}, L.V{1n}}}, L.V{2n}}], (cap(x), Unit{}), {==})
    case Bk.Term.Let{_, +v, +f}:
      +ca = T.Cap(v)
      +cb = T.Cap(f)
      +ka = Arms(v)
      +kb = Arms(f)
      +na = Size(v)
      +nb = Size(f)
      L.lin([ca, cb, ka, kb, na, nb], L.P{L.P{L.C{3n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.V{2n}, L.V{3n}}, L.P{L.V{2n}, L.V{3n}}}}, L.P{L.C{9n}, L.P{L.V{4n}, L.V{5n}}}, [L.F{L.P{L.V{0n}, L.P{L.V{2n}, L.V{2n}}}, L.V{4n}}, L.F{L.P{L.V{1n}, L.P{L.V{3n}, L.V{3n}}}, L.V{5n}}], (cap(v), (cap(f), Unit{})), {==})
    case Bk.Term.Min{+a, +b}:
      +ca = T.Cap(a)
      +cb = T.Cap(b)
      +ka = Arms(a)
      +kb = Arms(b)
      +na = Size(a)
      +nb = Size(b)
      L.lin([ca, cb, ka, kb, na, nb], L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.V{2n}, L.V{3n}}, L.P{L.V{2n}, L.V{3n}}}}, L.P{L.C{5n}, L.P{L.V{4n}, L.V{5n}}}, [L.F{L.P{L.V{0n}, L.P{L.V{2n}, L.V{2n}}}, L.V{4n}}, L.F{L.P{L.V{1n}, L.P{L.V{3n}, L.V{3n}}}, L.V{5n}}], (cap(a), (cap(b), Unit{})), {==})
    case Bk.Term.Lam{_, +x}:
      +ca = T.Cap(x)
      +ka = Arms(x)
      +na = Size(x)
      L.lin([ca, ka, na], L.P{L.P{L.C{4n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.V{1n}}}}, L.P{L.C{8n}, L.V{2n}}, [L.F{L.P{L.V{0n}, L.P{L.V{1n}, L.V{1n}}}, L.V{2n}}], (cap(x), Unit{}), {==})
    case Bk.Term.App{_, +f, +x}:
      +ca = T.Cap(f)
      +cb = T.Cap(x)
      +ka = Arms(f)
      +kb = Arms(x)
      +na = Size(f)
      +nb = Size(x)
      L.lin([ca, cb, ka, kb, na, nb], L.P{L.P{L.C{9n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.V{2n}, L.V{3n}}, L.P{L.V{2n}, L.V{3n}}}}, L.P{L.C{9n}, L.P{L.V{4n}, L.V{5n}}}, [L.F{L.P{L.V{0n}, L.P{L.V{2n}, L.V{2n}}}, L.V{4n}}, L.F{L.P{L.V{1n}, L.P{L.V{3n}, L.V{3n}}}, L.V{5n}}], (cap(f), (cap(x), Unit{})), {==})
    case Bk.Term.Tup{_, +a, +b}:
      +ca = T.Cap(a)
      +cb = T.Cap(b)
      +ka = Arms(a)
      +kb = Arms(b)
      +na = Size(a)
      +nb = Size(b)
      L.lin([ca, cb, ka, kb, na, nb], L.P{L.P{L.C{3n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.V{2n}, L.V{3n}}, L.P{L.V{2n}, L.V{3n}}}}, L.P{L.C{9n}, L.P{L.V{4n}, L.V{5n}}}, [L.F{L.P{L.V{0n}, L.P{L.V{2n}, L.V{2n}}}, L.V{4n}}, L.F{L.P{L.V{1n}, L.P{L.V{3n}, L.V{3n}}}, L.V{5n}}], (cap(a), (cap(b), Unit{})), {==})
    case Bk.Term.Prj{+x}:
      +ca = T.Cap(x)
      +ka = Arms(x)
      +na = Size(x)
      L.lin([ca, ka, na], L.P{L.P{L.C{4n}, L.V{0n}}, L.P{L.V{1n}, L.V{1n}}}, L.P{L.C{4n}, L.V{2n}}, [L.F{L.P{L.V{0n}, L.P{L.V{1n}, L.V{1n}}}, L.V{2n}}], (cap(x), Unit{}), {==})
    case Bk.Term.Mat{+k, +x, +y}:
      +ca = T.Cap(x)
      +cb = T.Cap(y)
      +ka = Arms(x)
      +kb = Arms(y)
      +na = Size(x)
      +nb = Size(y)
      +w = Nat.mul(72n, List.length(&2, Word(8n), k))
      L.lin([ca, cb, ka, kb, na, nb, w], L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{1n}, L.P{L.V{2n}, L.V{3n}}}, L.P{L.C{1n}, L.P{L.V{2n}, L.V{3n}}}}}, L.P{L.C{6n}, L.P{L.P{L.C{3n}, L.V{6n}}, L.P{L.V{4n}, L.V{5n}}}}, [L.F{L.P{L.V{0n}, L.P{L.V{2n}, L.V{2n}}}, L.V{4n}}, L.F{L.P{L.V{1n}, L.P{L.V{3n}, L.V{3n}}}, L.V{5n}}], (cap(x), (cap(y), Unit{})), {==})
    case Bk.Term.Rwt{+x, +U, +y}:
      +ca = T.Cap(x)
      +cb = T.Cap(y)
      +ka = Arms(x)
      +kb = Arms(y)
      +na = Size(x)
      +nb = Size(y)
      +u = Size(U)
      L.lin([ca, cb, ka, kb, na, nb, u], L.P{L.P{L.C{3n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.V{2n}, L.V{3n}}, L.P{L.V{2n}, L.V{3n}}}}, L.P{L.C{6n}, L.P{L.V{4n}, L.P{L.V{6n}, L.V{5n}}}}, [L.F{L.P{L.V{0n}, L.P{L.V{2n}, L.V{2n}}}, L.V{4n}}, L.F{L.P{L.V{1n}, L.P{L.V{3n}, L.V{3n}}}, L.V{5n}}], (cap(x), (cap(y), Unit{})), {==})

def Some.len(r: Maybe<&2, List<&2, Bool>>) -> Nat:
  match r:
    case Some{ds}:
      List.length(&2, Bool, ds)
    case None{}:
      0n

def lam.len(d: Bool, r: Maybe<&2, List<&2, Bool>>, +n: Nat, h: {Nat.is_le(Some.len(r), 1n+n) == True{} : Bool}) -> {Nat.is_le(Some.len(Fc.Flags.lam(d, r)), 2n+n) == True{} : Bool}:
  match r:
    case None{}:
      {==}
    case Some{value}:
      h

def prj.len(r: Maybe<&2, List<&2, Bool>>, +n: Nat, h: {Nat.is_le(Some.len(r), 1n+n) == True{} : Bool}) -> {Nat.is_le(Some.len(Fc.Flags.prj(r)), 1n+n) == True{} : Bool}:
  match r:
    case Some{Con{_, Con{_, +ds}}}:
      +l = List.length(&2, Bool, ds)
      L.lin([l, n], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}}], (h, Unit{}), {==})
    case Some{Con{_, Nil{}}}:
      K.le.of_zero(n)
    case Some{Nil{}}:
      K.le.of_zero(n)
    case None{}:
      K.le.of_zero(1n+n)

def min.len(a: List<&2, Bool>, b: List<&2, Bool>) -> {Nat.is_le(List.length(&2, Bool, Fc.Flags.min(a, b)), List.length(&2, Bool, a)) == True{} : Bool}:
  match a b:
    case Con{_, +xs} Con{_, +ys}:
      min.len(xs, ys)
    case Con{_, +xs} Nil{}:
      K.le.of_zero(1n+List.length(&2, Bool, xs))
    case Nil{} _:
      {==}

def mat.len(r: Maybe<&2, List<&2, Bool>>, s: Maybe<&2, List<&2, Bool>>, +n: Nat, +m: Nat, h: {Nat.is_le(Some.len(r), 1n+n) == True{} : Bool}, g: {Nat.is_le(Some.len(s), 1n+m) == True{} : Bool}) -> {Nat.is_le(Some.len(Fc.Flags.mat(r, s)), 2n+Nat.add(n, m)) == True{} : Bool}:
  match r s:
    case Some{+xs} Some{Con{_, +ys}}:
      +a = List.length(&2, Bool, Fc.Flags.min(xs, ys))
      +b = List.length(&2, Bool, xs)
      L.lin([a, b, n, m], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.P{L.V{2n}, L.V{3n}}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{1n}, L.P{L.C{1n}, L.V{2n}}}], (min.len(xs, ys), (h, Unit{})), {==})
    case Some{_} Some{Nil{}}:
      K.le.of_zero(1n+Nat.add(n, m))
    case Some{+xs} None{}:
      +b = List.length(&2, Bool, xs)
      L.lin([b, n, m], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.P{L.V{1n}, L.V{2n}}}, [L.F{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}], (h, Unit{}), {==})
    case None{} Some{Con{_, +ys}}:
      +b = List.length(&2, Bool, ys)
      L.lin([b, n, m], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.P{L.V{1n}, L.V{2n}}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{2n}}}], (g, Unit{}), {==})
    case None{} Some{Nil{}}:
      K.le.of_zero(1n+Nat.add(n, m))
    case None{} None{}:
      K.le.of_zero(2n+Nat.add(n, m))

def app.len(r: Maybe<&2, List<&2, Bool>>, +n: Nat, +m: Nat, h: {Nat.is_le(Some.len(r), 1n+n) == True{} : Bool}) -> {Nat.is_le(Some.len(Fc.Flags.app(r)), 1n+Nat.add(n, m)) == True{} : Bool}:
  match r:
    case Some{Con{_, +ds}}:
      +b = List.length(&2, Bool, ds)
      L.lin([b, n, m], L.V{0n}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}}], (h, Unit{}), {==})
    case Some{Nil{}}:
      K.le.of_zero(1n+Nat.add(n, m))
    case None{}:
      K.le.of_zero(1n+Nat.add(n, m))

def flags(t: Bk.Term) -> {Nat.is_le(Some.len(Fc.Term.flags(t)), 1n+Arms(t)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{_}:
      K.le.of_zero(1n+0n)
    case Bk.Term.Ref{_}:
      K.le.of_zero(1n+0n)
    case Bk.Term.Ann{_, _}:
      K.le.of_zero(1n+0n)
    case Bk.Term.Let{_, _, _}:
      K.le.of_zero(1n+0n)
    case Bk.Term.Min{_, _}:
      K.le.of_zero(1n+0n)
    case Bk.Term.Tup{_, _, _}:
      K.le.of_zero(1n+0n)
    case Bk.Term.Rfl{}:
      K.le.of_zero(1n+0n)
    case Bk.Term.Lab{_}:
      K.le.of_zero(1n+0n)
    case Bk.Term.Rwt{_, _, _}:
      K.le.of_zero(1n+0n)
    case Bk.Term.Efq{}:
      K.le.of_zero(1n+0n)
    case Bk.Term.Typ{_}:
      K.le.of_zero(1n+0n)
    case Bk.Term.All{_, _, _}:
      K.le.of_zero(1n+0n)
    case Bk.Term.Sig{_, _, _}:
      K.le.of_zero(1n+0n)
    case Bk.Term.Enu{_}:
      K.le.of_zero(1n+0n)
    case Bk.Term.Eql{_, _, _}:
      K.le.of_zero(1n+0n)
    case Bk.Term.Lam{+q, +b}:
      lam.len(Cd.Quan.is_dead(q), Fc.Term.flags(b), Arms(b), flags(b))
    case Bk.Term.Prj{+b}:
      prj.len(Fc.Term.flags(b), Arms(b), flags(b))
    case Bk.Term.Mat{_, +x, +y}:
      mat.len(Fc.Term.flags(x), Fc.Term.flags(y), Arms(x), Arms(y), flags(x), flags(y))
    case Bk.Term.App{_, +f, Bk.Term.Var{_}}:
      app.len(Fc.Term.flags(f), Arms(f), 0n, flags(f))
    case Bk.Term.App{_, +f, Bk.Term.Ref{+a}}:
      K.le.of_zero(1n+Arms(Bk.Term.App{Bk.Quan.Q1{}, f, Bk.Term.Ref{a}}))
    case Bk.Term.App{_, +f, Bk.Term.Ann{+a, +b}}:
      K.le.of_zero(1n+Arms(Bk.Term.App{Bk.Quan.Q1{}, f, Bk.Term.Ann{a, b}}))
    case Bk.Term.App{_, +f, Bk.Term.Let{+a, +b, +c}}:
      K.le.of_zero(1n+Arms(Bk.Term.App{Bk.Quan.Q1{}, f, Bk.Term.Let{a, b, c}}))
    case Bk.Term.App{_, +f, Bk.Term.Typ{+a}}:
      K.le.of_zero(1n+Arms(Bk.Term.App{Bk.Quan.Q1{}, f, Bk.Term.Typ{a}}))
    case Bk.Term.App{_, +f, Bk.Term.Min{+a, +b}}:
      K.le.of_zero(1n+Arms(Bk.Term.App{Bk.Quan.Q1{}, f, Bk.Term.Min{a, b}}))
    case Bk.Term.App{_, +f, Bk.Term.All{+a, +b, +c}}:
      K.le.of_zero(1n+Arms(Bk.Term.App{Bk.Quan.Q1{}, f, Bk.Term.All{a, b, c}}))
    case Bk.Term.App{_, +f, Bk.Term.Lam{+a, +b}}:
      K.le.of_zero(1n+Arms(Bk.Term.App{Bk.Quan.Q1{}, f, Bk.Term.Lam{a, b}}))
    case Bk.Term.App{_, +f, Bk.Term.App{+a, +b, +c}}:
      K.le.of_zero(1n+Arms(Bk.Term.App{Bk.Quan.Q1{}, f, Bk.Term.App{a, b, c}}))
    case Bk.Term.App{_, +f, Bk.Term.Sig{+a, +b, +c}}:
      K.le.of_zero(1n+Arms(Bk.Term.App{Bk.Quan.Q1{}, f, Bk.Term.Sig{a, b, c}}))
    case Bk.Term.App{_, +f, Bk.Term.Tup{+a, +b, +c}}:
      K.le.of_zero(1n+Arms(Bk.Term.App{Bk.Quan.Q1{}, f, Bk.Term.Tup{a, b, c}}))
    case Bk.Term.App{_, +f, Bk.Term.Prj{+a}}:
      K.le.of_zero(1n+Arms(Bk.Term.App{Bk.Quan.Q1{}, f, Bk.Term.Prj{a}}))
    case Bk.Term.App{_, +f, Bk.Term.Enu{+a}}:
      K.le.of_zero(1n+Arms(Bk.Term.App{Bk.Quan.Q1{}, f, Bk.Term.Enu{a}}))
    case Bk.Term.App{_, +f, Bk.Term.Lab{+a}}:
      K.le.of_zero(1n+Arms(Bk.Term.App{Bk.Quan.Q1{}, f, Bk.Term.Lab{a}}))
    case Bk.Term.App{_, +f, Bk.Term.Mat{+a, +b, +c}}:
      K.le.of_zero(1n+Arms(Bk.Term.App{Bk.Quan.Q1{}, f, Bk.Term.Mat{a, b, c}}))
    case Bk.Term.App{_, +f, Bk.Term.Efq{}}:
      K.le.of_zero(1n+Arms(Bk.Term.App{Bk.Quan.Q1{}, f, Bk.Term.Efq{}}))
    case Bk.Term.App{_, +f, Bk.Term.Eql{+a, +b, +c}}:
      K.le.of_zero(1n+Arms(Bk.Term.App{Bk.Quan.Q1{}, f, Bk.Term.Eql{a, b, c}}))
    case Bk.Term.App{_, +f, Bk.Term.Rfl{}}:
      K.le.of_zero(1n+Arms(Bk.Term.App{Bk.Quan.Q1{}, f, Bk.Term.Rfl{}}))
    case Bk.Term.App{_, +f, Bk.Term.Rwt{+a, +b, +c}}:
      K.le.of_zero(1n+Arms(Bk.Term.App{Bk.Quan.Q1{}, f, Bk.Term.Rwt{a, b, c}}))

def take.len(n: Nat, ds: List<&2, Bool>) -> {Nat.is_le(List.length(&2, Bool, Fc.Flags.take(n, ds)), List.length(&2, Bool, ds)) == True{} : Bool}:
  match n ds:
    case 0n Nil{}:
      {==}
    case 0n Con{_, +rest}:
      K.le.of_zero(1n+List.length(&2, Bool, rest))
    case 1n+_ Nil{}:
      {==}
    case 1n+(+p) Con{_, +rest}:
      take.len(p, rest)

def first.len(d: Bool, r: Maybe<&2, List<&2, Bool>>, +n: Nat, h: {Nat.is_le(Some.len(r), 1n+n) == True{} : Bool}) -> {Nat.is_le(List.length(&2, Bool, Fc.Flags.first(d, r)), 1n+n) == True{} : Bool}:
  match r:
    case Some{Con{_, +ds}}:
      +b = List.length(&2, Bool, ds)
      +a = List.length(&2, Bool, Fc.Flags.take(18n, ds))
      L.lin([a, b, n], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.V{2n}}}], (take.len(18n, ds), (h, Unit{})), {==})
    case Some{Nil{}}:
      K.le.of_zero(n)
    case None{}:
      K.le.of_zero(n)

# FACT: a def takes an argument for each Lam and each Mat at most, and one more
def args(takes: Bool, +v: Bk.Term) -> {Nat.is_le(List.length(&2, Bool, Fc.Def.args(takes, v)), 1n+Arms(v)) == True{} : Bool}:
  match takes:
    case True{}:
      first.len(Nv.Term.is_dead_fun(v), Fc.Term.flags(v), Arms(v), flags(v))
    case False{}:
      K.le.of_zero(1n+Arms(v))

# FACT: a def has 21 nodes more than its value
def nodes(+k: N.Key(), +U: Bk.Term, +v: Bk.Term, -o: Bool) -> {Nat.is_le(21n+Size(v), Pl.Def.nodes(Bk.Def{k, U, v, o})) == True{} : Bool}:
  +m = Nat.mul(72n, List.length(&2, Word(8n), k))
  +u = Size(U)
  +s = Size(v)
  L.lin([m, u, s], L.P{L.C{21n}, L.V{2n}}, L.P{L.C{15n}, L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.C{3n}}}, [L.F{L.C{3n}, L.V{1n}}], (size.least(U), Unit{}), {==})
