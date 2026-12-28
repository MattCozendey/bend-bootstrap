# flat: what the naive code builds from other codes
# =================================================
#
# A frame, a trim, a match and a call of codes with labels of xs have labels of xs too
# (xs has Q0 and Q1). Fit(c, xs, m): so it is for c, which has at most m functions. Each
# FACT here says how many a code has that Naive builds.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Runtime/proofs/gc_lin.bend as L
import ./few_names.bend as N
import ./few_emit.bend as E
import ./few_select.bend as S
import ./few_flat.bend as F

def Me() -> Data:
  Maybe<&2, List<&2, Word(8n)>>

def Pends() -> Data:
  List<&2, Nv.Pend>

def Mask() -> Data:
  List<&2, Bool>

def Fit(+c: Cd.Code, +xs: N.Keys(), +m: Nat) -> Data:
  K.P2(F.Code.only(c, xs), {Nat.is_le(F.Code.funs(c), m) == True{} : Bool})

def Atoms.only(as: List<&2, Cd.Atom>, +xs: N.Keys()) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{a, rest}:
      K.P2(F.Atom.only(a, xs), Atoms.only(rest, xs))

def Ops.only(ops: List<&2, Nv.Op>, +xs: N.Keys()) -> Data:
  match ops:
    case Nil{}:
      Unit
    case Con{Nv.Op.open{a}, rest}:
      K.P2(F.Atom.only(a, xs), Ops.only(rest, xs))
    case Con{Nv.Op.con{a, b}, rest}:
      K.P2(K.P2(F.Atom.only(a, xs), F.Atom.only(b, xs)), Ops.only(rest, xs))
    case Con{Nv.Op.unpair{a}, rest}:
      K.P2(F.Atom.only(a, xs), Ops.only(rest, xs))

# the instructions of o and the atom that they give
def Gives(o: Nv.Ops, +xs: N.Keys()) -> Data:
  match o:
    case Nv.Ops{ops, a, _}:
      K.P2(Ops.only(ops, xs), F.Atom.only(a, xs))

def and.i(a: Cd.Atom, -xs: N.Keys(), -P: Data, h: F.Atom.only(a, xs), g: P) -> F.And(a, xs, P):
  match a:
    case Cd.Atom.lab{_}:
      (h, g)
    case Cd.Atom.loc{_}:
      g
    case Cd.Atom.rfl{}:
      g
    case Cd.Atom.opq{}:
      g
    case Cd.Atom.nil{}:
      g
    case Cd.Atom.glo{_}:
      g
    case Cd.Atom.bad{}:
      g

def ands.i(as: List<&2, Cd.Atom>, -xs: N.Keys(), -P: Data, h: Atoms.only(as, xs), g: P) -> F.Ands(as, xs, P):
  match as:
    case Nil{}:
      g
    case Con{+a, +rest}:
      (i, j) = h
      and.i(a, xs, F.Ands(rest, xs, P), i, ands.i(rest, xs, P, j, g))

def flag(d: Bool, -xs: N.Keys(), q: S.Quans(xs)) -> F.Atom.only(Nv.Atom.flag(d), xs):
  match d:
    case False{}:
      match q:
        case Tuple{fst, snd}:
          snd
    case True{}:
      F.and.fst(Nv.Atom.flag(True{}), xs, N.In(xs, Cd.Name.quan(False{})), q)

def opened(+a: Cd.Atom, +c: Cd.Code, -xs: N.Keys(), -m: Nat, h: F.Atom.only(a, xs), g: Fit(c, xs, m)) -> Fit(Cd.Code.open{a, c}, xs, m):
  (x, y) = g
  (and.i(a, xs, F.Code.only(c, xs), h, x), y)

def con.fit(+a: Cd.Atom, +b: Cd.Atom, +c: Cd.Code, -xs: N.Keys(), -m: Nat, ha: F.Atom.only(a, xs), hb: F.Atom.only(b, xs), g: Fit(c, xs, m)) -> Fit(Cd.Code.con{a, b, c}, xs, m):
  (x, y) = g
  (and.i(a, xs, F.And(b, xs, F.Code.only(c, xs)), ha, and.i(b, xs, F.Code.only(c, xs), hb, x)), y)

def unpaired(+a: Cd.Atom, +c: Cd.Code, -xs: N.Keys(), -m: Nat, +q: S.Quans(xs), h: F.Atom.only(a, xs), g: Fit(c, xs, m)) -> Fit(Cd.Code.unpair{a, c}, xs, m):
  (x, y) = g
  ((q, and.i(a, xs, F.Code.only(c, xs), h, x)), y)

# an argument: its label, and a level
def flagged(+d: Bool, +n: Nat, +c: Cd.Code, -xs: N.Keys(), -m: Nat, +q: S.Quans(xs), g: Fit(c, xs, m)) -> Fit(Cd.Code.con{Nv.Atom.flag(d), Cd.Atom.loc{n}, c}, xs, m):
  con.fit(Nv.Atom.flag(d), Cd.Atom.loc{n}, c, xs, m, flag(d, xs, q), Unit{}, g)

# Lists of values
# ---------------

def run.ops(ops: List<&2, Nv.Op>, +c: Cd.Code, -xs: N.Keys(), -m: Nat, +q: S.Quans(xs), h: Ops.only(ops, xs), g: Fit(c, xs, m)) -> Fit(Nv.Ops.code(ops, c), xs, m):
  match ops:
    case Nil{}:
      g
    case Con{Nv.Op.open{+a}, +rest}:
      (i, j) = h
      run.ops(rest, Cd.Code.open{a, c}, xs, m, q, j, opened(a, c, xs, m, i, g))
    case Con{Nv.Op.con{+a, +b}, +rest}:
      (i, j) = h
      (i1, i2) = i
      run.ops(rest, Cd.Code.con{a, b, c}, xs, m, q, j, con.fit(a, b, c, xs, m, i1, i2, g))
    case Con{Nv.Op.unpair{+a}, +rest}:
      (i, j) = h
      run.ops(rest, Cd.Code.unpair{a, c}, xs, m, q, j, unpaired(a, c, xs, m, q, i, g))

def enter(ds: Pends(), me: Me(), +a: Cd.Atom, +p: Cd.Atom, +c: Cd.Code, -xs: N.Keys(), -m: Nat, ha: F.Atom.only(a, xs), hp: F.Atom.only(p, xs), g: Fit(c, xs, m)) -> Fit(Nv.Code.enter(ds, me, a, p, c), xs, m):
  match ds me:
    case Nil{} None{}:
      opened(a, c, xs, m, ha, g)
    case Nil{} Some{_}:
      con.fit(a, p, c, xs, m, ha, hp, g)
    case Con{_, _} _:
      con.fit(a, p, c, xs, m, ha, hp, g)

def ops.enter(+me: Me(), o: Nv.Ops, +ds: Pends(), +p: Cd.Atom, +c: Cd.Code, -xs: N.Keys(), -m: Nat, +q: S.Quans(xs), h: Gives(o, xs), hp: F.Atom.only(p, xs), g: Fit(c, xs, m)) -> Fit(Nv.Ops.enter(me, o, ds, p, c), xs, m):
  match o:
    case Nv.Ops{+ops1, +a, _}:
      (i, j) = h
      run.ops(ops1, Nv.Code.enter(ds, me, a, p, c), xs, m, q, i, enter(ds, me, a, p, c, xs, m, j, hp, g))

def entry(p: Nat, +e: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, -xs: N.Keys(), h: F.Atom.only(e, xs), g: Ops.only(ops, xs)) -> Gives(Nv.Ops.entry(p, e, n, ops), xs):
  match p:
    case 0n:
      Tuple{Tuple{h, g}, Unit{}}
    case 1n+pp:
      entry(pp, Cd.Atom.loc{1n+n}, 2n+n, Nv.Op.open{e} <> ops, xs, Unit{}, Tuple{h, g})

def rebuild(as: List<&2, Cd.Atom>, +b: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, -xs: N.Keys(), ha: Atoms.only(as, xs), hb: F.Atom.only(b, xs), g: Ops.only(ops, xs)) -> Gives(Nv.Ops.rebuild(as, b, n, ops), xs):
  match as:
    case Nil{}:
      Tuple{g, hb}
    case Con{head, tail}:
      {\{Tuple: ha1 => ha2 => rebuild(tail, Cd.Atom.loc{n}, 1n+n, Nv.Op.con{head, b} <> ops, xs, ha2, Unit{}, Tuple{Tuple{ha1, hb}, g})} : Atoms.only(head <> tail, xs) -> Gives(Nv.Ops.rebuild(head <> tail, b, n, ops), xs)}(ha)

def trim.go(a: Mask(), b: Mask(), r: Nat, +e: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +as: List<&2, Cd.Atom>, -xs: N.Keys(), he: F.Atom.only(e, xs), g: Ops.only(ops, xs), ha: Atoms.only(as, xs)) -> Gives(Nv.Ops.trim.go(a, b, r, e, n, ops, as), xs):
  match a b r:
    case Nil{} _ 0n:
      rebuild(as, e, n, ops, xs, ha, he, g)
    case Con{True{}, _} _ 0n:
      rebuild(as, e, n, ops, xs, ha, he, g)
    case Con{False{}, _} _ 0n:
      rebuild(as, e, n, ops, xs, ha, he, g)
    case Nil{} _ 1n+_:
      rebuild(as, Cd.Atom.nil{}, n, ops, xs, ha, Unit{}, g)
    case Con{True{}, +a2} +b2 1n+(+r2):
      trim.go(a2, Nv.Mask.tail(b2), 1n+r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, as}, xs, Unit{}, (he, g), (Unit{}, ha))
    case Con{False{}, +a2} Con{True{}, +b2} 1n+(+r2):
      trim.go(a2, b2, r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, as, xs, Unit{}, (he, g), ha)
    case Con{False{}, +a2} Con{False{}, +b2} 1n+(+r2):
      trim.go(a2, b2, 1n+r2, e, n, ops, as, xs, he, g, ha)
    case Con{False{}, +a2} Nil{} 1n+(+r2):
      trim.go(a2, Nil{}, 1n+r2, e, n, ops, as, xs, he, g, ha)

def bind(has: Bool, -x: Cd.Atom, -e: Cd.Atom, -n: Nat, -ops: List<&2, Nv.Op>, -xs: N.Keys(), hx: F.Atom.only(x, xs), he: F.Atom.only(e, xs), g: Ops.only(ops, xs)) -> Gives(Nv.Ops.bind(has, x, e, n, ops), xs):
  match has:
    case False{}:
      Tuple{g, he}
    case True{}:
      Tuple{Tuple{Tuple{hx, he}, g}, Unit{}}

def trim(+me: Me(), +a: Mask(), +b: Mask(), +e: Cd.Atom, +n: Nat, +ds: Pends(), +p: Cd.Atom, +c: Cd.Code, -xs: N.Keys(), -m: Nat, +q: S.Quans(xs), he: F.Atom.only(e, xs), hp: F.Atom.only(p, xs), g: Fit(c, xs, m)) ->
  Fit(Nv.Code.trim(me, a, b, e, n, ds, p, c), xs, m):
  ops.enter(me, Nv.Ops.trim(a, b, e, n, Nil{}), ds, p, c, xs, m, q, trim.go(a, b, Nv.Mask.gone(a, b), e, n, Nil{}, Nil{}, xs, he, Unit{}, Unit{}), hp, g)

# Frames
# ------

def push(+f: Cd.Code, +x: Cd.Atom, +c: Cd.Code, -xs: N.Keys(), +m1: Nat, +m2: Nat, hx: F.Atom.only(x, xs), hf: Fit(f, xs, m1), hc: Fit(c, xs, m2)) -> Fit(Cd.Code.push{f, [x], c}, xs, 1n+Nat.add(m1, m2)):
  (f1, f2) = hf
  (c1, c2) = hc
  (and.i(x, xs, K.P2(F.Code.only(f, xs), F.Code.only(c, xs)), hx, (f1, c1)), L.le.both(F.Code.funs(f), m1, F.Code.funs(c), m2, f2, c2))

def wait.of(o: Nv.Ops, +a: Mask(), +b: Mask(), +f: Cd.Code, +c: Cd.Code, -xs: N.Keys(), +m1: Nat, +m2: Nat, +q: S.Quans(xs), h: Gives(o, xs), hf: Fit(f, xs, m1), hc: Fit(c, xs, m2)) -> Fit(Nv.Code.wait.of(o, a, b, f, c), xs, 1n+Nat.add(m1, m2)):
  match o:
    case Nv.Ops{+ops1, +x, +n}:
      (i, j) = h
      +t = Nv.Code.trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c)
      run.ops(ops1, Cd.Code.push{f, [x], t}, xs, 1n+Nat.add(m1, m2), q, i, push(f, x, t, xs, m1, m2, j, hf, trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c, xs, m2, q, Unit{}, Unit{}, hc)))

# FACT: a frame of f, then c
def wait(+a: Mask(), +b: Mask(), +f: Cd.Code, +c: Cd.Code, -xs: N.Keys(), +m1: Nat, +m2: Nat, +q: S.Quans(xs), hf: Fit(f, xs, m1), hc: Fit(c, xs, m2)) -> Fit(Nv.Code.wait(a, b, f, c), xs, 1n+Nat.add(m1, m2)):
  wait.of(Nv.Ops.trim(a, b, Nv.Atom.e(), 1n, Nil{}), a, b, f, c, xs, m1, m2, q, trim.go(a, b, Nv.Mask.gone(a, b), Nv.Atom.e(), 1n, Nil{}, Nil{}, xs, Unit{}, Unit{}, Unit{}), hf, hc)

def then(+f: Cd.Code, +c: Cd.Code, -xs: N.Keys(), +m1: Nat, +m2: Nat, hf: Fit(f, xs, m1), hc: Fit(c, xs, m2)) -> Fit(Nv.Code.then(f, c), xs, 1n+Nat.add(m1, m2)):
  push(f, Cd.Atom.loc{1n}, Cd.Code.cut{[Nv.Atom.e()], c}, xs, m1, m2, Unit{}, hf, hc)

# Pending arguments
# -----------------

def args.ops(ds: Pends(), +p: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, -xs: N.Keys(), +q: S.Quans(xs), hp: F.Atom.only(p, xs), g: Ops.only(ops, xs)) -> Gives(Nv.Pend.args.ops(ds, p, n, ops), xs):
  match ds:
    case Nil{}:
      (g, hp)
    case Con{Nv.Pend.arg{_}, _}:
      (g, hp)
    case Con{Nv.Pend.field{_}, _}:
      (g, hp)
    case Con{Nv.Pend.fields{_, _}, _}:
      (g, hp)
    case Con{Nv.Pend.two{_}, _}:
      (((Unit{}, Unit{}), ((Unit{}, Unit{}), ((flag(False{}, xs, q), Unit{}), ((Unit{}, Unit{}), (Unit{}, (hp, g)))))), Unit{})

def leaf.of(o: Nv.Ops, +t: Bool, +c: Cd.Code, -xs: N.Keys(), +m: Nat, +q: S.Quans(xs), h: Gives(o, xs), g: Fit(c, xs, m)) -> Fit(Nv.Pend.leaf.of(o, t, c), xs, 1n+m):
  match o:
    case Nv.Ops{+ops1, +p, _}:
      (i, j) = h
      run.ops(ops1, Cd.Code.push{Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [p], Cd.Code.cut{[Nv.Atom.e()], c}}, xs, 1n+m, q, i,
        push(Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, p, Cd.Code.cut{[Nv.Atom.e()], c}, xs, 0n, m, j, (Unit{}, {==}), g))

# how many frames the arguments that wait cost
def Held(ds: List<&2, Nv.Pend>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{_, _}:
      1n

def leaf(ds: Pends(), me: Me(), +c: Cd.Code, -xs: N.Keys(), +m: Nat, +q: S.Quans(xs), g: Fit(c, xs, m)) -> Fit(Nv.Pend.leaf(ds, me, c), xs, Nat.add(Held(ds), m)):
  match ds me:
    case Nil{} None{}:
      g
    case Nil{} Some{_}:
      g
    case Con{+d, +rest} _:
      leaf.of(Nv.Pend.args.ops(Con{d, rest}, Nv.Atom.p(), 3n, Nil{}), Nv.Pend.is_raw(Con{d, rest}), c, xs, m, q, args.ops(Con{d, rest}, Nv.Atom.p(), 3n, Nil{}, xs, q, Unit{}, Unit{}), g)

# Functions
# ---------

def lam.data(b: Bk.Quan, +x: Cd.Atom, +c: Cd.Code, -xs: N.Keys(), -m: Nat, hx: F.Atom.only(x, xs), g: Fit(c, xs, m)) -> Fit(Nv.Lam.data(b, x, c), xs, m):
  match b:
    case Bk.Quan.Q0{}:
      g
    case Bk.Quan.Q1{}:
      g
    case Bk.Quan.Q2{}:
      opened(x, c, xs, m, hx, g)

def lam.bind(+me: Me(), +b: Bk.Quan, +s: Mask(), +x: Cd.Atom, +n: Nat, +ds: Pends(), +p: Cd.Atom, +c: Cd.Code, -xs: N.Keys(), -m: Nat, +q: S.Quans(xs), +hx: F.Atom.only(x, xs), hp: F.Atom.only(p, xs), g: Fit(c, xs, m)) ->
  Fit(Nv.Lam.bind(me, b, s, x, n, ds, p, c), xs, m):
  +o = Nv.Ops.bind(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{})
  lam.data(b, x, Nv.Ops.enter(me, o, ds, p, c), xs, m, hx, ops.enter(me, o, ds, p, c, xs, m, q, bind(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{}, xs, hx, Unit{}, Unit{}), hp, g))

def expect(dead: Bool, +a: Cd.Atom, +c: Cd.Code, -xs: N.Keys(), +m: Nat, +q: S.Quans(xs), ha: F.Atom.only(a, xs), g: Fit(c, xs, m)) -> Fit(Nv.Code.expect(dead, a, c), xs, m):
  match dead:
    case True{}:
      (x, y) = g
      (and.i(a, xs, K.P2(N.In(xs, Cd.Name.quan(True{})), K.P2(F.Code.only(c, xs), Unit)), ha, (K.p2.fst(N.In(xs, Cd.Name.quan(True{})), N.In(xs, Cd.Name.quan(False{})), q), (x, Unit{}))),
        (%Equal.sym(Nat, Nat.add(F.Code.funs(c), 0n), F.Code.funs(c), K.add.zero(F.Code.funs(c))) : {Nat.is_le(_, m) == True{} : Bool}; y : {Nat.is_le(Nat.add(F.Code.funs(c), 0n), m) == True{} : Bool}))
    case False{}:
      (x, y) = g
      (and.i(a, xs, K.P2(N.In(xs, Cd.Name.quan(True{})), K.P2(Unit, F.Code.only(c, xs))), ha, (K.p2.fst(N.In(xs, Cd.Name.quan(True{})), N.In(xs, Cd.Name.quan(False{})), q), (Unit{}, x))), y)

def lam.code(+me: Me(), +b: Bk.Quan, ds: Pends(), +s: Mask(), +c: Cd.Code, -xs: N.Keys(), +m: Nat, +q: S.Quans(xs), g: Fit(c, xs, m)) -> Fit(Nv.Lam.code(me, b, ds, s, c), xs, m):
  match ds:
    case Con{Nv.Pend.arg{_}, +rest}:
      +d = Nv.Lam.bind(me, b, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c)
      expect(Cd.Quan.is_dead(b), Cd.Atom.loc{3n}, Cd.Code.open{Cd.Atom.loc{4n}, d}, xs, m, q, Unit{}, lam.bind(me, b, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c, xs, m, q, Unit{}, Unit{}, g))
    case Con{Nv.Pend.two{+t}, +rest}:
      flagged(False{}, 7n, Nv.Lam.bind(me, b, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c), xs, m, q, lam.bind(me, b, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c, xs, m, q, Unit{}, Unit{}, g))
    case Con{Nv.Pend.field{_}, +rest}:
      lam.bind(me, b, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c, xs, m, q, Unit{}, Unit{}, g)
    case Con{Nv.Pend.fields{_, _}, _}:
      (Unit{}, K.le.of_zero(m))
    case Nil{}:
      (Unit{}, K.le.of_zero(m))

def prj.code(ds: Pends(), +c: Cd.Code, -xs: N.Keys(), +m: Nat, +q: S.Quans(xs), g: Fit(c, xs, m)) -> Fit(Nv.Prj.code(ds, c), xs, m):
  match ds:
    case Con{Nv.Pend.arg{_}, _}:
      expect(False{}, Cd.Atom.loc{3n}, Cd.Code.cut{[Nv.Atom.e(), Cd.Atom.loc{4n}, Nv.Atom.all()], c}, xs, m, q, Unit{}, g)
    case Con{Nv.Pend.two{_}, _}:
      flagged(False{}, 7n, Cd.Code.con{Cd.Atom.loc{5n}, Cd.Atom.loc{8n}, Cd.Code.cut{[Nv.Atom.e(), Cd.Atom.loc{9n}, Nv.Atom.all()], c}}, xs, m, q, g)
    case Con{Nv.Pend.fields{1n+_, _}, _}:
      g
    case Con{Nv.Pend.fields{0n, _}, _}:
      (Unit{}, K.le.of_zero(m))
    case Con{Nv.Pend.field{_}, _}:
      (Unit{}, K.le.of_zero(m))
    case Nil{}:
      (Unit{}, K.le.of_zero(m))

# Matches
# -------

def atoms.from(n: Nat, +i: Nat, +as: List<&2, Cd.Atom>, -xs: N.Keys(), h: Atoms.only(as, xs)) -> Atoms.only(Nv.Atoms.from(n, i, as), xs):
  match n:
    case 0n:
      h
    case 1n+np:
      atoms.from(np, 1n+i, Cd.Atom.loc{i} <> as, xs, Tuple{Unit{}, h})

def case.code(+me: Me(), o: Nv.Ops, +s: Mask(), +s2: Mask(), +ds: Pends(), +c: Cd.Code, -xs: N.Keys(), -m: Nat, +q: S.Quans(xs), h: Gives(o, xs), g: Fit(c, xs, m)) -> Fit(Nv.Mat.case.code(me, o, s, s2, ds, c), xs, m):
  match o:
    case Nv.Ops{+ops1, +p, +n}:
      (i, j) = h
      run.ops(ops1, Nv.Code.trim(me, s, s2, Nv.Atom.e(), n, ds, p, c), xs, m, q, i, trim(me, s, s2, Nv.Atom.e(), n, ds, p, c, xs, m, q, Unit{}, j, g))

def fit.le(+c: Cd.Code, -xs: N.Keys(), +m: Nat, +m2: Nat, h: Fit(c, xs, m), g: {Nat.is_le(m, m2) == True{} : Bool}) -> Fit(c, xs, m2):
  (x, y) = h
  (x, K.le.trans(F.Code.funs(c), m, m2, y, g))

# a test of the level n, and the two codes after it
def mat.fit(-n: Nat, +k: N.Key(), +c: Cd.Code, +d: Cd.Code, -xs: N.Keys(), +m1: Nat, +m2: Nat, hk: N.In(xs, k), h: Fit(c, xs, m1), g: Fit(d, xs, m2)) -> Fit(Cd.Code.mat{Cd.Atom.loc{n}, k, c, d}, xs, Nat.add(m1, m2)):
  (c1, c2) = h
  (d1, d2) = g
  ((hk, (c1, d1)), L.le.both(F.Code.funs(c), m1, F.Code.funs(d), m2, c2, d2))

def case.fit(-n: Nat, +k: N.Key(), -r: Nat, +c: Cd.Code, +d: Cd.Code, -xs: N.Keys(), +m1: Nat, +m2: Nat, hk: N.In(xs, k), hf: S.Arm.only(k, xs), h: Fit(c, xs, m1), g: Fit(d, xs, m2)) -> Fit(Cd.Code.case{Cd.Atom.loc{n}, k, r, c, d}, xs, Nat.add(m1, m2)):
  (c1, c2) = h
  (d1, d2) = g
  ((hk, (hf, (c1, d1))), L.le.both(F.Code.funs(c), m1, F.Code.funs(d), m2, c2, d2))

def mat.code(+me: Me(), o: Nv.Mode, +k: N.Key(), +ds: Pends(), +sh: Mask(), +ch: Cd.Code, +sm: Mask(), +cm: Cd.Code, -xs: N.Keys(), +m1: Nat, +m2: Nat, +q: S.Quans(xs), hk: N.In(xs, k), hf: S.Arm.only(k, xs), h: Fit(ch, xs, m1), g: Fit(cm, xs, m2)) ->
  Fit(Nv.Mat.code(me, o, k, ds, sh, ch, sm, cm), xs, Nat.add(m1, m2)):
  match o:
    case Nv.Mode.one{}:
      +o1 = {Nv.Mode.one{} : Nv.Mode}
      +c = Nv.Code.trim(me, sh, sm, Nv.Atom.e(), 7n, Nv.Mat.hit(o1, ds), Cd.Atom.loc{6n}, ch)
      +d = Nv.Code.trim(me, sm, sh, Nv.Atom.e(), 7n, Nv.Mat.miss(o1, ds), Nv.Atom.p(), cm)
      expect(False{}, Cd.Atom.loc{3n}, Cd.Code.open{Cd.Atom.loc{4n}, Cd.Code.mat{Cd.Atom.loc{5n}, k, c, d}}, xs, Nat.add(m1, m2), q, Unit{}, mat.fit(5n, k, c, d, xs, m1, m2, hk,
        trim(me, sh, sm, Nv.Atom.e(), 7n, Nv.Mat.hit(o1, ds), Cd.Atom.loc{6n}, ch, xs, m1, q, Unit{}, Unit{}, h), trim(me, sm, sh, Nv.Atom.e(), 7n, Nv.Mat.miss(o1, ds), Nv.Atom.p(), cm, xs, m2, q, Unit{}, Unit{}, g)))
    case Nv.Mode.two{}:
      +o1 = {Nv.Mode.two{} : Nv.Mode}
      +c = Nv.Code.trim(me, sh, sm, Nv.Atom.e(), 9n, Nv.Mat.hit(o1, ds), Cd.Atom.loc{8n}, ch)
      +d = Nv.Code.trim(me, sm, sh, Nv.Atom.e(), 11n, Nv.Mat.miss(o1, ds), Cd.Atom.loc{10n}, cm)
      +e = {Cd.Code.con{Nv.Atom.flag(False{}), Cd.Atom.loc{9n}, d} : Cd.Code}
      +f = {Cd.Code.con{Cd.Atom.loc{5n}, Cd.Atom.loc{8n}, e} : Cd.Code}
      flagged(False{}, 7n, Cd.Code.mat{Cd.Atom.loc{5n}, k, c, f}, xs, Nat.add(m1, m2), q, mat.fit(5n, k, c, f, xs, m1, m2, hk, trim(me, sh, sm, Nv.Atom.e(), 9n, Nv.Mat.hit(o1, ds), Cd.Atom.loc{8n}, ch, xs, m1, q, Unit{}, Unit{}, h),
        flagged(False{}, 9n, d, xs, m2, q, trim(me, sm, sh, Nv.Atom.e(), 11n, Nv.Mat.miss(o1, ds), Cd.Atom.loc{10n}, cm, xs, m2, q, Unit{}, Unit{}, g))))
    case Nv.Mode.case{+n}:
      +o1 = {Nv.Mode.case{n} : Nv.Mode}
      +os = Nv.Ops.rebuild(Nv.Atoms.from(n, 5n, Nil{}), Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{})
      +c = Nv.Mat.case.code(me, os, sh, sm, Nv.Mat.hit(o1, ds), ch)
      +d = Nv.Code.trim(me, sm, sh, Nv.Atom.e(), 5n, Nv.Mat.miss(o1, ds), Nv.Atom.p(), cm)
      case.fit(3n, k, n, c, d, xs, m1, m2, hk, hf, case.code(me, os, sh, sm, Nv.Mat.hit(o1, ds), ch, xs, m1, q, rebuild(Nv.Atoms.from(n, 5n, Nil{}), Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{}, xs, atoms.from(n, 5n, Nil{}, xs, Unit{}), Unit{}, Unit{}), h),
        trim(me, sm, sh, Nv.Atom.e(), 5n, Nv.Mat.miss(o1, ds), Nv.Atom.p(), cm, xs, m2, q, Unit{}, Unit{}, g))
    case Nv.Mode.unit{}:
      +c = Nv.Code.enter(Nv.Mat.hit(Nv.Mode.unit{}, ds), me, Nv.Atom.e(), Nv.Atom.p(), ch)
      fit.le(c, xs, m1, Nat.add(m1, m2), enter(Nv.Mat.hit(Nv.Mode.unit{}, ds), me, Nv.Atom.e(), Nv.Atom.p(), ch, xs, m1, Unit{}, Unit{}, h), K.le.add(m1, m2))
    case Nv.Mode.none{}:
      (Unit{}, K.le.of_zero(Nat.add(m1, m2)))

# Applications
# ------------

def arg.enter(+me: Me(), o: Nv.Ops, +dead: Bool, +s: Mask(), +v: Mask(), +x: Cd.Atom, +ds: Pends(), +c: Cd.Code, -xs: N.Keys(), -m: Nat, +q: S.Quans(xs), h: Gives(o, xs), hx: F.Atom.only(x, xs), g: Fit(c, xs, m)) ->
  Fit(Nv.Call.arg.enter(me, o, dead, s, v, x, ds, c), xs, m):
  match o:
    case Nv.Ops{+ops1, +p, +n}:
      (i, j) = h
      +t = Nv.Code.trim(me, s, v, Nv.Atom.e(), 2n+n, ds, Cd.Atom.loc{1n+n}, c)
      run.ops(ops1, Cd.Code.con{x, p, Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, t}}, xs, m, q, i,
        con.fit(x, p, Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, t}, xs, m, hx, j, flagged(dead, n, t, xs, m, q, trim(me, s, v, Nv.Atom.e(), 2n+n, ds, Cd.Atom.loc{1n+n}, c, xs, m, q, Unit{}, Unit{}, g))))

def arg.found(+me: Me(), o: Nv.Ops, +dead: Bool, +s: Mask(), +v: Mask(), +t: Bool, +ds: Pends(), +c: Cd.Code, -xs: N.Keys(), -m: Nat, +q: S.Quans(xs), h: Gives(o, xs), g: Fit(c, xs, m)) -> Fit(Nv.Call.arg.found(me, o, dead, s, v, t, ds, c), xs, m):
  match o:
    case Nv.Ops{+ops1, +x, +n}:
      (i, j) = h
      arg.enter(me, Nv.Pend.args.ops(ds, Nv.Atom.p(), n, ops1), dead, s, v, x, Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)}, c, xs, m, q, args.ops(ds, Nv.Atom.p(), n, ops1, xs, q, Unit{}, i), j, g)

def arg.code(+me: Me(), v: Maybe<&2, Nat>, +dead: Bool, +s: Mask(), +t: Bool, +ds: Pends(), +c: Cd.Code, -xs: N.Keys(), -m: Nat, +q: S.Quans(xs), g: Fit(c, xs, m)) -> Fit(Nv.Call.arg.code(me, v, dead, s, t, ds, c), xs, m):
  match v:
    case Some{+i}:
      arg.found(me, Nv.Ops.entry(Nv.Mask.rank(s, i), Nv.Atom.e(), 3n, Nil{}), dead, s, Nv.Mask.one(i), t, ds, c, xs, m, q, entry(Nv.Mask.rank(s, i), Nv.Atom.e(), 3n, Nil{}, xs, Unit{}, Unit{}), g)
    case None{}:
      arg.found(me, Nv.Ops{Nil{}, Cd.Atom.bad{}, 3n}, dead, s, Nil{}, t, ds, c, xs, m, q, (Unit{}, Unit{}), g)

def spine.call(ds: Mask(), +l: Cd.Atom, +n: Nat, +k: N.Key(), +as: List<&2, Cd.Atom>, -xs: N.Keys(), +q: S.Quans(xs), hl: F.Atom.only(l, xs), h: Atoms.only(as, xs)) -> Fit(Nv.Spine.call(ds, l, n, k, as), xs, 0n):
  match ds:
    case Nil{}:
      (ands.i(as, xs, Unit, h, Unit{}), {==})
    case Con{+d, +rest}:
      +as2 = {Con{Nv.Atom.flag(d), Con{Cd.Atom.loc{n}, as}} : List<&2, Cd.Atom>}
      opened(l, Nv.Spine.call(rest, Cd.Atom.loc{1n+n}, 2n+n, k, as2), xs, 0n, hl, spine.call(rest, Cd.Atom.loc{1n+n}, 2n+n, k, as2, xs, q, Unit{}, (flag(d, xs, q), (Unit{}, h))))
