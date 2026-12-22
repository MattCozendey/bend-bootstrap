# Drive: a value has as few words in Flow as in K
# ===============================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../shared/wasm/kit.bend as Q
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_spec.bend as S
import ./val_kit.bend as K
import ./val_fields.bend as F
import ./val_den.bend as V
import ./val_norm.bend as M

# Inequalities
# ------------

def Le(-a: Nat, -b: Nat) -> Data:
  R.True(Nat.is_le(a, b))

def le.sum(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h: Le(a, c), g: Le(b, d)) -> Le(Nat.add(a, b), Nat.add(c, d)):
  match a c:
    case 0n _:
      Q.le.trans(b, d, Nat.add(c, d), g, F.le.right(c, d))
    case 1n+p 0n:
      K.ff(Le(1n+Nat.add(p, b), d), h)
    case 1n+p 1n+q:
      le.sum(p, b, q, d, h, g)

# a Nat
# -----

def nat.size(n: Nat) -> {Sp.Val.words(D.K.nat(n), False{}) == 2n+Nat.double(Nat.double(n)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(Sp.Val.words(D.K.nat(p), False{}), 0n), Sp.Val.words(D.K.nat(p), False{}), Q.add.zero(Sp.Val.words(D.K.nat(p), False{}))) :
        {4n+_ == 6n+Nat.double(Nat.double(p)) : Nat}
      %Equal.sym(Nat, Sp.Val.words(D.K.nat(p), False{}), 2n+Nat.double(Nat.double(p)), nat.size(p)) : {4n+_ == 6n+Nat.double(Nat.double(p)) : Nat}
      {==}

def twice(n: Nat) -> {Nat.double(n) == Nat.add(n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), Q.add.succ(p, p)) : {2n+Nat.double(p) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, m => 2n+m, Nat.double(p), Nat.add(p, p), twice(p))

def four(+n: Nat) -> {Nat.mul(4n, n) == Nat.double(Nat.double(n)) : Nat}:
  %Equal.sym(Nat, Nat.add(n, 0n), n, Q.add.zero(n)) : {Nat.add(n, Nat.add(n, Nat.add(n, _))) == Nat.double(Nat.double(n)) : Nat}
  %Equal.sym(Nat, Nat.double(Nat.double(n)), Nat.add(Nat.double(n), Nat.double(n)), twice(Nat.double(n))) : {Nat.add(n, Nat.add(n, Nat.add(n, n))) == _ : Nat}
  %Equal.sym(Nat, Nat.double(n), Nat.add(n, n), twice(n)) : {Nat.add(n, Nat.add(n, Nat.add(n, n))) == Nat.add(_, _) : Nat}
  Equal.sym(Nat, Nat.add(Nat.add(n, n), Nat.add(n, n)), Nat.add(n, Nat.add(n, Nat.add(n, n))), Q.add.assoc(n, n, Nat.add(n, n)))

def double.le(n: Nat) -> Le(n, Nat.double(n)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Q.le.succ(p, Nat.double(p), double.le(p))

def S.num.words(n):
  %Equal.sym(Nat, Sp.Val.words(D.K.nat(n), False{}), 2n+Nat.double(Nat.double(n)), nat.size(n)) : Le(Nat.mul(4n, n), _)
  %Equal.sym(Nat, Nat.mul(4n, n), Nat.double(Nat.double(n)), four(n)) : Le(_, 2n+Nat.double(Nat.double(n)))
  +m = Nat.double(Nat.double(n))
  Q.le.succ(m, 1n+m, Q.le.succ(m, m, Q.le.refl(m)))

# the units of a Nat are few
def nat.le(+n: Nat) -> Le(n, Sp.Val.words(D.K.nat(n), False{})):
  %Equal.sym(Nat, Sp.Val.words(D.K.nat(n), False{}), 2n+Nat.double(Nat.double(n)), nat.size(n)) : Le(n, _)
  +m = Nat.double(Nat.double(n))
  Q.le.succ(n, 1n+m, Q.le.succ(n, m, Q.le.trans(n, Nat.double(n), m, double.le(n), double.le(Nat.double(n)))))

# Cells
# -----

# the words r of n values, and of the cell that holds them
def held.le(n: Nat, +r: Nat, m: Nat, h: Le(Nat.add(n, r), m)) -> Le(Fs.Held.words(n, r), Sp.Cell.words(m)):
  match n m:
    case 0n +m0:
      Q.le.of_zero(Sp.Cell.words(m0))
    case 1n+(+p) 0n:
      K.ff(Le(2n+Nat.add(p, r), 0n), h)
    case 1n+_ 1n+_:
      h

def is_nil(z: Cd.Val) -> Bool:
  match z:
    case Cd.Val.nil{}:
      True{}
    case _:
      False{}

# a list in K whose tail is not empty
def tail.words(z: Cd.Val, +m: Nat, +s: Nat, e: {is_nil(z) == False{} : Bool}) -> {Sp.List.words(z, m, s) == 2n+Nat.add(m, s) : Nat}:
  match z:
    case Cd.Val.nil{}:
      K.ft({m == 2n+Nat.add(m, s) : Nat}, e)
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

# an entry of an environment of K
def entry.le(y: Cd.Val, +n: Nat, +r: Nat, +s: Nat, h: Le(n, Sp.Val.words(y, False{})), g: Le(r, s)) -> Le(Nat.add(n, r), Sp.Entry.words(y, Sp.Val.words(y, False{}), s)):
  match y:
    case Cd.Val.nil{}:
      %Equal.sym(Nat, n, 0n, Q.le.zero(n, h)) : Le(Nat.add(_, r), s)
      g
    case Cd.Val.lab{+k}:
      Q.le.succ(Nat.add(n, r), Nat.add(Sp.Val.words(Cd.Val.lab{k}, False{}), s), le.sum(n, r, Sp.Val.words(Cd.Val.lab{k}, False{}), s, h, g))
    case Cd.Val.rfl{}:
      Q.le.succ(Nat.add(n, r), Nat.add(Sp.Val.words(Cd.Val.rfl{}, False{}), s), le.sum(n, r, Sp.Val.words(Cd.Val.rfl{}, False{}), s, h, g))
    case Cd.Val.opq{}:
      Q.le.succ(Nat.add(n, r), Nat.add(Sp.Val.words(Cd.Val.opq{}, False{}), s), le.sum(n, r, Sp.Val.words(Cd.Val.opq{}, False{}), s, h, g))
    case Cd.Val.tup{+q, +a, +b}:
      Q.le.succ(Nat.add(n, r), Nat.add(Sp.Val.words(Cd.Val.tup{q, a, b}, False{}), s), le.sum(n, r, Sp.Val.words(Cd.Val.tup{q, a, b}, False{}), s, h, g))
    case Cd.Val.fun{+d, +f, +vs}:
      Q.le.succ(Nat.add(n, r), Nat.add(Sp.Val.words(Cd.Val.fun{d, f, vs}, False{}), s), le.sum(n, r, Sp.Val.words(Cd.Val.fun{d, f, vs}, False{}), s, h, g))
    case Cd.Val.exp{+f, +vs}:
      Q.le.succ(Nat.add(n, r), Nat.add(Sp.Val.words(Cd.Val.exp{f, vs}, False{}), s), le.sum(n, r, Sp.Val.words(Cd.Val.exp{f, vs}, False{}), s, h, g))
    case Cd.Val.pap{+k, +d, +vs}:
      Q.le.succ(Nat.add(n, r), Nat.add(Sp.Val.words(Cd.Val.pap{k, d, vs}, False{}), s), le.sum(n, r, Sp.Val.words(Cd.Val.pap{k, d, vs}, False{}), s, h, g))
    case Cd.Val.con{+a, +b}:
      Q.le.succ(Nat.add(n, r), Nat.add(Sp.Val.words(Cd.Val.con{a, b}, False{}), s), le.sum(n, r, Sp.Val.words(Cd.Val.con{a, b}, False{}), s, h, g))

# only nil{} stands for nil{}
def nil.not(b: Fl.Val, +E: D.Env, -y: Cd.Val, h: S.Is(E, b, y), e: {Fl.Val.is_nil(b) == False{} : Bool}) -> {is_nil(y) == False{} : Bool}:
  match b:
    case Fl.Val.nil{}:
      K.ft({is_nil(y) == False{} : Bool}, e)
    case Fl.Val.lab{+k}:
      K.is.use(Cd.Val.lab{k}, z => {is_nil(z) == False{} : Bool}, y, h, {==})
    case Fl.Val.rfl{}:
      K.is.use(Cd.Val.rfl{}, z => {is_nil(z) == False{} : Bool}, y, h, {==})
    case Fl.Val.opq{}:
      K.is.use(Cd.Val.opq{}, z => {is_nil(z) == False{} : Bool}, y, h, {==})
    case Fl.Val.tup{+q, +a, +b}:
      K.pair.use(q, D.Val.den(E, a), D.Val.den(E, b), z => {is_nil(z) == False{} : Bool}, y, h, y => z => i => j => t => {==})
    case Fl.Val.ctor{+k, +vs}:
      K.ctor.use(k, D.Val.den(E, vs), z => {is_nil(z) == False{} : Bool}, y, h, ys => i => t => {==})
    case Fl.Val.nat{0n}:
      K.is.use(D.K.nat(0n), z => {is_nil(z) == False{} : Bool}, y, h, {==})
    case Fl.Val.nat{1n+(+n)}:
      K.is.use(D.K.nat(1n+n), z => {is_nil(z) == False{} : Bool}, y, h, {==})
    case Fl.Val.u32{U32{+w}}:
      K.is.use(D.K.u32(U32{w}), z => {is_nil(z) == False{} : Bool}, y, h, {==})
    case Fl.Val.word{0n, WNil{}}:
      K.is.use(D.K.word(0n, WNil{}), z => {is_nil(z) == False{} : Bool}, y, h, {==})
    case Fl.Val.word{1n+(+n), WCon{+b, +w}}:
      K.is.use(D.K.word(1n+n, WCon{b, w}), z => {is_nil(z) == False{} : Bool}, y, h, {==})
    case Fl.Val.odd{_}:
      K.no.use({is_nil(y) == False{} : Bool}, y, h)
    case Fl.Val.fun{+f, +vs}:
      V.fun.parts(E, f, vs, z => {is_nil(z) == False{} : Bool}, y, h, ys => a => d => c => xs => z => {==}, ys => a => k => e => xs => z => {==})
    case Fl.Val.exp{+f, +vs}:
      V.exp.parts(E, f, vs, z => {is_nil(z) == False{} : Bool}, y, h, ys => a => c => xs => z => {==})
    case Fl.Val.con{+a, +b}:
      K.con.use(D.Val.den(E, a), D.Val.den(E, b), z => {is_nil(z) == False{} : Bool}, y, h, y => z => i => j => {==})

# a list as one value
def list.le(+b: Fl.Val, +E: D.Env, +z: Cd.Val, +j: S.Is(E, b, z), +n: Nat, +m: Nat, +r: Nat, +s: Nat, h: Le(n, m), g: Le(r, s)) -> Le(Fs.List.words(b, n, r), Sp.List.words(z, m, s)):
  match b:
    case Fl.Val.nil{}:
      K.is.use(Cd.Val.nil{}, z => Le(n, Sp.List.words(z, m, s)), z, j, h)
    case Fl.Val.lab{_}:
      %Equal.sym(Nat, Sp.List.words(z, m, s), 2n+Nat.add(m, s), tail.words(z, m, s, nil.not(b, E, z, j, {==}))) : Le(2n+Nat.add(n, r), _)
      le.sum(n, r, m, s, h, g)
    case Fl.Val.rfl{}:
      %Equal.sym(Nat, Sp.List.words(z, m, s), 2n+Nat.add(m, s), tail.words(z, m, s, nil.not(b, E, z, j, {==}))) : Le(2n+Nat.add(n, r), _)
      le.sum(n, r, m, s, h, g)
    case Fl.Val.opq{}:
      %Equal.sym(Nat, Sp.List.words(z, m, s), 2n+Nat.add(m, s), tail.words(z, m, s, nil.not(b, E, z, j, {==}))) : Le(2n+Nat.add(n, r), _)
      le.sum(n, r, m, s, h, g)
    case Fl.Val.tup{_, _, _}:
      %Equal.sym(Nat, Sp.List.words(z, m, s), 2n+Nat.add(m, s), tail.words(z, m, s, nil.not(b, E, z, j, {==}))) : Le(2n+Nat.add(n, r), _)
      le.sum(n, r, m, s, h, g)
    case Fl.Val.ctor{_, _}:
      %Equal.sym(Nat, Sp.List.words(z, m, s), 2n+Nat.add(m, s), tail.words(z, m, s, nil.not(b, E, z, j, {==}))) : Le(2n+Nat.add(n, r), _)
      le.sum(n, r, m, s, h, g)
    case Fl.Val.nat{_}:
      %Equal.sym(Nat, Sp.List.words(z, m, s), 2n+Nat.add(m, s), tail.words(z, m, s, nil.not(b, E, z, j, {==}))) : Le(2n+Nat.add(n, r), _)
      le.sum(n, r, m, s, h, g)
    case Fl.Val.u32{_}:
      %Equal.sym(Nat, Sp.List.words(z, m, s), 2n+Nat.add(m, s), tail.words(z, m, s, nil.not(b, E, z, j, {==}))) : Le(2n+Nat.add(n, r), _)
      le.sum(n, r, m, s, h, g)
    case Fl.Val.word{_, _}:
      %Equal.sym(Nat, Sp.List.words(z, m, s), 2n+Nat.add(m, s), tail.words(z, m, s, nil.not(b, E, z, j, {==}))) : Le(2n+Nat.add(n, r), _)
      le.sum(n, r, m, s, h, g)
    case Fl.Val.odd{_}:
      %Equal.sym(Nat, Sp.List.words(z, m, s), 2n+Nat.add(m, s), tail.words(z, m, s, nil.not(b, E, z, j, {==}))) : Le(2n+Nat.add(n, r), _)
      le.sum(n, r, m, s, h, g)
    case Fl.Val.fun{_, _}:
      %Equal.sym(Nat, Sp.List.words(z, m, s), 2n+Nat.add(m, s), tail.words(z, m, s, nil.not(b, E, z, j, {==}))) : Le(2n+Nat.add(n, r), _)
      le.sum(n, r, m, s, h, g)
    case Fl.Val.exp{_, _}:
      %Equal.sym(Nat, Sp.List.words(z, m, s), 2n+Nat.add(m, s), tail.words(z, m, s, nil.not(b, E, z, j, {==}))) : Le(2n+Nat.add(n, r), _)
      le.sum(n, r, m, s, h, g)
    case Fl.Val.con{_, _}:
      %Equal.sym(Nat, Sp.List.words(z, m, s), 2n+Nat.add(m, s), tail.words(z, m, s, nil.not(b, E, z, j, {==}))) : Le(2n+Nat.add(n, r), _)
      le.sum(n, r, m, s, h, g)

# the fields ys in a cell, and as pairs in K
def row.size(ys: Cd.Val, +t: R.True(Ks.Val.are_terms(ys))) -> Le(D.Held.size(ys), Sp.Val.words(D.K.row(ys), False{})):
  match ys:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{+y, +z}:
      +k = Sp.Val.words(y, False{})
      +l = D.Held.size(z)
      +m = Sp.Val.words(D.K.row(z), False{})
      Q.le.succ(Nat.add(k, l), Nat.add(k, m), Q.le.mono(k, l, m, row.size(z, K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(z), t))))
    case Cd.Val.lab{+k}:
      K.ff(Le(D.Held.size(Cd.Val.lab{k}), 0n), t)
    case Cd.Val.rfl{}:
      K.ff(Le(D.Held.size(Cd.Val.rfl{}), 0n), t)
    case Cd.Val.opq{}:
      K.ff(Le(D.Held.size(Cd.Val.opq{}), 0n), t)
    case Cd.Val.tup{+q, +a, +b}:
      K.ff(Le(D.Held.size(Cd.Val.tup{q, a, b}), 0n), t)
    case Cd.Val.fun{+d, +f, +vs}:
      K.ff(Le(D.Held.size(Cd.Val.fun{d, f, vs}), 0n), t)
    case Cd.Val.exp{+f, +vs}:
      K.ff(Le(D.Held.size(Cd.Val.exp{f, vs}), 0n), t)
    case Cd.Val.pap{+k, +d, +vs}:
      K.ff(Le(D.Held.size(Cd.Val.pap{k, d, vs}), 0n), t)

# Values
# ------

# v has as few words as x: as one value, as a list of values, and in a cell
def Small(-v: Fl.Val, -x: Cd.Val) -> Data:
  R.P3(Le(Fs.Val.words(v, False{}), Sp.Val.words(x, False{})), Le(Fs.Val.words(v, True{}), Sp.Val.words(x, True{})),
    Le(Nat.add(Fl.Val.length(v), Fs.Val.words(v, True{})), D.Held.size(x)))

def small.one(-v: Fl.Val, -x: Cd.Val, p: Small(v, x)) -> Le(Fs.Val.words(v, False{}), Sp.Val.words(x, False{})):
  (a, _, _) = p
  a

def small.list(-v: Fl.Val, -x: Cd.Val, p: Small(v, x)) -> Le(Fs.Val.words(v, True{}), Sp.Val.words(x, True{})):
  (_, b, _) = p
  b

def small.cell(-v: Fl.Val, -x: Cd.Val, p: Small(v, x)) -> Le(Nat.add(Fl.Val.length(v), Fs.Val.words(v, True{})), D.Held.size(x)):
  (_, _, c) = p
  c

def thrice(-A: Data, +p: A) -> R.P3(A, A, A):
  (p, p, p)

# v has no words
def small.none(+x: Cd.Val) -> R.P3(Le(0n, Sp.Val.words(x, False{})), Le(0n, Sp.Val.words(x, True{})), Le(0n, D.Held.size(x))):
  (Q.le.of_zero(Sp.Val.words(x, False{})), Q.le.of_zero(Sp.Val.words(x, True{})), Q.le.of_zero(D.Held.size(x)))

def nat.words.le(fits: Bool, +n: Nat) -> Le(Fs.Nat.words(fits, n), n):
  match fits:
    case True{}:
      Q.le.of_zero(n)
    case False{}:
      Q.le.refl(n)

def nat.small(n: Nat) -> Small(Fl.Val.nat{n}, D.K.nat(n)):
  match n:
    case 0n:
      ({==}, {==}, {==})
    case 1n+(+p):
      +w = Fs.Nat.words(Nt.Nat.fits(1n+p), 1n+p)
      thrice(Le(w, Sp.Val.words(D.K.nat(1n+p), False{})), Q.le.trans(w, 1n+p, Sp.Val.words(D.K.nat(1n+p), False{}), nat.words.le(Nt.Nat.fits(1n+p), 1n+p), nat.le(1n+p)))

# the cell of a function or a thunk with the values vs, which are ys
def cell.le(+vs: Fl.Val, +ys: Cd.Val, +x: Cd.Val, p: Small(vs, ys), r: K.Room(ys, x)) -> Le(Fs.Held.words(Fl.Val.length(vs), Fs.Val.words(vs, True{})), Sp.Val.words(x, False{})):
  +n = Fl.Val.length(vs)
  +w = Fs.Val.words(vs, True{})
  Q.le.trans(Fs.Held.words(n, w), Sp.Cell.words(D.Held.size(ys)), Sp.Val.words(x, False{}), held.le(n, w, D.Held.size(ys), small.cell(vs, ys, p)), r)

# a constructor with the fields vs, which are ys
def fields.le(+vs: Fl.Val, +ys: Cd.Val, p: Small(vs, ys), t: R.True(Ks.Val.are_terms(ys))) -> Le(Nat.add(Fl.Val.length(vs), Fs.Val.words(vs, True{})), 2n+Sp.Val.words(D.K.row(ys), False{})):
  +n = Nat.add(Fl.Val.length(vs), Fs.Val.words(vs, True{}))
  +m = Sp.Val.words(D.K.row(ys), False{})
  Q.le.succ(n, 1n+m, Q.le.succ(n, m, Q.le.trans(n, D.Held.size(ys), m, small.cell(vs, ys, p), row.size(ys, t))))

# a list: its first value is y, the others are z
def con.small(+a: Fl.Val, +b: Fl.Val, +E: D.Env, +y: Cd.Val, +z: Cd.Val, +j: S.Is(E, b, z), +p: Small(a, y), +q: Small(b, z)) -> Small(Fl.Val.con{a, b}, Cd.Val.con{y, z}):
  +n = Fs.Val.words(a, False{})
  +m = Sp.Val.words(y, False{})
  +l = Fl.Val.length(b)
  +r = Fs.Val.words(b, True{})
  +h = {small.one(a, y, p) : Le(n, m)}
  (list.le(b, E, z, j, n, m, Fs.Val.words(b, False{}), Sp.Val.words(z, False{}), h, small.one(b, z, q)), entry.le(y, n, r, Sp.Val.words(z, True{}), h, small.list(b, z, q)),
    (%Equal.sym(Nat, Nat.add(l, Nat.add(n, r)), Nat.add(n, Nat.add(l, r)), Q.add.swap(n, l, r)) : Le(_, Nat.add(m, D.Held.size(z))); le.sum(n, Nat.add(l, r), m, D.Held.size(z), h, small.cell(b, z, q))))

def small(+v: Fl.Val, +E: D.Env, +x: Cd.Val, +h: S.Is(E, v, x)) -> Small(v, x):
  match v:
    case Fl.Val.lab{_}:
      small.none(x)
    case Fl.Val.rfl{}:
      small.none(x)
    case Fl.Val.opq{}:
      small.none(x)
    case Fl.Val.u32{_}:
      small.none(x)
    case Fl.Val.word{_, _}:
      small.none(x)
    case Fl.Val.nil{}:
      small.none(x)
    case Fl.Val.odd{_}:
      small.none(x)
    case Fl.Val.nat{+n}:
      K.is.use(D.K.nat(n), z => Small(Fl.Val.nat{n}, z), x, h, nat.small(n))
    case Fl.Val.tup{+q, +a, +b}:
      K.pair.use(q, D.Val.den(E, a), D.Val.den(E, b), z => Small(Fl.Val.tup{q, a, b}, z), x, h, +y => +z => i => j => t =>
        thrice(Le(Nat.add(Fs.Val.words(a, False{}), Fs.Val.words(b, False{})), Nat.add(Sp.Val.words(y, False{}), Sp.Val.words(z, False{}))),
          le.sum(Fs.Val.words(a, False{}), Fs.Val.words(b, False{}), Sp.Val.words(y, False{}), Sp.Val.words(z, False{}), small.one(a, y, small(a, E, y, i)), small.one(b, z, small(b, E, z, j)))))
    case Fl.Val.ctor{+k, +vs}:
      K.ctor.use(k, D.Val.den(E, vs), z => Small(Fl.Val.ctor{k, vs}, z), x, h, +ys => i => +t =>
        thrice(Le(Nat.add(Fl.Val.length(vs), Fs.Val.words(vs, True{})), 2n+Sp.Val.words(D.K.row(ys), False{})),
          fields.le(vs, ys, small(vs, E, ys, i), t)))
    case Fl.Val.fun{+f, +vs}:
      V.fun.parts(E, f, vs, z => Small(Fl.Val.fun{f, vs}, z), x, h,
        +ys => i => +d => +c => +xs => r => thrice(Le(Fs.Held.words(Fl.Val.length(vs), Fs.Val.words(vs, True{})), Sp.Val.words(Cd.Val.fun{d, c, xs}, False{})), cell.le(vs, ys, Cd.Val.fun{d, c, xs}, small(vs, E, ys, i), r)),
        +ys => i => +k => +e => +xs => r => thrice(Le(Fs.Held.words(Fl.Val.length(vs), Fs.Val.words(vs, True{})), Sp.Val.words(Cd.Val.pap{k, e, xs}, False{})), cell.le(vs, ys, Cd.Val.pap{k, e, xs}, small(vs, E, ys, i), r)))
    case Fl.Val.exp{+f, +vs}:
      V.exp.parts(E, f, vs, z => Small(Fl.Val.exp{f, vs}, z), x, h,
        +ys => i => +c => +xs => r => thrice(Le(Fs.Held.words(Fl.Val.length(vs), Fs.Val.words(vs, True{})), Sp.Val.words(Cd.Val.exp{c, xs}, False{})), cell.le(vs, ys, Cd.Val.exp{c, xs}, small(vs, E, ys, i), r)))
    case Fl.Val.con{+a, +b}:
      K.con.use(D.Val.den(E, a), D.Val.den(E, b), z => Small(Fl.Val.con{a, b}, z), x, h, +y => +z => i => +j => con.small(a, b, E, y, z, j, small(a, E, y, i), small(b, E, z, j)))

def S.val.words(E, v, x, h):
  small.one(v, x, small(v, E, x, h))

def S.vals.words(E, v, x, h):
  small.list(v, x, small(v, E, x, h))

# Frames
# ------

def Frames() -> Data:
  List<&2, Cd.Frame>

# the frames gs have the words of a frame of Flow with the values ys, on the frames fs
def FrameRoom(-ys: Cd.Val, -fs: Frames(), -gs: Frames()) -> Data:
  Le(2n+Nat.add(D.Held.size(ys), Sp.Frames.words(fs)), Sp.Frames.words(gs))

def frames.when(ok: Bool, -v: Unit -> Maybe<&2, Frames()>, -G: Type, -gs: Frames(), h: {D.Frame.when(ok, v) == Some{gs} : Maybe<&2, Frames()>}, f: @+a: R.True(ok) -> @+b: {v(Unit{}) == Some{gs} : Maybe<&2, Frames()>} -> G) -> G:
  match ok:
    case True{}:
      f({==}, h)
    case False{}:
      K.none.some(Frames(), G, gs, h)

def frames.holds(v: Maybe<&2, Frames()>, +ys: Cd.Val, +fs: Frames(), -gs: Frames(), h: {D.Holds.frames(v, ys, fs) == Some{gs} : Maybe<&2, Frames()>}) -> FrameRoom(ys, fs, gs):
  match v:
    case Some{+hs}:
      frames.when(Nat.is_le(2n+Nat.add(D.Held.size(ys), Sp.Frames.words(fs)), Sp.Frames.words(hs)), u => Some{hs}, FrameRoom(ys, fs, gs), gs, h,
        t => e => (%K.some.inj(Frames(), hs, gs, e) : FrameRoom(ys, fs, _); t))
    case None{}:
      K.none.some(Frames(), FrameRoom(ys, fs, gs), gs, h)

# a frame of Flow with the template t and the values vs, which are m in K, on the
# frames n
def frame.use(t: Maybe<&2, Dr.Tpl>, +kd: List<&2, Cd.Def>, +l: Bool, +vs: Fl.Val, m: Maybe<&2, Cd.Val>, n: Maybe<&2, Frames()>, -G: Type, -gs: Frames(), h: {D.Frame.den(t, kd, l, vs, m, n) == Some{gs} : Maybe<&2, Frames()>},
  f: @+ys: Cd.Val -> @+a: R.Is(m, ys) -> @+fs: Frames() -> @+b: {n == Some{fs} : Maybe<&2, Frames()>} -> @+c: FrameRoom(ys, fs, gs) -> G) -> G:
  match t m n:
    case Some{Dr.Tpl{Fl.Way.frame{}, +b, +t2, _}} Some{+ys} Some{+fs}:
      frames.when(Bool.and(D.Vals.fit(l, ys), D.Tab.fits(True{}, t2, Fl.Val.con{Fl.Val.nil{}, vs})),
        u => D.Holds.frames(D.Frame.den.body(b, kd, D.Tab.eval(kd, t2, Con{None{}, D.Rho.of(ys)}), fs), ys, fs), G, gs, h,
        a => e => f(ys, {==}, fs, {==}, frames.holds(D.Frame.den.body(b, kd, D.Tab.eval(kd, t2, Con{None{}, D.Rho.of(ys)}), fs), ys, fs, gs, e)))
    case Some{Dr.Tpl{Fl.Way.frame{}, _, _, _}} Some{_} None{}:
      K.none.some(Frames(), G, gs, h)
    case Some{Dr.Tpl{Fl.Way.frame{}, _, _, _}} None{} _:
      K.none.some(Frames(), G, gs, h)
    case Some{Dr.Tpl{Fl.Way.run{}, _, _, _}} _ _:
      K.none.some(Frames(), G, gs, h)
    case Some{Dr.Tpl{Fl.Way.exp{}, _, _, _}} _ _:
      K.none.some(Frames(), G, gs, h)
    case Some{Dr.Tpl{Fl.Way.fun{_}, _, _, _}} _ _:
      K.none.some(Frames(), G, gs, h)
    case None{} _ _:
      K.none.some(Frames(), G, gs, h)

def stack.le(fs: List<&2, Fl.Frame>, +E: D.Env, +kf: Frames(), h: {D.Stack.den(E, fs) == Some{kf} : Maybe<&2, Frames()>}) -> Le(Fs.Frames.words(fs), Sp.Frames.words(kf)):
  match fs:
    case Nil{}:
      Q.le.of_zero(Sp.Frames.words(kf))
    case Con{Fl.Frame{+f, +vs}, +rest}:
      frame.use(D.Spec.at(E, f), D.Env.defs(E), D.Fn.gets_lists(E, f), vs, D.Val.den(E, vs), D.Stack.den(E, rest), Le(Fs.Frames.words(Con{Fl.Frame{f, vs}, rest}), Sp.Frames.words(kf)), kf, h, +ys => i => +gs => j => c =>
        Q.le.trans(Fs.Frames.words(Con{Fl.Frame{f, vs}, rest}), 2n+Nat.add(D.Held.size(ys), Sp.Frames.words(gs)), Sp.Frames.words(kf),
          le.sum(Nat.add(Fl.Val.length(vs), Fs.Val.words(vs, True{})), Fs.Frames.words(rest), D.Held.size(ys), Sp.Frames.words(gs), small.cell(vs, ys, small(vs, E, ys, i)), stack.le(rest, E, gs, j)), c))

def S.stack.words(E, fs, kf, h):
  stack.le(fs, E, kf, h)
