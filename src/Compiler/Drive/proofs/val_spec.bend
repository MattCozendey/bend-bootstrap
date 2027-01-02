# Drive: what the operations of Flow do with values, seen from K
# ==============================================================
#
# x stands for the value v of Flow (den.bend, Val.den).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./den.bend as D
import ./rel.bend as R
import ../../../Shared/proofs/kit.bend as K1

def Is(-E: D.Env, -v: Fl.Val, -x: Cd.Val) -> Data:
  R.Is(D.Val.den(E, v), x)

# a constant is the same value as a value
law val.imm:
  for +E: D.Env
  for +v: Fl.Val
  for +x: Cd.Val
  for h: R.Is(D.Imm.den(D.Env.defs(E), v), x)
  Is(E, v, x)

law val.data:
  for +E: D.Env
  for +v: Fl.Val
  for +x: Cd.Val
  for h: Is(E, v, x)
  {Fl.Val.is_data(v) == Cd.Val.is_data(x) : Bool}

# a list stands for a list, and only a list does
law val.term:
  for +E: D.Env
  for +v: Fl.Val
  for +x: Cd.Val
  for h: Is(E, v, x)
  {Fl.Val.is_term(v) == Ks.Val.is_term(x) : Bool}

# the value of a term has no list inside
law val.clean:
  for +E: D.Env
  for +v: Fl.Val
  for +x: Cd.Val
  for h: Is(E, v, x)
  for t: K1.Yes(Ks.Val.is_term(x))
  K1.Yes(Ks.Val.is_clean(x))

def Two.is(t: Maybe<&2, Fl.Two>, -E: D.Env, -x: Cd.Val) -> Data:
  match t:
    case Some{Fl.Two{q, a, b}}:
      Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z => K1.P3(Is(E, a, y), Is(E, b, z), {x == Cd.Val.tup{q, y, z} : Cd.Val})>>
    case None{}:
      K1.No(R.K.is_pair(x))

law val.two:
  for +E: D.Env
  for +v: Fl.Val
  for +x: Cd.Val
  for h: Is(E, v, x)
  Two.is(Fl.Val.two(v), E, x)

# the name and the fields that v has say which constructor x is, and the other way
def View.is(w: Maybe<&2, Fl.View>, -E: D.Env, -x: Cd.Val) -> Data:
  match w:
    case Some{Fl.View{k, vs}}:
      Sigma<&2, &2, Cd.Val, xs => K1.P3(Is(E, vs, xs), K1.Yes(Ks.Val.are_terms(xs)), {x == D.K.ctor(k, xs) : Cd.Val})>
    case None{}:
      Unit

law val.view:
  for +E: D.Env
  for +v: Fl.Val
  for +x: Cd.Val
  for h: Is(E, v, x)
  View.is(Fl.Val.view(v), E, x)

law view.val:
  for +E: D.Env
  for +v: Fl.Val
  for +k: List<&2, Word(8n)>
  for +vs: Fl.Val
  for +xs: Cd.Val
  for h: {Fl.Val.view(v) == Some{Fl.View{k, vs}} : Maybe<&2, Fl.View>}
  for g: Is(E, vs, xs)
  for t: K1.Yes(Ks.Val.are_terms(xs))
  Is(E, v, D.K.ctor(k, xs))

def Norm.is(w: Maybe<&2, Fl.Val>, -E: D.Env, -x: Cd.Val) -> Data:
  match w:
    case Some{y}:
      R.Norm(y, E, x)
    case None{}:
      {R.K.view(x) == w : Maybe<&2, R.Ctor>}

law val.norm:
  for +E: D.Env
  for +v: Fl.Val
  for +x: Cd.Val
  for h: Is(E, v, x)
  Norm.is(Fl.Val.norm(v), E, x)

law val.pack:
  for +E: D.Env
  for +k: List<&2, Word(8n)>
  for +vs: Fl.Val
  for +xs: Cd.Val
  for h: Is(E, vs, xs)
  for t: K1.Yes(Ks.Val.are_terms(xs))
  Is(E, Fl.Val.pack(k, vs), D.K.ctor(k, xs))

# Numbers
# -------

law val.number:
  for +E: D.Env
  for +z: Nt.Number
  Is(E, Fl.Number.val(z), D.K.num(z))

law val.is_number:
  for +v: Fl.Val
  for +z: Nt.Number
  for h: {Fl.Val.number(v) == Some{z} : Maybe<&2, Nt.Number>}
  {v == Fl.Number.val(z) : Fl.Val}

# a value of K is at most one number
law num.one:
  for +y: Nt.Number
  for +z: Nt.Number
  for h: {D.K.num(y) == D.K.num(z) : Cd.Val}
  {y == z : Nt.Number}

law num.data:
  for +z: Nt.Number
  K1.Yes(Cd.Val.is_data(D.K.num(z)))

# a Nat takes four words of K for each unit, and more
law num.words:
  for +n: Nat
  K1.Yes(Nat.is_le(Nat.mul(4n, n), Sp.Val.words(D.K.nat(n), False{})))

# Fields
# ------

# n fields are the only number of fields that t has
law fields.count:
  for +n: Nat
  for +m: Nat
  for +t: Cd.Val
  for +xs: Cd.Val
  for h: R.Is(Cd.Val.fields(n, t), xs)
  for l: K1.Yes(Nat.is_le(n, m))
  {R.K.count(m, t) == Some{n} : Maybe<&2, Nat>}

law fields.one:
  for +n: Nat
  for +m: Nat
  for +t: Cd.Val
  for +xs: Cd.Val
  for +ys: Cd.Val
  for h: R.Is(Cd.Val.fields(n, t), xs)
  for g: R.Is(Cd.Val.fields(m, t), ys)
  {n == m : Nat}

# the fields of a row
law fields.row:
  for +vs: Fl.Val
  for +xs: Cd.Val
  for +E: D.Env
  for h: Is(E, vs, xs)
  for t: K1.Yes(Ks.Val.are_terms(xs))
  R.Is(Cd.Val.fields(Fl.Val.length(vs), D.K.row(xs)), xs)

# Memory
# ------

# a value takes at most as many words in Flow as in K; in: v is a list whose values
# are counted alone
law val.words:
  for +E: D.Env
  for +v: Fl.Val
  for +x: Cd.Val
  for h: Is(E, v, x)
  K1.Yes(Nat.is_le(Fs.Val.words(v, False{}), Sp.Val.words(x, False{})))

law vals.words:
  for +E: D.Env
  for +v: Fl.Val
  for +x: Cd.Val
  for h: Is(E, v, x)
  K1.Yes(Nat.is_le(Fs.Val.words(v, True{}), Sp.Val.words(x, True{})))

law stack.words:
  for +E: D.Env
  for +fs: List<&2, Fl.Frame>
  for +kf: List<&2, Cd.Frame>
  for h: {D.Stack.den(E, fs) == Some{kf} : Maybe<&2, List<&2, Cd.Frame>>}
  K1.Yes(Nat.is_le(Fs.Frames.words(fs), Sp.Frames.words(kf)))
