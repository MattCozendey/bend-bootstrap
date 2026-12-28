# selection: values that Flow makes from good ones are good
# =========================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_num.bend as M
import ../../Runtime/proofs/gc_fits.bend as Fit
import ./rel.bend as Re
import ./sim_spec.bend as Ss

def and.i(a: Bool, -b: Bool, h: Ss.T(a), g: Ss.T(b)) -> Ss.T(Bool.and(a, b)):
  K.and.i(a, b, h, g)

def and.l(a: Bool, -b: Bool, h: Ss.T(Bool.and(a, b))) -> Ss.T(a):
  K.and.l(a, b, h)

def and.r(a: Bool, -b: Bool, h: Ss.T(Bool.and(a, b))) -> Ss.T(b):
  K.and.r(a, b, h)

# Numbers
# -------

def fits.in(+n: Nat, h: Ss.T(Nt.Nat.fits(n))) -> Ss.T(N.fits(32n, n)):
  %N.u32.from(n) : Ss.T(Nat.is_eq(U32.to_nat(_), n))
  h

# a smaller number fits too
def fits.less(+a: Nat, +b: Nat, +l: Ss.T(Nat.is_le(a, b)), h: Ss.T(Nt.Nat.fits(b))) -> Ss.T(Nt.Nat.fits(a)):
  Fit.fits.of(a, N.fits.le(32n, a, b, l, fits.in(b, h)))

def le.one(+n: Nat) -> Ss.T(Nat.is_le(n, 1n+n)):
  K.le.succ(n, n, K.le.refl(n))

def le.pred(n: Nat, m: Nat, h: Ss.T(Nat.is_le(1n+n, m))) -> Ss.T(Nat.is_le(n, m)):
  match n m:
    case 0n +m0:
      K.le.of_zero(m0)
    case 1n+(+p) 0n:
      K.ff(Ss.T(Nat.is_le(1n+p, 0n)), h)
    case 1n+p 1n+q:
      le.pred(p, q, h)

# Constructors as pairs
# ---------------------

def chain.term(vs: Fl.Val) -> Ss.T(Fl.Val.is_term(Fl.Val.chain(vs))):
  match vs:
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.ctor{+k1, +vs1}:
      {==}
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{+u1}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      {==}
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      {==}

def chain.good(vs: Fl.Val, +h: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Ss.T(Re.Val.is_good(Fl.Val.chain(vs), Re.Place.value{})):
  match vs:
    case Fl.Val.lab{+k1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.chain(Fl.Val.lab{k1}), Re.Place.value{})), h)
    case Fl.Val.rfl{}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.chain(Fl.Val.rfl{}), Re.Place.value{})), h)
    case Fl.Val.opq{}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.chain(Fl.Val.opq{}), Re.Place.value{})), h)
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.chain(Fl.Val.tup{q1, a1, b1}), Re.Place.value{})), h)
    case Fl.Val.ctor{+k1, +vs1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.chain(Fl.Val.ctor{k1, vs1}), Re.Place.value{})), h)
    case Fl.Val.nat{+n1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.chain(Fl.Val.nat{n1}), Re.Place.value{})), h)
    case Fl.Val.u32{+u1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.chain(Fl.Val.u32{u1}), Re.Place.value{})), h)
    case Fl.Val.word{+n1, +w1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.chain(Fl.Val.word{n1, w1}), Re.Place.value{})), h)
    case Fl.Val.odd{+k1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.chain(Fl.Val.odd{k1}), Re.Place.value{})), h)
    case Fl.Val.fun{+f1, +vs1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.chain(Fl.Val.fun{f1, vs1}), Re.Place.value{})), h)
    case Fl.Val.exp{+f1, +vs1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.chain(Fl.Val.exp{f1, vs1}), Re.Place.value{})), h)
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      and.i(Fl.Val.is_term(a1) && Fl.Val.is_term(Fl.Val.chain(b1)) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(Fl.Val.chain(b1), Re.Place.value{}),
        and.i(Fl.Val.is_term(a1) && Fl.Val.is_term(Fl.Val.chain(b1)), Re.Val.is_good(a1, Re.Place.value{}),
          and.i(Fl.Val.is_term(a1), Fl.Val.is_term(Fl.Val.chain(b1)), and.l(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), h)), chain.term(b1)),
          and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), h))),
        chain.good(b1, and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), h)))

def Two.good(t: Maybe<&2, Fl.Two>) -> Bool:
  match t:
    case Some{Fl.Two{_, a, b}}:
      Re.Val.is_good(a, Re.Place.value{}) && Re.Val.is_good(b, Re.Place.value{})
    case None{}:
      True{}

def Fields.good(t: Maybe<&2, Fl.View>) -> Bool:
  match t:
    case Some{Fl.View{_, vs}}:
      Re.Val.is_good(vs, Re.Place.fields{})
    case None{}:
      True{}

def bool.good(b: Bool) -> Ss.T(Re.Val.is_good(Fl.Val.bool(b), Re.Place.value{})):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the fields of a constructor
def view.good(v: Fl.Val, +h: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Ss.T(Fields.good(Fl.Val.view(v))):
  match v:
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      and.i(True{} && Nt.Nat.fits(n), True{}, fits.less(n, 1n+n, le.one(n), h), {==})
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +w}}:
      and.i(True{} && Re.Val.is_good(Fl.Val.bool(b), Re.Place.value{}), True{} && Nat.is_le(n, 32n) && True{}, bool.good(b), and.i(Nat.is_le(n, 32n), True{}, le.pred(n, 32n, h), {==}))
    case Fl.Val.ctor{+k, +vs}:
      and.r(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), h)
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      {==}

def view.two(t: Maybe<&2, Fl.View>, h: Ss.T(Fields.good(t))) -> Ss.T(Two.good(Fl.View.two(t))):
  match t:
    case Some{Fl.View{+k, +vs}}:
      chain.good(vs, h)
    case None{}:
      {==}

# the components of a pair
def two.good(v: Fl.Val, +h: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Ss.T(Two.good(Fl.Val.two(v))):
  match v:
    case Fl.Val.lab{+k1}:
      view.two(Fl.Val.view(Fl.Val.lab{k1}), view.good(Fl.Val.lab{k1}, h))
    case Fl.Val.rfl{}:
      view.two(Fl.Val.view(Fl.Val.rfl{}), view.good(Fl.Val.rfl{}, h))
    case Fl.Val.opq{}:
      view.two(Fl.Val.view(Fl.Val.opq{}), view.good(Fl.Val.opq{}, h))
    case Fl.Val.tup{+q1, +a1, +b1}:
      and.i(Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), and.r(Fl.Val.is_term(a1) && Fl.Val.is_term(b1), Re.Val.is_good(a1, Re.Place.value{}), and.l(Fl.Val.is_term(a1) && Fl.Val.is_term(b1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), h)),
        and.r(Fl.Val.is_term(a1) && Fl.Val.is_term(b1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), h))
    case Fl.Val.ctor{+k1, +vs1}:
      view.two(Fl.Val.view(Fl.Val.ctor{k1, vs1}), view.good(Fl.Val.ctor{k1, vs1}, h))
    case Fl.Val.nat{+n1}:
      view.two(Fl.Val.view(Fl.Val.nat{n1}), view.good(Fl.Val.nat{n1}, h))
    case Fl.Val.u32{+u1}:
      view.two(Fl.Val.view(Fl.Val.u32{u1}), view.good(Fl.Val.u32{u1}, h))
    case Fl.Val.word{+n1, +w1}:
      view.two(Fl.Val.view(Fl.Val.word{n1, w1}), view.good(Fl.Val.word{n1, w1}, h))
    case Fl.Val.odd{+k1}:
      view.two(Fl.Val.view(Fl.Val.odd{k1}), view.good(Fl.Val.odd{k1}, h))
    case Fl.Val.fun{+f1, +vs1}:
      view.two(Fl.Val.view(Fl.Val.fun{f1, vs1}), view.good(Fl.Val.fun{f1, vs1}, h))
    case Fl.Val.exp{+f1, +vs1}:
      view.two(Fl.Val.view(Fl.Val.exp{f1, vs1}), view.good(Fl.Val.exp{f1, vs1}, h))
    case Fl.Val.nil{}:
      view.two(Fl.Val.view(Fl.Val.nil{}), view.good(Fl.Val.nil{}, h))
    case Fl.Val.con{+a1, +b1}:
      view.two(Fl.Val.view(Fl.Val.con{a1, b1}), view.good(Fl.Val.con{a1, b1}, h))

# A pair as a constructor
# -----------------------

# the list of the fields of a constructor, at most n
def List.good(t: Maybe<&2, Fl.Val>, n: Nat) -> Bool:
  match t:
    case Some{+vs}:
      Nat.is_le(Fl.Val.length(vs), n) && Re.Val.is_good(vs, Re.Place.fields{})
    case None{}:
      True{}

def list.con(t: Maybe<&2, Fl.Val>, +a: Fl.Val, +n: Nat, +ha: Ss.T(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{})), +h: Ss.T(List.good(t, n))) -> Ss.T(List.good(Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{a, vs}, t), 1n+n)):
  match t:
    case Some{+vs}:
      and.i(Nat.is_le(Fl.Val.length(vs), n), Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}) && Re.Val.is_good(vs, Re.Place.fields{}), and.l(Nat.is_le(Fl.Val.length(vs), n), Re.Val.is_good(vs, Re.Place.fields{}), h),
        and.i(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(vs, Re.Place.fields{}), ha, and.r(Nat.is_le(Fl.Val.length(vs), n), Re.Val.is_good(vs, Re.Place.fields{}), h)))
    case None{}:
      {==}

def end.good(b: Bool, +n: Nat) -> Ss.T(List.good(Fl.Fields.end(b), n)):
  match b:
    case True{}:
      and.i(Nat.is_le(0n, n), True{}, K.le.of_zero(n), {==})
    case False{}:
      {==}

def ctor.good(b: Bool, +k: List<&2, Word(8n)>, +vs: Fl.Val, +n: Nat, e: {Nat.is_lt(Fl.Val.length(vs), n) == b : Bool}, h: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Ss.T(List.good(Fl.Fields.ctor(b, Fl.Val.con{Fl.Val.lab{k}, vs}), n)):
  match b:
    case True{}:
      and.i(Nat.is_le(1n+Fl.Val.length(vs), n), Re.Val.is_good(vs, Re.Place.fields{}), K.lt.le(Fl.Val.length(vs), n, e), h)
    case False{}:
      {==}

def fields.view(t: Maybe<&2, Fl.View>, +n: Nat, h: Ss.T(Fields.good(t))) -> Ss.T(List.good(Fl.Fields.view(t, n), n)):
  match t:
    case Some{Fl.View{+k, +vs}}:
      ctor.good(Nat.is_lt(Fl.Val.length(vs), n), k, vs, n, {==}, h)
    case None{}:
      {==}

def fields.good(n: Nat, v: Fl.Val, +h: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Ss.T(List.good(Fl.Val.fields(n, v), n)):
  match n v:
    case +n0 Fl.Val.lab{+k}:
      end.good(Sd.Name.is_eq(k, Pg.Program.name.unit()), n0)
    case 0n Fl.Val.tup{+q, +a, +b}:
      {==}
    case 1n+_ Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case 1n+(+p) Fl.Val.tup{Bk.Quan.Q1{}, +a, +b}:
      list.con(Fl.Val.fields(p, b), a, p, and.i(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}),
        and.l(Fl.Val.is_term(a), Fl.Val.is_term(b), and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), h))),
        and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), h))),
        fields.good(p, b, and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), h)))
    case 1n+(+p) Fl.Val.tup{Bk.Quan.Q2{}, +a, +b}:
      list.con(Fl.Val.fields(p, b), a, p, and.i(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}),
        and.l(Fl.Val.is_term(a), Fl.Val.is_term(b), and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), h))),
        and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), h))),
        fields.good(p, b, and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), h)))
    case 0n Fl.Val.rfl{}:
      fields.view(Fl.Val.view(Fl.Val.rfl{}), 0n, view.good(Fl.Val.rfl{}, h))
    case 1n+(+p) Fl.Val.rfl{}:
      fields.view(Fl.Val.view(Fl.Val.rfl{}), 1n+p, view.good(Fl.Val.rfl{}, h))
    case 0n Fl.Val.opq{}:
      fields.view(Fl.Val.view(Fl.Val.opq{}), 0n, view.good(Fl.Val.opq{}, h))
    case 1n+(+p) Fl.Val.opq{}:
      fields.view(Fl.Val.view(Fl.Val.opq{}), 1n+p, view.good(Fl.Val.opq{}, h))
    case 0n Fl.Val.ctor{+k1, +vs1}:
      fields.view(Fl.Val.view(Fl.Val.ctor{k1, vs1}), 0n, view.good(Fl.Val.ctor{k1, vs1}, h))
    case 1n+(+p) Fl.Val.ctor{+k1, +vs1}:
      fields.view(Fl.Val.view(Fl.Val.ctor{k1, vs1}), 1n+p, view.good(Fl.Val.ctor{k1, vs1}, h))
    case 0n Fl.Val.nat{+n1}:
      fields.view(Fl.Val.view(Fl.Val.nat{n1}), 0n, view.good(Fl.Val.nat{n1}, h))
    case 1n+(+p) Fl.Val.nat{+n1}:
      fields.view(Fl.Val.view(Fl.Val.nat{n1}), 1n+p, view.good(Fl.Val.nat{n1}, h))
    case 0n Fl.Val.u32{+u1}:
      fields.view(Fl.Val.view(Fl.Val.u32{u1}), 0n, view.good(Fl.Val.u32{u1}, h))
    case 1n+(+p) Fl.Val.u32{+u1}:
      fields.view(Fl.Val.view(Fl.Val.u32{u1}), 1n+p, view.good(Fl.Val.u32{u1}, h))
    case 0n Fl.Val.word{+n1, +w1}:
      fields.view(Fl.Val.view(Fl.Val.word{n1, w1}), 0n, view.good(Fl.Val.word{n1, w1}, h))
    case 1n+(+p) Fl.Val.word{+n1, +w1}:
      fields.view(Fl.Val.view(Fl.Val.word{n1, w1}), 1n+p, view.good(Fl.Val.word{n1, w1}, h))
    case 0n Fl.Val.odd{+k1}:
      fields.view(Fl.Val.view(Fl.Val.odd{k1}), 0n, view.good(Fl.Val.odd{k1}, h))
    case 1n+(+p) Fl.Val.odd{+k1}:
      fields.view(Fl.Val.view(Fl.Val.odd{k1}), 1n+p, view.good(Fl.Val.odd{k1}, h))
    case 0n Fl.Val.fun{+f1, +vs1}:
      fields.view(Fl.Val.view(Fl.Val.fun{f1, vs1}), 0n, view.good(Fl.Val.fun{f1, vs1}, h))
    case 1n+(+p) Fl.Val.fun{+f1, +vs1}:
      fields.view(Fl.Val.view(Fl.Val.fun{f1, vs1}), 1n+p, view.good(Fl.Val.fun{f1, vs1}, h))
    case 0n Fl.Val.exp{+f1, +vs1}:
      fields.view(Fl.Val.view(Fl.Val.exp{f1, vs1}), 0n, view.good(Fl.Val.exp{f1, vs1}, h))
    case 1n+(+p) Fl.Val.exp{+f1, +vs1}:
      fields.view(Fl.Val.view(Fl.Val.exp{f1, vs1}), 1n+p, view.good(Fl.Val.exp{f1, vs1}, h))
    case 0n Fl.Val.nil{}:
      fields.view(Fl.Val.view(Fl.Val.nil{}), 0n, view.good(Fl.Val.nil{}, h))
    case 1n+(+p) Fl.Val.nil{}:
      fields.view(Fl.Val.view(Fl.Val.nil{}), 1n+p, view.good(Fl.Val.nil{}, h))
    case 0n Fl.Val.con{+a1, +b1}:
      fields.view(Fl.Val.view(Fl.Val.con{a1, b1}), 0n, view.good(Fl.Val.con{a1, b1}, h))
    case 1n+(+p) Fl.Val.con{+a1, +b1}:
      fields.view(Fl.Val.view(Fl.Val.con{a1, b1}), 1n+p, view.good(Fl.Val.con{a1, b1}, h))

def of.good(t: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, +h: Ss.T(List.good(t, 15n))) -> Ss.T(Re.Val.is_good(Fl.Norm.of(k, t), Re.Place.value{})):
  match t:
    case Some{+vs}:
      and.i(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), K.le.lt(Fl.Val.length(vs), 16n, and.l(Nat.is_le(Fl.Val.length(vs), 15n), Re.Val.is_good(vs, Re.Place.fields{}), h)), and.r(Nat.is_le(Fl.Val.length(vs), 15n), Re.Val.is_good(vs, Re.Place.fields{}), h))
    case None{}:
      {==}

def Maybe.good(t: Maybe<&2, Fl.Val>) -> Bool:
  match t:
    case Some{v}:
      Re.Val.is_good(v, Re.Place.value{})
    case None{}:
      True{}

# what Code.norm gives
def norm.good(v: Fl.Val, +h: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Ss.T(Maybe.good(Fl.Val.norm(v))):
  match v:
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.lab{+k2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.rfl{}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.opq{}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.tup{+q2, +a2, +b2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.ctor{+k2, +vs2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.nat{+n2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.u32{+u2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.word{+n2, +w2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.odd{+k2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.fun{+f2, +vs2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.exp{+f2, +vs2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.nil{}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.con{+a2, +b2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{+k}, +b}:
      of.good(Fl.Val.fields(15n, b), k, fields.good(15n, b, and.r(True{} && Fl.Val.is_term(b) && True{}, Re.Val.is_good(b, Re.Place.value{}), h)))
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.rfl{}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.opq{}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.tup{+q2, +a2, +b2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.ctor{+k2, +vs2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.nat{+n2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.u32{+u2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.word{+n2, +w2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.odd{+k2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.fun{+f2, +vs2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{+f2, +vs2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.nil{}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.con{+a2, +b2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.lab{+k}, +b}:
      of.good(Fl.Val.fields(15n, b), k, fields.good(15n, b, and.r(True{} && Fl.Val.is_term(b) && True{}, Re.Val.is_good(b, Re.Place.value{}), h)))
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.rfl{}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.opq{}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.tup{+q2, +a2, +b2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.ctor{+k2, +vs2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.nat{+n2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.u32{+u2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.word{+n2, +w2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.odd{+k2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.fun{+f2, +vs2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{+f2, +vs2}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.nil{}, +b}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.con{+a2, +b2}, +b}:
      {==}
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.ctor{+k1, +vs1}:
      h
    case Fl.Val.nat{+n1}:
      h
    case Fl.Val.u32{+u1}:
      h
    case Fl.Val.word{+n1, +w1}:
      h
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      {==}
