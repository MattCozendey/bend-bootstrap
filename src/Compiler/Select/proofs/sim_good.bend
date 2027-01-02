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
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/limits.bend as Zlimits
import ../../../Shared/proofs/arith.bend as A1
import ../../Build/proofs/terms.bend as Te
import ./terms.bend as Te2

# a smaller number fits too

# Constructors as pairs
# ---------------------

def Yes.is_good(-vs: Fl.Val) -> Data:
  K.Yes(Re.Val.is_good(Fl.Val.chain(vs), Re.Place.value{}))

def chain.term(vs: Fl.Val) -> K.Yes(Fl.Val.is_term(Fl.Val.chain(vs))):
  match vs:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

def chain.good(vs: Fl.Val, +h: K.Yes(Re.is_good.fields(vs))) -> Yes.is_good(vs):
  match vs:
    case Fl.Val.lab{_}:
      K.ff(Yes.is_good(vs), h)
    case Fl.Val.rfl{}:
      K.ff(Yes.is_good(vs), h)
    case Fl.Val.opq{}:
      K.ff(Yes.is_good(vs), h)
    case Fl.Val.tup{_, _, _}:
      K.ff(Yes.is_good(vs), h)
    case Fl.Val.ctor{_, _}:
      K.ff(Yes.is_good(vs), h)
    case Fl.Val.nat{_}:
      K.ff(Yes.is_good(vs), h)
    case Fl.Val.u32{_}:
      K.ff(Yes.is_good(vs), h)
    case Fl.Val.word{_, _}:
      K.ff(Yes.is_good(vs), h)
    case Fl.Val.odd{_}:
      K.ff(Yes.is_good(vs), h)
    case Fl.Val.fun{_, _}:
      K.ff(Yes.is_good(vs), h)
    case Fl.Val.exp{_, _}:
      K.ff(Yes.is_good(vs), h)
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      -t3 = Fl.Val.is_term(Fl.Val.chain(b1))
      +t2 = Re.is_good.value(a1)
      +t1 = Fl.Val.is_term(a1)
      +t4 = K.and.l(t1 && t2, Re.is_good.fields(b1), h)
      K.and.i(t1 && t3 && t2, Re.Val.is_good(Fl.Val.chain(b1), Re.Place.value{}), K.and.i(t1 && t3, t2, K.and.i(t1, t3, K.and.l(t1, t2, t4), chain.term(b1)), K.and.r(t1, t2, t4)), chain.good(b1, K.and.r(t1 && t2, Re.is_good.fields(b1), h)))

def Two.good(t: Maybe<&2, Fl.Two>) -> Bool:
  match t:
    case Some{Fl.Two{_, a, b}}:
      Re.is_good.value(a) && Re.is_good.value(b)
    case None{}:
      True{}

def Fields.good(t: Maybe<&2, Fl.View>) -> Bool:
  match t:
    case Some{Fl.View{_, vs}}:
      Re.is_good.fields(vs)
    case None{}:
      True{}

def absurd.good(-u: Fl.Val, no: Empty) -> K.Yes(Fields.good(Fl.Val.view(u))):
  Empty.absurd(K.Yes(Fields.good(Fl.Val.view(u))), no)


# the fields of a constructor
def view.good(v: Fl.Val, +h: K.Yes(Re.is_good.value(v))) -> K.Yes(Fields.good(Fl.Val.view(v))):
  match v:
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      K.and.i(True{} && Nt.Nat.fits(n), True{}, Zlimits.fits.le(n, 1n+n, A1.le.next(n), h), {==})
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, _}}:
      K.and.i(True{} && Re.Val.is_good(Fl.Val.bool(b), Re.Place.value{}), True{} && Nat.is_le(n, 32n) && True{}, By.bool(b, b2 => K.Yes(Re.Val.is_good(Fl.Val.bool(b2), Re.Place.value{})), {==}, {==}), K.and.i(Nat.is_le(n, 32n), True{}, K.le.pred(n, 32n, h), {==}))
    case Fl.Val.ctor{_, +vs}:
      K.and.r(Te2.is_lt.of2(vs), Re.is_good.fields(vs), h)
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

def view.two(t: Maybe<&2, Fl.View>, h: K.Yes(Fields.good(t))) -> K.Yes(Two.good(Fl.View.two(t))):
  match t:
    case Some{Fl.View{_, +vs}}:
      chain.good(vs, h)
    case None{}:
      {==}

# the components of a pair
def two.good(v: Fl.Val, +h: K.Yes(Re.is_good.value(v))) -> K.Yes(Two.good(Fl.Val.two(v))):
  match v:
    case Fl.Val.lab{+k1}:
      view.two(Fl.Val.view(v), view.good(v, h))
    case Fl.Val.rfl{}:
      view.two(Fl.Val.view(v), view.good(v, h))
    case Fl.Val.opq{}:
      view.two(Fl.Val.view(v), view.good(v, h))
    case Fl.Val.tup{_, +a1, +b1}:
      +t1 = Re.is_good.value(a1)
      K.and.i(t1, Re.is_good.value(b1), K.and.r(Fl.Val.is_term(a1) && Fl.Val.is_term(b1), t1, K.and.l(Fl.Val.is_term(a1) && Fl.Val.is_term(b1) && t1, Re.is_good.value(b1), h)), K.and.r(Fl.Val.is_term(a1) && Fl.Val.is_term(b1) && t1, Re.is_good.value(b1), h))
    case Fl.Val.ctor{+k1, +vs1}:
      view.two(Fl.Val.view(v), view.good(v, h))
    case Fl.Val.nat{+n1}:
      view.two(Fl.Val.view(v), view.good(v, h))
    case Fl.Val.u32{+u1}:
      view.two(Fl.Val.view(v), view.good(v, h))
    case Fl.Val.word{+n1, +w1}:
      view.two(Fl.Val.view(v), view.good(v, h))
    case Fl.Val.odd{+k1}:
      view.two(Fl.Val.view(v), view.good(v, h))
    case Fl.Val.fun{+f1, +vs1}:
      view.two(Fl.Val.view(v), view.good(v, h))
    case Fl.Val.exp{+f1, +vs1}:
      view.two(Fl.Val.view(v), view.good(v, h))
    case Fl.Val.nil{}:
      view.two(Fl.Val.view(v), view.good(v, h))
    case Fl.Val.con{+a1, +b1}:
      view.two(Fl.Val.view(v), view.good(v, h))

# A pair as a constructor
# -----------------------

# the list of the fields of a constructor, at most n
def List.good(t: Maybe<&2, Fl.Val>, n: Nat) -> Bool:
  match t:
    case Some{+vs}:
      Nat.is_le(Fl.Val.length(vs), n) && Re.is_good.fields(vs)
    case None{}:
      True{}

def list.con(t: Maybe<&2, Fl.Val>, +a: Fl.Val, +n: Nat, +ha: Re.Yes.is_term(a), +h: K.Yes(List.good(t, n))) -> K.Yes(List.good(Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{a, vs}, t), 1n+n)):
  match t:
    case Some{+vs}:
      -t1 = Re.is_good.fields(vs)
      K.and.i(Nat.is_le(Fl.Val.length(vs), n), Fl.Val.is_term(a) && Re.is_good.value(a) && t1, K.and.l(Nat.is_le(Fl.Val.length(vs), n), t1, h), K.and.i(Fl.Val.is_term(a) && Re.is_good.value(a), t1, ha, K.and.r(Nat.is_le(Fl.Val.length(vs), n), t1, h)))
    case None{}:
      {==}

def fields.view(t: Maybe<&2, Fl.View>, +n: Nat, h: K.Yes(Fields.good(t))) -> K.Yes(List.good(Fl.Fields.view(t, n), n)):
  match t:
    case Some{Fl.View{+k, +vs}}:
      By.bool.of(Nat.is_lt(Fl.Val.length(vs), n), b => K.Yes(List.good(Fl.Fields.ctor(b, Fl.Val.con{Fl.Val.lab{k}, vs}), n)), e => K.and.i(Nat.is_le(1n+Fl.Val.length(vs), n), Re.is_good.fields(vs), K.lt.le(Fl.Val.length(vs), n, e), h), e => {==})
    case None{}:
      {==}

def view.view(+v: Fl.Val, h: K.Yes(Re.Val.is_good(v, Re.Place.value{}))) -> K.Yes(List.good(Fl.Fields.view(Fl.Val.view(v), ( 0n)), ( 0n))):
  fields.view(Fl.Val.view(v), 0n, view.good(v, h))


def fields.good(n: Nat, v: Fl.Val, +h: K.Yes(Re.is_good.value(v))) -> K.Yes(List.good(Fl.Val.fields(n, v), n)):
  match n v:
    case +n0 Fl.Val.lab{+k}:
      By.bool(Te.is_eq.unit(k), b2 => K.Yes(List.good(Fl.Fields.end(b2), n0)), K.and.i(Nat.is_le(0n, n0), True{}, K.le.of_zero(n0), {==}), {==})
    case 0n Fl.Val.tup{_, _, _}:
      {==}
    case 1n+_ Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case 1n+(+p) Fl.Val.tup{Bk.Quan.Q1{}, +a, +b}:
      +t4 = Fl.Val.is_term(b)
      +t3 = Re.is_good.value(a)
      +t2 = Fl.Val.is_term(a)
      +t1 = K.and.l(t2 && t4 && t3, Re.is_good.value(b), h)
      list.con(Fl.Val.fields(p, b), a, p, K.and.i(t2, t3, K.and.l(t2, t4, K.and.l(t2 && t4, t3, t1)), K.and.r(t2 && t4, t3, t1)),
        fields.good(p, b, K.and.r(t2 && t4 && t3, Re.is_good.value(b), h)))
    case 1n+(+p) Fl.Val.tup{Bk.Quan.Q2{}, +a, +b}:
      +t8 = Fl.Val.is_term(b)
      +t7 = Re.is_good.value(a)
      +t6 = Fl.Val.is_term(a)
      +t5 = K.and.l(t6 && t8 && t7, Re.is_good.value(b), h)
      list.con(Fl.Val.fields(p, b), a, p, K.and.i(t6, t7, K.and.l(t6, t8, K.and.l(t6 && t8, t7, t5)), K.and.r(t6 && t8, t7, t5)),
        fields.good(p, b, K.and.r(t6 && t8 && t7, Re.is_good.value(b), h)))
    case 0n Fl.Val.rfl{}:
      view.view(v, h)
    case 1n+(+p) Fl.Val.rfl{}:
      fields.view(Fl.Val.view(v), 1n+p, view.good(v, h))
    case 0n Fl.Val.opq{}:
      view.view(v, h)
    case 1n+(+p) Fl.Val.opq{}:
      fields.view(Fl.Val.view(v), 1n+p, view.good(v, h))
    case 0n Fl.Val.ctor{+k1, +vs1}:
      view.view(v, h)
    case 1n+(+p) Fl.Val.ctor{+k1, +vs1}:
      fields.view(Fl.Val.view(v), 1n+p, view.good(v, h))
    case 0n Fl.Val.nat{+n1}:
      view.view(v, h)
    case 1n+(+p) Fl.Val.nat{+n1}:
      fields.view(Fl.Val.view(v), 1n+p, view.good(v, h))
    case 0n Fl.Val.u32{+u1}:
      view.view(v, h)
    case 1n+(+p) Fl.Val.u32{+u1}:
      fields.view(Fl.Val.view(v), 1n+p, view.good(v, h))
    case 0n Fl.Val.word{+n1, +w1}:
      view.view(v, h)
    case 1n+(+p) Fl.Val.word{+n1, +w1}:
      fields.view(Fl.Val.view(v), 1n+p, view.good(v, h))
    case 0n Fl.Val.odd{+k1}:
      view.view(v, h)
    case 1n+(+p) Fl.Val.odd{+k1}:
      fields.view(Fl.Val.view(v), 1n+p, view.good(v, h))
    case 0n Fl.Val.fun{+f1, +vs1}:
      view.view(v, h)
    case 1n+(+p) Fl.Val.fun{+f1, +vs1}:
      fields.view(Fl.Val.view(v), 1n+p, view.good(v, h))
    case 0n Fl.Val.exp{+f1, +vs1}:
      view.view(v, h)
    case 1n+(+p) Fl.Val.exp{+f1, +vs1}:
      fields.view(Fl.Val.view(v), 1n+p, view.good(v, h))
    case 0n Fl.Val.nil{}:
      view.view(v, h)
    case 1n+(+p) Fl.Val.nil{}:
      fields.view(Fl.Val.view(v), 1n+p, view.good(v, h))
    case 0n Fl.Val.con{+a1, +b1}:
      view.view(v, h)
    case 1n+(+p) Fl.Val.con{+a1, +b1}:
      fields.view(Fl.Val.view(v), 1n+p, view.good(v, h))

def of.good(t: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, +h: K.Yes(List.good(t, 15n))) -> K.Yes(Re.Val.is_good(Fl.Norm.of(k, t), Re.Place.value{})):
  match t:
    case Some{+vs}:
      K.and.i(Te2.is_lt.of2(vs), Re.is_good.fields(vs), K.le.lt(Fl.Val.length(vs), 16n, K.and.l(Nat.is_le(Fl.Val.length(vs), 15n), Re.is_good.fields(vs), h)), K.and.r(Nat.is_le(Fl.Val.length(vs), 15n), Re.is_good.fields(vs), h))
    case None{}:
      {==}

def Maybe.good(t: Maybe<&2, Fl.Val>) -> Bool:
  match t:
    case Some{v}:
      Re.is_good.value(v)
    case None{}:
      True{}

# what Code.norm gives
def norm.good(v: Fl.Val, +h: K.Yes(Re.is_good.value(v))) -> K.Yes(Maybe.good(Fl.Val.norm(v))):
  match v:
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.lab{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.rfl{}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.opq{}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.tup{_, _, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.ctor{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.nat{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.u32{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.word{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.odd{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.fun{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.exp{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.nil{}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.con{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{+k}, +b}:
      of.good(Fl.Val.fields(15n, b), k, fields.good(15n, b, K.and.r(True{} && Fl.Val.is_term(b) && True{}, Re.is_good.value(b), h)))
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.rfl{}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.opq{}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.tup{_, _, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.ctor{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.nat{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.u32{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.word{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.odd{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.fun{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.nil{}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.con{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.lab{+k}, +b}:
      of.good(Fl.Val.fields(15n, b), k, fields.good(15n, b, K.and.r(True{} && Fl.Val.is_term(b) && True{}, Re.is_good.value(b), h)))
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.rfl{}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.opq{}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.tup{_, _, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.ctor{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.nat{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.u32{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.word{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.odd{_}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.fun{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{_, _}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.nil{}, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.con{_, _}, _}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.ctor{_, _}:
      h
    case Fl.Val.nat{_}:
      h
    case Fl.Val.u32{_}:
      h
    case Fl.Val.word{_, _}:
      h
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}
