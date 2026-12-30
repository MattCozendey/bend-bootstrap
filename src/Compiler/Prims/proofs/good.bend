# Prims: what it means that a def is a primitive
# ==============================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../impl.bend as Pm
import ./kit.bend as K
import ./call.bend as L

# Rows
# ----

def Row.us(r: Pm.Row) -> List<&2, Pm.Prim>:
  match r:
    case Pm.Row{us, _}:
      us

def Row.v(r: Pm.Row) -> Pm.Pat:
  match r:
    case Pm.Row{_, v}:
      v

# the defs that p calls
def us(p: Pm.Prim) -> List<&2, Pm.Prim>:
  Row.us(Pm.Prim.row(p))

# the body of p, when ns are the names of the def and of those that it calls
def tm(p: Pm.Prim, ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Pm.Pat.term(Row.v(Pm.Prim.row(p)), ns, Pg.Program.name.unit())

# The selected row must describe both the body and all its dependencies.
def Row.at(r: Pm.Row, other: Maybe<&2, Pm.Row>, eager: Bool) -> Pm.Row:
  match other:
    case None{}:
      r
    case Some{s}:
      Bool.pick(Pm.Row, eager, s, r)

def row.at(+p: Pm.Prim, eager: Bool) -> Pm.Row:
  Row.at(Pm.Prim.row(p), Pm.Prim.strict(p), eager)

def us.at(p: Pm.Prim, eager: Bool) -> List<&2, Pm.Prim>:
  Row.us(row.at(p, eager))

def tm.at(p: Pm.Prim, eager: Bool, ns: List<&2, List<&2, Word(8n)>>) -> Bk.Term:
  Pm.Pat.term(Row.v(row.at(p, eager)), ns, Pg.Program.name.unit())

# Primitives of a book
# --------------------

# the def n of ds has the body of p, and so do the defs that it calls
type Good<-ds: List<&2, Bk.Def>, -p: Pm.Prim, -n: List<&2, Word(8n)>> is Data:
  Good.mk{eager: Bool, ns: List<&2, List<&2, Word(8n)>>, hb: L.Body(ds, n, tm.at(p, eager, Con{n, ns})), hg: Goods(ds, us.at(p, eager), ns)}

def Goods(-ds: List<&2, Bk.Def>, ps: List<&2, Pm.Prim>, ns: List<&2, List<&2, Word(8n)>>) -> Data:
  match ps ns:
    case Nil{} Nil{}:
      Unit
    case Con{p, ps2} Con{n, ns2}:
      K.P2(Good<ds, p, n>, Goods(ds, ps2, ns2))
    case _ _:
      Empty

# The defs that a primitive calls
# -------------------------------

type I0<-ds: List<&2, Bk.Def>, -n: List<&2, Word(8n)>, -p: Pm.Prim> is Data:
  I0.mk{hb: L.Body(ds, n, tm(p, [n]))}

type I1<-ds: List<&2, Bk.Def>, -n: List<&2, Word(8n)>, -p: Pm.Prim, -a: Pm.Prim> is Data:
  I1.mk{i: List<&2, Word(8n)>, hb: L.Body(ds, n, tm(p, [n, i])), ga: Good<ds, a, i>}

type I2<-ds: List<&2, Bk.Def>, -n: List<&2, Word(8n)>, -p: Pm.Prim, -a: Pm.Prim, -b: Pm.Prim> is Data:
  I2.mk{i: List<&2, Word(8n)>, j: List<&2, Word(8n)>, hb: L.Body(ds, n, tm(p, [n, i, j])), ga: Good<ds, a, i>, gb: Good<ds, b, j>}

type I3<-ds: List<&2, Bk.Def>, -n: List<&2, Word(8n)>, -p: Pm.Prim, -a: Pm.Prim, -b: Pm.Prim, -c: Pm.Prim> is Data:
  I3.mk{i: List<&2, Word(8n)>, j: List<&2, Word(8n)>, k: List<&2, Word(8n)>, hb: L.Body(ds, n, tm(p, [n, i, j, k])), ga: Good<ds, a, i>, gb: Good<ds, b, j>, gc: Good<ds, c, k>}

type I4<-ds: List<&2, Bk.Def>, -n: List<&2, Word(8n)>, -p: Pm.Prim, -a: Pm.Prim, -b: Pm.Prim, -c: Pm.Prim, -d: Pm.Prim> is Data:
  I4.mk{i: List<&2, Word(8n)>, j: List<&2, Word(8n)>, k: List<&2, Word(8n)>, l: List<&2, Word(8n)>, hb: L.Body(ds, n, tm(p, [n, i, j, k, l])), ga: Good<ds, a, i>, gb: Good<ds, b, j>, gc: Good<ds, c, k>, gd: Good<ds, d, l>}

def i0.of(-ds: List<&2, Bk.Def>, -n: List<&2, Word(8n)>, -p: Pm.Prim, ns: List<&2, List<&2, Word(8n)>>, hb: L.Body(ds, n, tm(p, Con{n, ns})), hg: Goods(ds, [], ns)) -> I0<ds, n, p>:
  match ns:
    case Nil{}:
      I0.mk{hb}
    case Con{+x, +xs}:
      Empty.absurd(I0<ds, n, p>, hg)

def i1.of(-ds: List<&2, Bk.Def>, -n: List<&2, Word(8n)>, -p: Pm.Prim, -a: Pm.Prim, ns: List<&2, List<&2, Word(8n)>>, hb: L.Body(ds, n, tm(p, Con{n, ns})), hg: Goods(ds, [a], ns)) -> I1<ds, n, p, a>:
  match ns:
    case Con{+i, Nil{}}:
      (ga, _) = hg
      I1.mk{i, hb, ga}
    case Nil{}:
      Empty.absurd(I1<ds, n, p, a>, hg)
    case Con{+i, Con{+x, +xs}}:
      (_, e) = hg
      Empty.absurd(I1<ds, n, p, a>, e)

def i2.of(-ds: List<&2, Bk.Def>, -n: List<&2, Word(8n)>, -p: Pm.Prim, -a: Pm.Prim, -b: Pm.Prim, ns: List<&2, List<&2, Word(8n)>>, hb: L.Body(ds, n, tm(p, Con{n, ns})), hg: Goods(ds, [a, b], ns)) -> I2<ds, n, p, a, b>:
  match ns:
    case Con{+i, Con{+j, Nil{}}}:
      (ga, (gb, _)) = hg
      I2.mk{i, j, hb, ga, gb}
    case Nil{}:
      Empty.absurd(I2<ds, n, p, a, b>, hg)
    case Con{+i, Nil{}}:
      (_, e) = hg
      Empty.absurd(I2<ds, n, p, a, b>, e)
    case Con{+i, Con{+j, Con{+x, +xs}}}:
      (_, (_, e)) = hg
      Empty.absurd(I2<ds, n, p, a, b>, e)

def i3.of(-ds: List<&2, Bk.Def>, -n: List<&2, Word(8n)>, -p: Pm.Prim, -a: Pm.Prim, -b: Pm.Prim, -c: Pm.Prim, ns: List<&2, List<&2, Word(8n)>>, hb: L.Body(ds, n, tm(p, Con{n, ns})), hg: Goods(ds, [a, b, c], ns)) -> I3<ds, n, p, a, b, c>:
  match ns:
    case Con{+i, Con{+j, Con{+k, Nil{}}}}:
      (ga, (gb, (gc, _))) = hg
      I3.mk{i, j, k, hb, ga, gb, gc}
    case Nil{}:
      Empty.absurd(I3<ds, n, p, a, b, c>, hg)
    case Con{+i, Nil{}}:
      (_, e) = hg
      Empty.absurd(I3<ds, n, p, a, b, c>, e)
    case Con{+i, Con{+j, Nil{}}}:
      (_, (_, e)) = hg
      Empty.absurd(I3<ds, n, p, a, b, c>, e)
    case Con{+i, Con{+j, Con{+k, Con{+x, +xs}}}}:
      (_, (_, (_, e))) = hg
      Empty.absurd(I3<ds, n, p, a, b, c>, e)

def i4.of(-ds: List<&2, Bk.Def>, -n: List<&2, Word(8n)>, -p: Pm.Prim, -a: Pm.Prim, -b: Pm.Prim, -c: Pm.Prim, -d: Pm.Prim, ns: List<&2, List<&2, Word(8n)>>, hb: L.Body(ds, n, tm(p, Con{n, ns})), hg: Goods(ds, [a, b, c, d], ns)) -> I4<ds, n, p, a, b, c, d>:
  match ns:
    case Con{+i, Con{+j, Con{+k, Con{+l, Nil{}}}}}:
      (ga, (gb, (gc, (gd, _)))) = hg
      I4.mk{i, j, k, l, hb, ga, gb, gc, gd}
    case Nil{}:
      Empty.absurd(I4<ds, n, p, a, b, c, d>, hg)
    case Con{+i, Nil{}}:
      (_, e) = hg
      Empty.absurd(I4<ds, n, p, a, b, c, d>, e)
    case Con{+i, Con{+j, Nil{}}}:
      (_, (_, e)) = hg
      Empty.absurd(I4<ds, n, p, a, b, c, d>, e)
    case Con{+i, Con{+j, Con{+k, Nil{}}}}:
      (_, (_, (_, e))) = hg
      Empty.absurd(I4<ds, n, p, a, b, c, d>, e)
    case Con{+i, Con{+j, Con{+k, Con{+l, Con{+x, +xs}}}}}:
      (_, (_, (_, (_, e)))) = hg
      Empty.absurd(I4<ds, n, p, a, b, c, d>, e)

def i0(-ds: List<&2, Bk.Def>, -n: List<&2, Word(8n)>, -p: Pm.Prim, g: Good<ds, p, n>, +unique: {Pm.Prim.strict(p) == None{} : Maybe<&2, Pm.Row>}, h: {us(p) == [] : List<&2, Pm.Prim>}) -> I0<ds, n, p>:
  match g:
    case Good.mk{+eager, +ns, hb, hg}:
      i0.of(ds, n, p, ns,
        (%unique : L.Body(ds, n, Pm.Pat.term(Row.v(Row.at(Pm.Prim.row(p), _, eager)), Con{n, ns}, Pg.Program.name.unit())); hb),
        (%h : Goods(ds, _, ns); %unique : Goods(ds, Row.us(Row.at(Pm.Prim.row(p), _, eager)), ns); hg))

def i1(-ds: List<&2, Bk.Def>, -n: List<&2, Word(8n)>, -p: Pm.Prim, -a: Pm.Prim, g: Good<ds, p, n>, +unique: {Pm.Prim.strict(p) == None{} : Maybe<&2, Pm.Row>}, h: {us(p) == [a] : List<&2, Pm.Prim>}) -> I1<ds, n, p, a>:
  match g:
    case Good.mk{+eager, +ns, hb, hg}:
      i1.of(ds, n, p, a, ns,
        (%unique : L.Body(ds, n, Pm.Pat.term(Row.v(Row.at(Pm.Prim.row(p), _, eager)), Con{n, ns}, Pg.Program.name.unit())); hb),
        (%h : Goods(ds, _, ns); %unique : Goods(ds, Row.us(Row.at(Pm.Prim.row(p), _, eager)), ns); hg))

def i2(-ds: List<&2, Bk.Def>, -n: List<&2, Word(8n)>, -p: Pm.Prim, -a: Pm.Prim, -b: Pm.Prim, g: Good<ds, p, n>, +unique: {Pm.Prim.strict(p) == None{} : Maybe<&2, Pm.Row>}, h: {us(p) == [a, b] : List<&2, Pm.Prim>}) -> I2<ds, n, p, a, b>:
  match g:
    case Good.mk{+eager, +ns, hb, hg}:
      i2.of(ds, n, p, a, b, ns,
        (%unique : L.Body(ds, n, Pm.Pat.term(Row.v(Row.at(Pm.Prim.row(p), _, eager)), Con{n, ns}, Pg.Program.name.unit())); hb),
        (%h : Goods(ds, _, ns); %unique : Goods(ds, Row.us(Row.at(Pm.Prim.row(p), _, eager)), ns); hg))

def i3(-ds: List<&2, Bk.Def>, -n: List<&2, Word(8n)>, -p: Pm.Prim, -a: Pm.Prim, -b: Pm.Prim, -c: Pm.Prim, g: Good<ds, p, n>, +unique: {Pm.Prim.strict(p) == None{} : Maybe<&2, Pm.Row>}, h: {us(p) == [a, b, c] : List<&2, Pm.Prim>}) -> I3<ds, n, p, a, b, c>:
  match g:
    case Good.mk{+eager, +ns, hb, hg}:
      i3.of(ds, n, p, a, b, c, ns,
        (%unique : L.Body(ds, n, Pm.Pat.term(Row.v(Row.at(Pm.Prim.row(p), _, eager)), Con{n, ns}, Pg.Program.name.unit())); hb),
        (%h : Goods(ds, _, ns); %unique : Goods(ds, Row.us(Row.at(Pm.Prim.row(p), _, eager)), ns); hg))

def i4(-ds: List<&2, Bk.Def>, -n: List<&2, Word(8n)>, -p: Pm.Prim, -a: Pm.Prim, -b: Pm.Prim, -c: Pm.Prim, -d: Pm.Prim, g: Good<ds, p, n>, +unique: {Pm.Prim.strict(p) == None{} : Maybe<&2, Pm.Row>}, h: {us(p) == [a, b, c, d] : List<&2, Pm.Prim>}) -> I4<ds, n, p, a, b, c, d>:
  match g:
    case Good.mk{+eager, +ns, hb, hg}:
      i4.of(ds, n, p, a, b, c, d, ns,
        (%unique : L.Body(ds, n, Pm.Pat.term(Row.v(Row.at(Pm.Prim.row(p), _, eager)), Con{n, ns}, Pg.Program.name.unit())); hb),
        (%h : Goods(ds, _, ns); %unique : Goods(ds, Row.us(Row.at(Pm.Prim.row(p), _, eager)), ns); hg))
