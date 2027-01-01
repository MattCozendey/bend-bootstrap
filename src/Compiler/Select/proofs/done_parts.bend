# selection: the fields that are read in the last value of a turn
# ==============================================================
#
# A constructor of two fields is read in v: in pairs, or in v itself (done_read.bend). Its
# fields are good values of terms with fewer parts and fewer words than v. So the list of the
# bytes ends, and the bytes and the cells of the rest take no more memory than v does.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Shared/proofs/lin.bend as L
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_good.bend as Sg
import ./done_spec.bend as Ds
import ./done_read.bend as Dr

# f is a good value of a term, of at most s parts and l words
def Part(+f: Fl.Val, +s: Nat, +l: Nat) -> Data:
  Gc.And(Ss.T(Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{})), Gc.And(Gc.Le(Ds.Val.size(f), s), Gc.Le(Gc.Tree.words(Re.Tree.of(f)), l)))

def part.up(+f: Fl.Val, +s: Nat, +l: Nat, +t: Nat, +k: Nat, +hs: Gc.Le(s, t), +hl: Gc.Le(l, k), h: Part(f, s, l)) -> Part(f, t, k):
  (g, +ab) = h
  (g, (K.le.trans(Ds.Val.size(f), s, t, K.p2.fst(Gc.Le(Ds.Val.size(f), s), Gc.Le(Gc.Tree.words(Re.Tree.of(f)), l), ab), hs),
    K.le.trans(Gc.Tree.words(Re.Tree.of(f)), l, k, K.p2.snd(Gc.Le(Ds.Val.size(f), s), Gc.Le(Gc.Tree.words(Re.Tree.of(f)), l), ab), hl)))

# One field, two fields
# ---------------------

def One.part(vs: Fl.Val, +s: Nat, +l: Nat) -> Data:
  match vs:
    case Fl.Val.con{+a, Fl.Val.nil{}}:
      Part(a, s, l)
    case _:
      Unit

def Two.parts(vs: Fl.Val, +s: Nat, +l: Nat) -> Data:
  match vs:
    case Fl.Val.con{+a, Fl.Val.con{+b, Fl.Val.nil{}}}:
      Gc.And(Part(a, s, l), Part(b, s, l))
    case _:
      Unit

def One.some(vs: Maybe<&2, Fl.Val>, +s: Nat, +l: Nat) -> Data:
  match vs:
    case Some{ws}:
      One.part(ws, s, l)
    case None{}:
      Unit

def Two.some(vs: Maybe<&2, Fl.Val>, +s: Nat, +l: Nat) -> Data:
  match vs:
    case Some{ws}:
      Two.parts(ws, s, l)
    case None{}:
      Unit

def one.up.con(ws: Fl.Val, +a: Fl.Val, +s: Nat, +l: Nat, +t: Nat, +k: Nat, +hs: Gc.Le(s, t), +hl: Gc.Le(l, k), h: One.part(Fl.Val.con{a, ws}, s, l)) -> One.part(Fl.Val.con{a, ws}, t, k):
  match ws:
    case Fl.Val.lab{+c0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(+c0)}:
      Unit{}
    case Fl.Val.u32{U32{+c0}}:
      Unit{}
    case Fl.Val.word{0n, +c0}:
      Unit{}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      Unit{}
    case Fl.Val.odd{+c0}:
      Unit{}
    case Fl.Val.fun{+c0, +c1}:
      Unit{}
    case Fl.Val.exp{+c0, +c1}:
      Unit{}
    case Fl.Val.nil{}:
      part.up(a, s, l, t, k, hs, hl, h)
    case Fl.Val.con{+c0, +c1}:
      Unit{}

def one.up(ws: Fl.Val, +s: Nat, +l: Nat, +t: Nat, +k: Nat, +hs: Gc.Le(s, t), +hl: Gc.Le(l, k), h: One.part(ws, s, l)) -> One.part(ws, t, k):
  match ws:
    case Fl.Val.lab{+c0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(+c0)}:
      Unit{}
    case Fl.Val.u32{U32{+c0}}:
      Unit{}
    case Fl.Val.word{0n, +c0}:
      Unit{}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      Unit{}
    case Fl.Val.odd{+c0}:
      Unit{}
    case Fl.Val.fun{+c0, +c1}:
      Unit{}
    case Fl.Val.exp{+c0, +c1}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+c0, +c1}:
      one.up.con(c1, c0, s, l, t, k, hs, hl, h)

def one.some.up(ws: Maybe<&2, Fl.Val>, +s: Nat, +l: Nat, +t: Nat, +k: Nat, +hs: Gc.Le(s, t), +hl: Gc.Le(l, k), h: One.some(ws, s, l)) -> One.some(ws, t, k):
  match ws:
    case Some{+vs}:
      one.up(vs, s, l, t, k, hs, hl, h)
    case None{}:
      Unit{}

# the field a before the fields vs
def one.map.of(vs: Fl.Val, +a: Fl.Val, +s: Nat, +l: Nat, h: Part(a, s, l)) -> One.part(Fl.Val.con{a, vs}, s, l):
  match vs:
    case Fl.Val.lab{+c0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(+c0)}:
      Unit{}
    case Fl.Val.u32{U32{+c0}}:
      Unit{}
    case Fl.Val.word{0n, +c0}:
      Unit{}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      Unit{}
    case Fl.Val.odd{+c0}:
      Unit{}
    case Fl.Val.fun{+c0, +c1}:
      Unit{}
    case Fl.Val.exp{+c0, +c1}:
      Unit{}
    case Fl.Val.nil{}:
      h
    case Fl.Val.con{+c0, +c1}:
      Unit{}

def one.map(vs: Maybe<&2, Fl.Val>, +a: Fl.Val, +s: Nat, +l: Nat, h: Part(a, s, l)) -> One.some(Maybe.map(&2, Fl.Val, Fl.Val, ws => Fl.Val.con{a, ws}, vs), s, l):
  match vs:
    case Some{+ws}:
      one.map.of(ws, a, s, l, h)
    case None{}:
      Unit{}

def two.map.con(vs: Fl.Val, +a: Fl.Val, +b: Fl.Val, +s: Nat, +l: Nat, h: Part(a, s, l), g: One.part(Fl.Val.con{b, vs}, s, l)) -> Two.parts(Fl.Val.con{a, Fl.Val.con{b, vs}}, s, l):
  match vs:
    case Fl.Val.lab{+c0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(+c0)}:
      Unit{}
    case Fl.Val.u32{U32{+c0}}:
      Unit{}
    case Fl.Val.word{0n, +c0}:
      Unit{}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      Unit{}
    case Fl.Val.odd{+c0}:
      Unit{}
    case Fl.Val.fun{+c0, +c1}:
      Unit{}
    case Fl.Val.exp{+c0, +c1}:
      Unit{}
    case Fl.Val.nil{}:
      (h, g)
    case Fl.Val.con{+c0, +c1}:
      Unit{}

def two.map.of(vs: Fl.Val, +a: Fl.Val, +s: Nat, +l: Nat, h: Part(a, s, l), g: One.part(vs, s, l)) -> Two.parts(Fl.Val.con{a, vs}, s, l):
  match vs:
    case Fl.Val.lab{+c0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(+c0)}:
      Unit{}
    case Fl.Val.u32{U32{+c0}}:
      Unit{}
    case Fl.Val.word{0n, +c0}:
      Unit{}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      Unit{}
    case Fl.Val.odd{+c0}:
      Unit{}
    case Fl.Val.fun{+c0, +c1}:
      Unit{}
    case Fl.Val.exp{+c0, +c1}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+c0, +c1}:
      two.map.con(c1, a, c0, s, l, h, g)

def two.map(vs: Maybe<&2, Fl.Val>, +a: Fl.Val, +s: Nat, +l: Nat, h: Part(a, s, l), g: One.some(vs, s, l)) -> Two.some(Maybe.map(&2, Fl.Val, Fl.Val, ws => Fl.Val.con{a, ws}, vs), s, l):
  match vs:
    case Some{+ws}:
      two.map.of(ws, a, s, l, h, g)
    case None{}:
      Unit{}

# Pairs
# -----

def tup.a(+a: Fl.Val, +b: Fl.Val, +h: Ss.T(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}) && Re.Val.is_good(b, Re.Place.value{}))) -> Ss.T(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{})):
  +ab = Sg.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), h)
  +t = Sg.and.l(Fl.Val.is_term(a), Fl.Val.is_term(b), Sg.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), ab))
  Sg.and.i(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), t, Sg.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), ab))

def tup.b(+a: Fl.Val, +b: Fl.Val, +h: Ss.T(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}) && Re.Val.is_good(b, Re.Place.value{}))) -> Ss.T(Re.Val.is_good(b, Re.Place.value{})):
  Sg.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), h)

def tup.first(+q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, h: Ss.T(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}))) -> Part(a, Ds.Val.size(Fl.Val.tup{q, a, b}), Gc.Tree.words(Re.Tree.of(Fl.Val.tup{q, a, b}))):
  +x = Gc.Tree.words(Re.Tree.of(a))
  +z = Nat.add(Gc.Tree.words(Re.Tree.of(b)), 0n)
  (h, (K.le.trans(Ds.Val.size(a), Nat.add(Ds.Val.size(a), Ds.Val.size(b)), 1n+Nat.add(Ds.Val.size(a), Ds.Val.size(b)), K.le.add(Ds.Val.size(a), Ds.Val.size(b)), Sg.le.one(Nat.add(Ds.Val.size(a), Ds.Val.size(b)))),
    K.le.trans(x, Nat.add(x, z), 2n+Nat.add(x, z), K.le.add(x, z), L.le.up(2n, Nat.add(x, z)))))

def tup.last.size(+a: Fl.Val, +b: Fl.Val) -> Gc.Le(Ds.Val.size(b), 1n+Nat.add(Ds.Val.size(a), Ds.Val.size(b))):
  L.le.up(1n+Ds.Val.size(a), Ds.Val.size(b))

def tup.last.words(+q: Bk.Quan, +a: Fl.Val, +b: Fl.Val) -> Gc.Le(Gc.Tree.words(Re.Tree.of(b)), Gc.Tree.words(Re.Tree.of(Fl.Val.tup{q, a, b}))):
  +x = Gc.Tree.words(Re.Tree.of(a))
  +y = Gc.Tree.words(Re.Tree.of(b))
  K.le.trans(y, Nat.add(y, 0n), 2n+Nat.add(x, Nat.add(y, 0n)), K.le.add(y, 0n), L.le.up(2n+x, Nat.add(y, 0n)))

# Constructors
# ------------

# the label of a constructor, and a number, have no parts and no words
def part.lab(+k: List<&2, Word(8n)>, +s: Nat, +l: Nat) -> Part(Fl.Val.lab{k}, s, l):
  ({==}, (K.le.of_zero(s), K.le.of_zero(l)))

def part.nat(+n: Nat, +h: Ss.T(Nt.Nat.fits(1n+n)), +s: Nat, +l: Nat) -> Part(Fl.Val.nat{n}, s, l):
  match n:
    case 0n:
      ({==}, (K.le.of_zero(s), K.le.of_zero(l)))
    case 1n+(+p):
      (Sg.fits.less(1n+p, 2n+p, Sg.le.one(1n+p), h), (K.le.of_zero(s), K.le.of_zero(l)))

def part.word(+w: Word(32n), +s: Nat, +l: Nat) -> Part(Fl.Val.word{32n, w}, s, l):
  match w:
    case WCon{+b, +t}:
      ({==}, (K.le.of_zero(s), K.le.of_zero(l)))

# a field of a constructor
def field.good(+a: Fl.Val, +ws: Fl.Val, +h: Ss.T(Re.Val.is_good(Fl.Val.con{a, ws}, Re.Place.fields{}))) -> Ss.T(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{})):
  Sg.and.l(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(ws, Re.Place.fields{}), h)

def Fields.words(vs: Fl.Val) -> Nat:
  Gc.Tree.words(Re.Val.tree(vs, True{}))

def field.first(+a: Fl.Val, +ws: Fl.Val, h: Ss.T(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}))) -> Part(a, Ds.Val.size(Fl.Val.con{a, ws}), Fields.words(Fl.Val.con{a, ws})):
  (h, (K.le.trans(Ds.Val.size(a), Nat.add(Ds.Val.size(a), Ds.Val.size(ws)), 1n+Nat.add(Ds.Val.size(a), Ds.Val.size(ws)), K.le.add(Ds.Val.size(a), Ds.Val.size(ws)), Sg.le.one(Nat.add(Ds.Val.size(a), Ds.Val.size(ws)))),
    K.le.add(Gc.Tree.words(Re.Tree.of(a)), Fields.words(ws))))

def field.next(+f: Fl.Val, +a: Fl.Val, +ws: Fl.Val, h: Part(f, Ds.Val.size(ws), Fields.words(ws))) -> Part(f, Ds.Val.size(Fl.Val.con{a, ws}), Fields.words(Fl.Val.con{a, ws})):
  part.up(f, Ds.Val.size(ws), Fields.words(ws), Ds.Val.size(Fl.Val.con{a, ws}), Fields.words(Fl.Val.con{a, ws}), L.le.up(1n+Ds.Val.size(a), Ds.Val.size(ws)), L.le.up(Gc.Tree.words(Re.Tree.of(a)), Fields.words(ws)), h)

def one.own.con(ws: Fl.Val, +a: Fl.Val, +h: Ss.T(Re.Val.is_good(Fl.Val.con{a, ws}, Re.Place.fields{}))) -> One.part(Fl.Val.con{a, ws}, Ds.Val.size(Fl.Val.con{a, ws}), Fields.words(Fl.Val.con{a, ws})):
  match ws:
    case Fl.Val.lab{+c0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(+c0)}:
      Unit{}
    case Fl.Val.u32{U32{+c0}}:
      Unit{}
    case Fl.Val.word{0n, +c0}:
      Unit{}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      Unit{}
    case Fl.Val.odd{+c0}:
      Unit{}
    case Fl.Val.fun{+c0, +c1}:
      Unit{}
    case Fl.Val.exp{+c0, +c1}:
      Unit{}
    case Fl.Val.nil{}:
      field.first(a, Fl.Val.nil{}, field.good(a, Fl.Val.nil{}, h))
    case Fl.Val.con{+c0, +c1}:
      Unit{}

def one.own(vs: Fl.Val, +h: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> One.part(vs, Ds.Val.size(vs), Fields.words(vs)):
  match vs:
    case Fl.Val.lab{+c0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(+c0)}:
      Unit{}
    case Fl.Val.u32{U32{+c0}}:
      Unit{}
    case Fl.Val.word{0n, +c0}:
      Unit{}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      Unit{}
    case Fl.Val.odd{+c0}:
      Unit{}
    case Fl.Val.fun{+c0, +c1}:
      Unit{}
    case Fl.Val.exp{+c0, +c1}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+c0, +c1}:
      one.own.con(c1, c0, h)

def two.own.con(ws: Fl.Val, +a: Fl.Val, +b: Fl.Val, +h: Ss.T(Re.Val.is_good(Fl.Val.con{a, Fl.Val.con{b, ws}}, Re.Place.fields{}))) ->
  Two.parts(Fl.Val.con{a, Fl.Val.con{b, ws}}, Ds.Val.size(Fl.Val.con{a, Fl.Val.con{b, ws}}), Fields.words(Fl.Val.con{a, Fl.Val.con{b, ws}})):
  match ws:
    case Fl.Val.lab{+c0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(+c0)}:
      Unit{}
    case Fl.Val.u32{U32{+c0}}:
      Unit{}
    case Fl.Val.word{0n, +c0}:
      Unit{}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      Unit{}
    case Fl.Val.odd{+c0}:
      Unit{}
    case Fl.Val.fun{+c0, +c1}:
      Unit{}
    case Fl.Val.exp{+c0, +c1}:
      Unit{}
    case Fl.Val.nil{}:
      (field.first(a, Fl.Val.con{b, Fl.Val.nil{}}, field.good(a, Fl.Val.con{b, Fl.Val.nil{}}, h)), field.next(b, a, Fl.Val.con{b, Fl.Val.nil{}}, field.first(b, Fl.Val.nil{}, field.good(b, Fl.Val.nil{}, Sg.and.r(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(Fl.Val.con{b, Fl.Val.nil{}}, Re.Place.fields{}), h)))))
    case Fl.Val.con{+c0, +c1}:
      Unit{}

def two.own.of(ws: Fl.Val, +a: Fl.Val, +h: Ss.T(Re.Val.is_good(Fl.Val.con{a, ws}, Re.Place.fields{}))) -> Two.parts(Fl.Val.con{a, ws}, Ds.Val.size(Fl.Val.con{a, ws}), Fields.words(Fl.Val.con{a, ws})):
  match ws:
    case Fl.Val.lab{+c0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(+c0)}:
      Unit{}
    case Fl.Val.u32{U32{+c0}}:
      Unit{}
    case Fl.Val.word{0n, +c0}:
      Unit{}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      Unit{}
    case Fl.Val.odd{+c0}:
      Unit{}
    case Fl.Val.fun{+c0, +c1}:
      Unit{}
    case Fl.Val.exp{+c0, +c1}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+c0, +c1}:
      two.own.con(c1, a, c0, h)

# LEMMA: the two fields of a constructor
def two.own(vs: Fl.Val, +h: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Two.parts(vs, Ds.Val.size(vs), Fields.words(vs)):
  match vs:
    case Fl.Val.lab{+c0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(+c0)}:
      Unit{}
    case Fl.Val.u32{U32{+c0}}:
      Unit{}
    case Fl.Val.word{0n, +c0}:
      Unit{}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      Unit{}
    case Fl.Val.odd{+c0}:
      Unit{}
    case Fl.Val.fun{+c0, +c1}:
      Unit{}
    case Fl.Val.exp{+c0, +c1}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+c0, +c1}:
      two.own.of(c1, c0, h)

# LEMMA: the words of the fields vs are words of their constructor
def ctor.le(vs: Fl.Val, +k: List<&2, Word(8n)>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Gc.Le(Fields.words(vs), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, vs}))):
  match vs:
    case Fl.Val.lab{+c0}:
      K.ff(Gc.Le(Fields.words(Fl.Val.lab{c0}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, Fl.Val.lab{c0}}))), good)
    case Fl.Val.rfl{}:
      K.ff(Gc.Le(Fields.words(Fl.Val.rfl{}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, Fl.Val.rfl{}}))), good)
    case Fl.Val.opq{}:
      K.ff(Gc.Le(Fields.words(Fl.Val.opq{}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, Fl.Val.opq{}}))), good)
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      K.ff(Gc.Le(Fields.words(Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}}))), good)
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      K.ff(Gc.Le(Fields.words(Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}}))), good)
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      K.ff(Gc.Le(Fields.words(Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}}))), good)
    case Fl.Val.ctor{+c0, +c1}:
      K.ff(Gc.Le(Fields.words(Fl.Val.ctor{c0, c1}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, Fl.Val.ctor{c0, c1}}))), good)
    case Fl.Val.nat{0n}:
      K.ff(Gc.Le(Fields.words(Fl.Val.nat{0n}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, Fl.Val.nat{0n}}))), good)
    case Fl.Val.nat{1n+(+c0)}:
      K.ff(Gc.Le(Fields.words(Fl.Val.nat{1n+c0}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, Fl.Val.nat{1n+c0}}))), good)
    case Fl.Val.u32{U32{+c0}}:
      K.ff(Gc.Le(Fields.words(Fl.Val.u32{U32{c0}}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, Fl.Val.u32{U32{c0}}}))), good)
    case Fl.Val.word{0n, +c0}:
      K.ff(Gc.Le(Fields.words(Fl.Val.word{0n, c0}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, Fl.Val.word{0n, c0}}))), good)
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      K.ff(Gc.Le(Fields.words(Fl.Val.word{1n+c0, WCon{c1, c2}}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, Fl.Val.word{1n+c0, WCon{c1, c2}}}))), good)
    case Fl.Val.odd{+c0}:
      K.ff(Gc.Le(Fields.words(Fl.Val.odd{c0}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, Fl.Val.odd{c0}}))), good)
    case Fl.Val.fun{+c0, +c1}:
      K.ff(Gc.Le(Fields.words(Fl.Val.fun{c0, c1}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, Fl.Val.fun{c0, c1}}))), good)
    case Fl.Val.exp{+c0, +c1}:
      K.ff(Gc.Le(Fields.words(Fl.Val.exp{c0, c1}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, Fl.Val.exp{c0, c1}}))), good)
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      L.le.up(1n+Gc.Tree.count(Re.Val.tree(c1, True{})), Fields.words(Fl.Val.con{c0, c1}))

def ctor.fields(+vs: Fl.Val, +good: Ss.T(Nat.is_lt(Fl.Val.length(vs), 16n) && Re.Val.is_good(vs, Re.Place.fields{}))) -> Ss.T(Re.Val.is_good(vs, Re.Place.fields{})):
  Sg.and.r(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), good)

# What the pairs hold
# -------------------

def one.end(e: Bool, +s: Nat, +l: Nat) -> One.some(Fl.Fields.end(e), s, l):
  match e:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def two.end(e: Bool, +s: Nat, +l: Nat) -> Two.some(Fl.Fields.end(e), s, l):
  match e:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def one.ctor(e: Bool, +vs: Fl.Val, +s: Nat, +l: Nat, h: One.part(vs, s, l)) -> One.some(Fl.Fields.ctor(e, vs), s, l):
  match e:
    case True{}:
      h
    case False{}:
      Unit{}

def two.ctor(e: Bool, +vs: Fl.Val, +s: Nat, +l: Nat, h: Two.parts(vs, s, l)) -> Two.some(Fl.Fields.ctor(e, vs), s, l):
  match e:
    case True{}:
      h
    case False{}:
      Unit{}

def one.pick(b: Bool, m: Maybe<&2, Fl.Val>, +s: Nat, +l: Nat, h: One.some(m, s, l)) -> One.some(Bool.pick(Maybe<&2, Fl.Val>, b, None{}, m), s, l):
  match b:
    case True{}:
      Unit{}
    case False{}:
      h

def two.pick(b: Bool, m: Maybe<&2, Fl.Val>, +s: Nat, +l: Nat, h: Two.some(m, s, l)) -> Two.some(Bool.pick(Maybe<&2, Fl.Val>, b, None{}, m), s, l):
  match b:
    case True{}:
      Unit{}
    case False{}:
      h

# the constructor k with the fields vs, after its label
def one.label(+k: List<&2, Word(8n)>, +vs: Fl.Val, +p: Nat, +s: Nat, +l: Nat) -> One.some(Ds.Fields.open(Some{Fl.View{k, vs}}, p), s, l):
  one.pick(Ds.View.leaf(Some{Fl.View{k, vs}}), Fl.Fields.view(Some{Fl.View{k, vs}}, p), s, l, one.ctor(Nat.is_lt(Fl.Val.length(vs), p), Fl.Val.con{Fl.Val.lab{k}, vs}, s, l, one.map.of(vs, Fl.Val.lab{k}, s, l, part.lab(k, s, l))))

def two.label(+k: List<&2, Word(8n)>, +vs: Fl.Val, +p: Nat, +s: Nat, +l: Nat, h: One.part(vs, s, l)) -> Two.some(Ds.Fields.open(Some{Fl.View{k, vs}}, p), s, l):
  two.pick(Ds.View.leaf(Some{Fl.View{k, vs}}), Fl.Fields.view(Some{Fl.View{k, vs}}, p), s, l, two.ctor(Nat.is_lt(Fl.Val.length(vs), p), Fl.Val.con{Fl.Val.lab{k}, vs}, s, l, two.map.of(vs, Fl.Val.lab{k}, s, l, part.lab(k, s, l), h)))

# the only field of the constructor k

def own.up(+k: List<&2, Word(8n)>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> One.part(vs, Ds.Val.size(Fl.Val.ctor{k, vs}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, vs}))):
  one.up(vs, Ds.Val.size(vs), Fields.words(vs), Ds.Val.size(Fl.Val.ctor{k, vs}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, vs})), Sg.le.one(Ds.Val.size(vs)), ctor.le(vs, k, good), one.own(vs, good))

# LEMMA: one field in the value b
def one.strict(+p: Nat, b: Fl.Val, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> One.some(Ds.Strict.fields(1n+p, b), Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b))):
  match b:
    case Fl.Val.lab{+c0}:
      one.end(Sd.Name.is_eq(c0, Pg.Program.name.unit()), Ds.Val.size(Fl.Val.lab{c0}), Gc.Tree.words(Re.Tree.of(Fl.Val.lab{c0})))
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      one.map(Ds.Strict.fields(p, c1), c0, Ds.Val.size(Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}), Gc.Tree.words(Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, c0, c1})), tup.first(Bk.Quan.Q1{}, c0, c1, tup.a(c0, c1, good)))
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      one.label(c0, c1, 1n+p, Ds.Val.size(Fl.Val.ctor{c0, c1}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{c0, c1})))
    case Fl.Val.nat{0n}:
      one.label(Nt.Name.zero(), Fl.Val.nil{}, 1n+p, Ds.Val.size(Fl.Val.nat{0n}), Gc.Tree.words(Re.Tree.of(Fl.Val.nat{0n})))
    case Fl.Val.nat{1n+(+c0)}:
      one.label(Nt.Name.succ(), Fl.Val.con{Fl.Val.nat{c0}, Fl.Val.nil{}}, 1n+p, Ds.Val.size(Fl.Val.nat{1n+c0}), Gc.Tree.words(Re.Tree.of(Fl.Val.nat{1n+c0})))
    case Fl.Val.u32{U32{+c0}}:
      one.label(Nt.Name.u32(), Fl.Val.con{Fl.Val.word{32n, c0}, Fl.Val.nil{}}, 1n+p, Ds.Val.size(Fl.Val.u32{U32{c0}}), Gc.Tree.words(Re.Tree.of(Fl.Val.u32{U32{c0}})))
    case Fl.Val.word{0n, +c0}:
      one.label(Pg.Program.name.wnil(), Fl.Val.nil{}, 1n+p, Ds.Val.size(Fl.Val.word{0n, c0}), Gc.Tree.words(Re.Tree.of(Fl.Val.word{0n, c0})))
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      one.label(Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(c1), Fl.Val.con{Fl.Val.word{c0, c2}, Fl.Val.nil{}}}, 1n+p, Ds.Val.size(Fl.Val.word{1n+c0, WCon{c1, c2}}), Gc.Tree.words(Re.Tree.of(Fl.Val.word{1n+c0, WCon{c1, c2}})))
    case Fl.Val.odd{+c0}:
      Unit{}
    case Fl.Val.fun{+c0, +c1}:
      Unit{}
    case Fl.Val.exp{+c0, +c1}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+c0, +c1}:
      Unit{}

# LEMMA: two fields in it
def two.strict(+p: Nat, b: Fl.Val, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> Two.some(Ds.Strict.fields(2n+p, b), Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b))):
  match b:
    case Fl.Val.lab{+c0}:
      two.end(Sd.Name.is_eq(c0, Pg.Program.name.unit()), Ds.Val.size(Fl.Val.lab{c0}), Gc.Tree.words(Re.Tree.of(Fl.Val.lab{c0})))
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      two.map(Ds.Strict.fields(1n+p, c1), c0, Ds.Val.size(Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}), Gc.Tree.words(Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, c0, c1})), tup.first(Bk.Quan.Q1{}, c0, c1, tup.a(c0, c1, good)),
        one.some.up(Ds.Strict.fields(1n+p, c1), Ds.Val.size(c1), Gc.Tree.words(Re.Tree.of(c1)), Ds.Val.size(Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}), Gc.Tree.words(Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, c0, c1})), tup.last.size(c0, c1), tup.last.words(Bk.Quan.Q1{}, c0, c1), one.strict(p, c1, tup.b(c0, c1, good))))
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      two.label(c0, c1, 2n+p, Ds.Val.size(Fl.Val.ctor{c0, c1}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{c0, c1})), own.up(c0, c1, ctor.fields(c1, good)))
    case Fl.Val.nat{0n}:
      two.label(Nt.Name.zero(), Fl.Val.nil{}, 2n+p, Ds.Val.size(Fl.Val.nat{0n}), Gc.Tree.words(Re.Tree.of(Fl.Val.nat{0n})), Unit{})
    case Fl.Val.nat{1n+(+c0)}:
      two.label(Nt.Name.succ(), Fl.Val.con{Fl.Val.nat{c0}, Fl.Val.nil{}}, 2n+p, Ds.Val.size(Fl.Val.nat{1n+c0}), Gc.Tree.words(Re.Tree.of(Fl.Val.nat{1n+c0})), part.nat(c0, good, Ds.Val.size(Fl.Val.nat{1n+c0}), Gc.Tree.words(Re.Tree.of(Fl.Val.nat{1n+c0}))))
    case Fl.Val.u32{U32{+c0}}:
      two.label(Nt.Name.u32(), Fl.Val.con{Fl.Val.word{32n, c0}, Fl.Val.nil{}}, 2n+p, Ds.Val.size(Fl.Val.u32{U32{c0}}), Gc.Tree.words(Re.Tree.of(Fl.Val.u32{U32{c0}})), part.word(c0, Ds.Val.size(Fl.Val.u32{U32{c0}}), Gc.Tree.words(Re.Tree.of(Fl.Val.u32{U32{c0}}))))
    case Fl.Val.word{0n, +c0}:
      two.label(Pg.Program.name.wnil(), Fl.Val.nil{}, 2n+p, Ds.Val.size(Fl.Val.word{0n, c0}), Gc.Tree.words(Re.Tree.of(Fl.Val.word{0n, c0})), Unit{})
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      two.label(Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(c1), Fl.Val.con{Fl.Val.word{c0, c2}, Fl.Val.nil{}}}, 2n+p, Ds.Val.size(Fl.Val.word{1n+c0, WCon{c1, c2}}), Gc.Tree.words(Re.Tree.of(Fl.Val.word{1n+c0, WCon{c1, c2}})), Unit{})
    case Fl.Val.odd{+c0}:
      Unit{}
    case Fl.Val.fun{+c0, +c1}:
      Unit{}
    case Fl.Val.exp{+c0, +c1}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+c0, +c1}:
      Unit{}

# The constructor that is read
# ----------------------------

# f is a field of v
def Field(+f: Fl.Val, +v: Fl.Val) -> Data:
  Gc.And(Ss.T(Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{})), Gc.And(Gc.Le(1n+Ds.Val.size(f), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f)), Gc.Tree.words(Re.Tree.of(v)))))

def field.of(+f: Fl.Val, +v: Fl.Val, +s: Nat, +l: Nat, +hs: Gc.Le(1n+s, Ds.Val.size(v)), +hl: Gc.Le(1n+l, Gc.Tree.words(Re.Tree.of(v))), h: Part(f, s, l)) -> Field(f, v):
  (g, +ab) = h
  (g, (K.le.trans(1n+Ds.Val.size(f), 1n+s, Ds.Val.size(v), K.p2.fst(Gc.Le(Ds.Val.size(f), s), Gc.Le(Gc.Tree.words(Re.Tree.of(f)), l), ab), hs),
    K.le.trans(1n+Gc.Tree.words(Re.Tree.of(f)), 1n+l, Gc.Tree.words(Re.Tree.of(v)), K.p2.snd(Gc.Le(Ds.Val.size(f), s), Gc.Le(Gc.Tree.words(Re.Tree.of(f)), l), ab), hl)))

# the fields of the constructor vs of v, when it has two and yes
def Fields.of(yes: Bool, vs: Fl.Val, +v: Fl.Val) -> Data:
  match yes vs:
    case True{} Fl.Val.con{+a, Fl.Val.con{+b, Fl.Val.nil{}}}:
      Gc.And(Field(a, v), Field(b, v))
    case _ _:
      Unit

# a list or a request
def Is.known(+k: List<&2, Word(8n)>) -> Bool:
  Sd.Name.is_eq(k, Pg.Program.name.con()) || Sd.Name.is_eq(k, Sn.Session.name.do())

def Read.fields(c: Maybe<&2, Fl.View>, +v: Fl.Val) -> Data:
  match c:
    case Some{Fl.View{+k, vs}}:
      Fields.of(Is.known(k), vs, v)
    case None{}:
      Unit

def fields.both(+a: Fl.Val, +b: Fl.Val, +v: Fl.Val, +s: Nat, +l: Nat, +hs: Gc.Le(1n+s, Ds.Val.size(v)), +hl: Gc.Le(1n+l, Gc.Tree.words(Re.Tree.of(v))), h: Gc.And(Part(a, s, l), Part(b, s, l))) -> Gc.And(Field(a, v), Field(b, v)):
  (ha, hb) = h
  (field.of(a, v, s, l, hs, hl, ha), field.of(b, v, s, l, hs, hl, hb))

def fields.two(vs: Fl.Val, +a: Fl.Val, +b: Fl.Val, +v: Fl.Val, +s: Nat, +l: Nat, +hs: Gc.Le(1n+s, Ds.Val.size(v)), +hl: Gc.Le(1n+l, Gc.Tree.words(Re.Tree.of(v))), h: Two.parts(Fl.Val.con{a, Fl.Val.con{b, vs}}, s, l)) -> Fields.of(True{}, Fl.Val.con{a, Fl.Val.con{b, vs}}, v):
  match vs:
    case Fl.Val.lab{+c0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(+c0)}:
      Unit{}
    case Fl.Val.u32{U32{+c0}}:
      Unit{}
    case Fl.Val.word{0n, +c0}:
      Unit{}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      Unit{}
    case Fl.Val.odd{+c0}:
      Unit{}
    case Fl.Val.fun{+c0, +c1}:
      Unit{}
    case Fl.Val.exp{+c0, +c1}:
      Unit{}
    case Fl.Val.nil{}:
      fields.both(a, b, v, s, l, hs, hl, h)
    case Fl.Val.con{+c0, +c1}:
      Unit{}

def fields.one(vs: Fl.Val, +a: Fl.Val, +v: Fl.Val, +s: Nat, +l: Nat, +hs: Gc.Le(1n+s, Ds.Val.size(v)), +hl: Gc.Le(1n+l, Gc.Tree.words(Re.Tree.of(v))), h: Two.parts(Fl.Val.con{a, vs}, s, l)) -> Fields.of(True{}, Fl.Val.con{a, vs}, v):
  match vs:
    case Fl.Val.lab{+c0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(+c0)}:
      Unit{}
    case Fl.Val.u32{U32{+c0}}:
      Unit{}
    case Fl.Val.word{0n, +c0}:
      Unit{}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      Unit{}
    case Fl.Val.odd{+c0}:
      Unit{}
    case Fl.Val.fun{+c0, +c1}:
      Unit{}
    case Fl.Val.exp{+c0, +c1}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+c0, +c1}:
      fields.two(c1, a, c0, v, s, l, hs, hl, h)

def fields.yes(vs: Fl.Val, +v: Fl.Val, +s: Nat, +l: Nat, +hs: Gc.Le(1n+s, Ds.Val.size(v)), +hl: Gc.Le(1n+l, Gc.Tree.words(Re.Tree.of(v))), h: Two.parts(vs, s, l)) -> Fields.of(True{}, vs, v):
  match vs:
    case Fl.Val.lab{+c0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(+c0)}:
      Unit{}
    case Fl.Val.u32{U32{+c0}}:
      Unit{}
    case Fl.Val.word{0n, +c0}:
      Unit{}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      Unit{}
    case Fl.Val.odd{+c0}:
      Unit{}
    case Fl.Val.fun{+c0, +c1}:
      Unit{}
    case Fl.Val.exp{+c0, +c1}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+c0, +c1}:
      fields.one(c1, c0, v, s, l, hs, hl, h)

def fields.if(yes: Bool, +vs: Fl.Val, +v: Fl.Val, h: Fields.of(True{}, vs, v)) -> Fields.of(yes, vs, v):
  match yes:
    case True{}:
      h
    case False{}:
      Unit{}

# the words of the cell of a constructor with a field
def cell.words(+k: List<&2, Word(8n)>, +vs: Fl.Val, +a: Fl.Val) -> Gc.Le(1n+Fields.words(Fl.Val.con{a, vs}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, Fl.Val.con{a, vs}}))):
  L.le.up(Gc.Tree.count(Re.Val.tree(vs, True{})), Fields.words(Fl.Val.con{a, vs}))

def read.ctor(vs: Fl.Val, +k: List<&2, Word(8n)>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Fields.of(Is.known(k), vs, Fl.Val.ctor{k, vs}):
  match vs:
    case Fl.Val.lab{+c0}:
      fields.if(Is.known(k), Fl.Val.lab{c0}, Fl.Val.ctor{k, Fl.Val.lab{c0}}, Unit{})
    case Fl.Val.rfl{}:
      fields.if(Is.known(k), Fl.Val.rfl{}, Fl.Val.ctor{k, Fl.Val.rfl{}}, Unit{})
    case Fl.Val.opq{}:
      fields.if(Is.known(k), Fl.Val.opq{}, Fl.Val.ctor{k, Fl.Val.opq{}}, Unit{})
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      fields.if(Is.known(k), Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}, Fl.Val.ctor{k, Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}}, Unit{})
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      fields.if(Is.known(k), Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}, Fl.Val.ctor{k, Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}}, Unit{})
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      fields.if(Is.known(k), Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}, Fl.Val.ctor{k, Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}}, Unit{})
    case Fl.Val.ctor{+c0, +c1}:
      fields.if(Is.known(k), Fl.Val.ctor{c0, c1}, Fl.Val.ctor{k, Fl.Val.ctor{c0, c1}}, Unit{})
    case Fl.Val.nat{0n}:
      fields.if(Is.known(k), Fl.Val.nat{0n}, Fl.Val.ctor{k, Fl.Val.nat{0n}}, Unit{})
    case Fl.Val.nat{1n+(+c0)}:
      fields.if(Is.known(k), Fl.Val.nat{1n+c0}, Fl.Val.ctor{k, Fl.Val.nat{1n+c0}}, Unit{})
    case Fl.Val.u32{U32{+c0}}:
      fields.if(Is.known(k), Fl.Val.u32{U32{c0}}, Fl.Val.ctor{k, Fl.Val.u32{U32{c0}}}, Unit{})
    case Fl.Val.word{0n, +c0}:
      fields.if(Is.known(k), Fl.Val.word{0n, c0}, Fl.Val.ctor{k, Fl.Val.word{0n, c0}}, Unit{})
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      fields.if(Is.known(k), Fl.Val.word{1n+c0, WCon{c1, c2}}, Fl.Val.ctor{k, Fl.Val.word{1n+c0, WCon{c1, c2}}}, Unit{})
    case Fl.Val.odd{+c0}:
      fields.if(Is.known(k), Fl.Val.odd{c0}, Fl.Val.ctor{k, Fl.Val.odd{c0}}, Unit{})
    case Fl.Val.fun{+c0, +c1}:
      fields.if(Is.known(k), Fl.Val.fun{c0, c1}, Fl.Val.ctor{k, Fl.Val.fun{c0, c1}}, Unit{})
    case Fl.Val.exp{+c0, +c1}:
      fields.if(Is.known(k), Fl.Val.exp{c0, c1}, Fl.Val.ctor{k, Fl.Val.exp{c0, c1}}, Unit{})
    case Fl.Val.nil{}:
      fields.if(Is.known(k), Fl.Val.nil{}, Fl.Val.ctor{k, Fl.Val.nil{}}, Unit{})
    case Fl.Val.con{+c0, +c1}:
      fields.if(Is.known(k), Fl.Val.con{c0, c1}, Fl.Val.ctor{k, Fl.Val.con{c0, c1}}, fields.yes(Fl.Val.con{c0, c1}, Fl.Val.ctor{k, Fl.Val.con{c0, c1}}, Ds.Val.size(Fl.Val.con{c0, c1}), Fields.words(Fl.Val.con{c0, c1}), K.le.refl(1n+Ds.Val.size(Fl.Val.con{c0, c1})), cell.words(k, c1, c0), two.own(Fl.Val.con{c0, c1}, good)))

# the words of a pair past its label
def pair.words(+k: List<&2, Word(8n)>, +b: Fl.Val) -> Gc.Le(1n+Gc.Tree.words(Re.Tree.of(b)), Gc.Tree.words(Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, b}))):
  K.le.trans(Gc.Tree.words(Re.Tree.of(b)), Nat.add(Gc.Tree.words(Re.Tree.of(b)), 0n), 1n+Nat.add(Gc.Tree.words(Re.Tree.of(b)), 0n), K.le.add(Gc.Tree.words(Re.Tree.of(b)), 0n), Sg.le.one(Nat.add(Gc.Tree.words(Re.Tree.of(b)), 0n)))

def read.pairs(F: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, +b: Fl.Val, h: Two.some(F, Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b)))) -> Read.fields(Dr.Pairs(k, F), Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, b}):
  match F:
    case Some{+vs}:
      fields.if(Is.known(k), vs, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, b}, fields.yes(vs, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, b}, Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b)), K.le.refl(1n+Ds.Val.size(b)), pair.words(k, b), h))
    case None{}:
      Unit{}

def read.tup(a: Fl.Val, +b: Fl.Val, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> Read.fields(Dr.Read(Fl.Val.tup{Bk.Quan.Q1{}, a, b}), Fl.Val.tup{Bk.Quan.Q1{}, a, b}):
  match a:
    case Fl.Val.lab{+c0}:
      read.pairs(Ds.Strict.fields(15n, b), c0, b, two.strict(13n, b, good))
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(+c0)}:
      Unit{}
    case Fl.Val.u32{U32{+c0}}:
      Unit{}
    case Fl.Val.word{0n, +c0}:
      Unit{}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      Unit{}
    case Fl.Val.odd{+c0}:
      Unit{}
    case Fl.Val.fun{+c0, +c1}:
      Unit{}
    case Fl.Val.exp{+c0, +c1}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+c0, +c1}:
      Unit{}

# LEMMA: the two fields of a list or a request that v is read as are fields of v
def read.fields(v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Read.fields(Dr.Read(v), v):
  match v:
    case Fl.Val.lab{+c0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      read.tup(c0, c1, tup.b(c0, c1, good))
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      read.ctor(c1, c0, ctor.fields(c1, good))
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(+c0)}:
      Unit{}
    case Fl.Val.u32{U32{+c0}}:
      Unit{}
    case Fl.Val.word{0n, +c0}:
      Unit{}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      Unit{}
    case Fl.Val.odd{+c0}:
      Unit{}
    case Fl.Val.fun{+c0, +c1}:
      Unit{}
    case Fl.Val.exp{+c0, +c1}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+c0, +c1}:
      Unit{}
