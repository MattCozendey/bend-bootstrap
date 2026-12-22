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
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_lin.bend as L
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
  (g, (K.le.trans(Ds.Val.size(f), s, t, L.fst(Gc.Le(Ds.Val.size(f), s), Gc.Le(Gc.Tree.words(Re.Tree.of(f)), l), ab), hs),
    K.le.trans(Gc.Tree.words(Re.Tree.of(f)), l, k, L.snd(Gc.Le(Ds.Val.size(f), s), Gc.Le(Gc.Tree.words(Re.Tree.of(f)), l), ab), hl)))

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

# the words and the parts of a pair
def tup.words(+q: Bk.Quan, +a: Fl.Val, +b: Fl.Val) -> {Nat.add(2n, Nat.add(Gc.Tree.words(Re.Tree.of(a)), Nat.add(Gc.Tree.words(Re.Tree.of(b)), 0n))) == Gc.Tree.words(Re.Tree.of(Fl.Val.tup{q, a, b})) : Nat}:
  {==}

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

# the words of the fields are words of the constructor
def ctor.words(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, h: {n == Gc.Tree.count(xs) : Nat}, z: {Nat.is_eq(n, 0n) == False{} : Bool}) -> Gc.Le(1n+Gc.Tree.words(xs), Gc.Tree.words(Re.Ctor.tree(n, k, d, xs))):
  match n:
    case 0n:
      K.ft(Gc.Le(1n+Gc.Tree.words(xs), Gc.Tree.words(Re.Ctor.tree(0n, k, d, xs))), z)
    case 1n+(+p):
      %h : Gc.Le(1n+Gc.Tree.words(xs), Nat.add(_, Gc.Tree.words(xs)))
      L.le.up(p, Gc.Tree.words(xs))
