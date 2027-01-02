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
import ./good_list.bend as Gl
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_good.bend as Sg
import ./done_spec.bend as Ds
import ./done_read.bend as Dr
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/arith.bend as A
import ../../../Shared/proofs/limits.bend as Slimits
import ./terms.bend as Te
import ../../Build/proofs/terms.bend as Te2

# f is a good value of a term, of at most s parts and l words
def Part(+f: Fl.Val, +s: Nat, +l: Nat) -> Data:
  Gc.And(Re.Yes.is_term(f), Gc.And(Gc.Le(Ds.Val.size(f), s), Gc.Le(Gc.Tree.words(Re.Tree.of(f)), l)))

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

def one.up(ws: Fl.Val, +s: Nat, +l: Nat, +t: Nat, +k: Nat, +hs: Gc.Le(s, t), +hl: Gc.Le(l, k), h: One.part(ws, s, l)) -> One.part(ws, t, k):
  match ws:
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(_)}:
      Unit{}
    case Fl.Val.u32{U32{_}}:
      Unit{}
    case Fl.Val.word{0n, _}:
      Unit{}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+c0, +c1}:
      match c1:
        case Fl.Val.lab{_}:
          Unit{}
        case Fl.Val.rfl{}:
          Unit{}
        case Fl.Val.opq{}:
          Unit{}
        case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
          Unit{}
        case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
          Unit{}
        case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
          Unit{}
        case Fl.Val.ctor{_, _}:
          Unit{}
        case Fl.Val.nat{0n}:
          Unit{}
        case Fl.Val.nat{1n+(_)}:
          Unit{}
        case Fl.Val.u32{U32{_}}:
          Unit{}
        case Fl.Val.word{0n, _}:
          Unit{}
        case Fl.Val.word{1n+(_), WCon{_, _}}:
          Unit{}
        case Fl.Val.odd{_}:
          Unit{}
        case Fl.Val.fun{_, _}:
          Unit{}
        case Fl.Val.exp{_, _}:
          Unit{}
        case Fl.Val.nil{}:
          part.up(c0, s, l, t, k, hs, hl, h)
        case Fl.Val.con{_, _}:
          Unit{}

# the field a before the fields vs
def one.map.of(vs: Fl.Val, +a: Fl.Val, +s: Nat, +l: Nat, h: Part(a, s, l)) -> One.part(Fl.Val.con{a, vs}, s, l):
  match vs:
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(_)}:
      Unit{}
    case Fl.Val.u32{U32{_}}:
      Unit{}
    case Fl.Val.word{0n, _}:
      Unit{}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      h
    case Fl.Val.con{_, _}:
      Unit{}

def two.map.of(vs: Fl.Val, +a: Fl.Val, +s: Nat, +l: Nat, h: Part(a, s, l), g: One.part(vs, s, l)) -> Two.parts(Fl.Val.con{a, vs}, s, l):
  match vs:
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(_)}:
      Unit{}
    case Fl.Val.u32{U32{_}}:
      Unit{}
    case Fl.Val.word{0n, _}:
      Unit{}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+c0, +c1}:
      match c1:
        case Fl.Val.lab{_}:
          Unit{}
        case Fl.Val.rfl{}:
          Unit{}
        case Fl.Val.opq{}:
          Unit{}
        case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
          Unit{}
        case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
          Unit{}
        case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
          Unit{}
        case Fl.Val.ctor{_, _}:
          Unit{}
        case Fl.Val.nat{0n}:
          Unit{}
        case Fl.Val.nat{1n+(_)}:
          Unit{}
        case Fl.Val.u32{U32{_}}:
          Unit{}
        case Fl.Val.word{0n, _}:
          Unit{}
        case Fl.Val.word{1n+(_), WCon{_, _}}:
          Unit{}
        case Fl.Val.odd{_}:
          Unit{}
        case Fl.Val.fun{_, _}:
          Unit{}
        case Fl.Val.exp{_, _}:
          Unit{}
        case Fl.Val.nil{}:
          (h, g)
        case Fl.Val.con{_, _}:
          Unit{}

# Pairs
# -----

def tup.a(+a: Fl.Val, +b: Fl.Val, +h: K.Yes(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.is_good.value(a) && Re.is_good.value(b))) -> Re.Yes.is_term(a):
  +t3 = Fl.Val.is_term(b)
  +t2 = Re.is_good.value(a)
  +t1 = Fl.Val.is_term(a)
  +ab = K.and.l(t1 && t3 && t2, Re.is_good.value(b), h)
  +t = K.and.l(t1, t3, K.and.l(t1 && t3, t2, ab))
  K.and.i(t1, t2, t, K.and.r(t1 && t3, t2, ab))

def tup.b(+a: Fl.Val, +b: Fl.Val, +h: K.Yes(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.is_good.value(a) && Re.is_good.value(b))) -> K.Yes(Re.is_good.value(b)):
  K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.is_good.value(a), Re.is_good.value(b), h)

def tup.first(+q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, h: Re.Yes.is_term(a)) -> Part(a, Ds.Val.size(Fl.Val.tup{q, a, b}), Gc.Tree.words(Re.Tree.of(Fl.Val.tup{q, a, b}))):
  +x = Gc.Tree.words(Re.Tree.of(a))
  +z = Nat.add(Gc.Tree.words(Re.Tree.of(b)), 0n)
  (h, (K.le.trans(Ds.Val.size(a), Nat.add(Ds.Val.size(a), Ds.Val.size(b)), 1n+Nat.add(Ds.Val.size(a), Ds.Val.size(b)), K.le.add(Ds.Val.size(a), Ds.Val.size(b)), A.le.next(Nat.add(Ds.Val.size(a), Ds.Val.size(b)))),
    K.le.trans(x, Nat.add(x, z), 2n+Nat.add(x, z), K.le.add(x, z), L.le.up(2n, Nat.add(x, z)))))

# Constructors
# ------------

# the label of a constructor, and a number, have no parts and no words
def part.lab(+k: List<&2, Word(8n)>, +s: Nat, +l: Nat) -> Part(Fl.Val.lab{k}, s, l):
  ({==}, (K.le.of_zero(s), K.le.of_zero(l)))

def part.nat(+n: Nat, +h: K.Yes(Nt.Nat.fits(1n+n)), +s: Nat, +l: Nat) -> Part(Fl.Val.nat{n}, s, l):
  match n:
    case 0n:
      ({==}, (K.le.of_zero(s), K.le.of_zero(l)))
    case 1n+(+p):
      (Slimits.fits.le(1n+p, 2n+p, A.le.next(1n+p), h), (K.le.of_zero(s), K.le.of_zero(l)))

# a field of a constructor
def field.good(+a: Fl.Val, +ws: Fl.Val, +h: K.Yes(Re.Val.is_good(Fl.Val.con{a, ws}, Re.Place.fields{}))) -> Re.Yes.is_term(a):
  K.and.l(Fl.Val.is_term(a) && Re.is_good.value(a), Re.is_good.fields(ws), h)

def Fields.words(vs: Fl.Val) -> Nat:
  Re.words.tree(vs)

def field.first(+a: Fl.Val, +ws: Fl.Val, h: Re.Yes.is_term(a)) -> Part(a, Ds.Val.size(Fl.Val.con{a, ws}), Fields.words(Fl.Val.con{a, ws})):
  (h, (K.le.trans(Ds.Val.size(a), Nat.add(Ds.Val.size(a), Ds.Val.size(ws)), 1n+Nat.add(Ds.Val.size(a), Ds.Val.size(ws)), K.le.add(Ds.Val.size(a), Ds.Val.size(ws)), A.le.next(Nat.add(Ds.Val.size(a), Ds.Val.size(ws)))),
    K.le.add(Gc.Tree.words(Re.Tree.of(a)), Fields.words(ws))))

def two.own.of(ws: Fl.Val, +a: Fl.Val, +h: K.Yes(Re.Val.is_good(Fl.Val.con{a, ws}, Re.Place.fields{}))) -> Two.parts(Fl.Val.con{a, ws}, Ds.Val.size(Fl.Val.con{a, ws}), Fields.words(Fl.Val.con{a, ws})):
  match ws:
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(_)}:
      Unit{}
    case Fl.Val.u32{U32{_}}:
      Unit{}
    case Fl.Val.word{0n, _}:
      Unit{}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+c0, +c1}:
      match c1:
        case Fl.Val.lab{_}:
          Unit{}
        case Fl.Val.rfl{}:
          Unit{}
        case Fl.Val.opq{}:
          Unit{}
        case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
          Unit{}
        case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
          Unit{}
        case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
          Unit{}
        case Fl.Val.ctor{_, _}:
          Unit{}
        case Fl.Val.nat{0n}:
          Unit{}
        case Fl.Val.nat{1n+(_)}:
          Unit{}
        case Fl.Val.u32{U32{_}}:
          Unit{}
        case Fl.Val.word{0n, _}:
          Unit{}
        case Fl.Val.word{1n+(_), WCon{_, _}}:
          Unit{}
        case Fl.Val.odd{_}:
          Unit{}
        case Fl.Val.fun{_, _}:
          Unit{}
        case Fl.Val.exp{_, _}:
          Unit{}
        case Fl.Val.nil{}:
          +t1: Fl.Val = Fl.Val.con{c0, c1}
          (field.first(a, t1, field.good(a, t1, h)), part.up(c0, Ds.Val.size(t1), Fields.words(t1), Ds.Val.size(Te.con.con2(a, c0, c1)), Fields.words(Te.con.con2(a, c0, c1)), L.le.up(1n+Ds.Val.size(a), Ds.Val.size(t1)), L.le.up(Gc.Tree.words(Re.Tree.of(a)), Fields.words(t1)), field.first(c0, c1, field.good(c0, c1, K.and.r(Fl.Val.is_term(a) && Re.is_good.value(a), Re.Val.is_good(t1, Re.Place.fields{}), h)))))
        case Fl.Val.con{_, _}:
          Unit{}

# LEMMA: the words of the fields vs are words of their constructor
def ctor.le(+vs: Fl.Val, +k: List<&2, Word(8n)>, +good: K.Yes(Re.is_good.fields(vs))) -> Gc.Le(Fields.words(vs), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, vs}))):
  Gl.cases(vs => Gc.Le(Fields.words(vs), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, vs}))), {==}, c0 => +c1 => _ => L.le.up(1n+Re.count.tree(c1), Fields.words(Fl.Val.con{c0, c1})), vs, good)

def ctor.fields(+vs: Fl.Val, +good: K.Yes(Te.is_lt.of2(vs) && Re.is_good.fields(vs))) -> K.Yes(Re.is_good.fields(vs)):
  K.and.r(Te.is_lt.of2(vs), Re.is_good.fields(vs), good)

# the constructor k with the fields vs, after its label
def one.label(+k: List<&2, Word(8n)>, +vs: Fl.Val, +p: Nat, +s: Nat, +l: Nat) -> One.some(Ds.Fields.open(Some{Fl.View{k, vs}}, p), s, l):
  By.bool(Ds.leaf.View(k, vs), b => One.some(Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.view(Some{Fl.View{k, vs}}, p)), s, l), Unit{}, By.bool(Nat.is_lt(Fl.Val.length(vs), p), e => One.some(Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{k}, vs}), s, l), one.map.of(vs, Fl.Val.lab{k}, s, l, part.lab(k, s, l)), Unit{}))

def two.label(+k: List<&2, Word(8n)>, +vs: Fl.Val, +p: Nat, +s: Nat, +l: Nat, h: One.part(vs, s, l)) -> Two.some(Ds.Fields.open(Some{Fl.View{k, vs}}, p), s, l):
  By.bool(Ds.leaf.View(k, vs), b => Two.some(Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.view(Some{Fl.View{k, vs}}, p)), s, l), Unit{}, By.bool(Nat.is_lt(Fl.Val.length(vs), p), e => Two.some(Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{k}, vs}), s, l), two.map.of(vs, Fl.Val.lab{k}, s, l, part.lab(k, s, l), h), Unit{}))

# LEMMA: one field in the value b
def one.strict(+p: Nat, +b: Fl.Val, +good: K.Yes(Re.is_good.value(b))) -> One.some(Ds.Strict.fields(1n+p, b), Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b))):
  match b:
    case Fl.Val.lab{+c0}:
      By.bool(Te2.is_eq.unit(c0), e => One.some(Fl.Fields.end(e), Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b))), Unit{}, Unit{})
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      By.maybe(Fl.Val, Ds.Strict.fields(p, c1), vs => One.some(Maybe.map(&2, Fl.Val, Fl.Val, ws => Fl.Val.con{c0, ws}, vs), Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b))), Unit{}, ws => one.map.of(ws, c0, Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b)), tup.first(Bk.Quan.Q1{}, c0, c1, tup.a(c0, c1, good))))
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      one.label(c0, c1, 1n+p, Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b)))
    case Fl.Val.nat{0n}:
      one.label(Nt.Name.zero(), Fl.Val.nil{}, 1n+p, Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b)))
    case Fl.Val.nat{1n+(+c0)}:
      one.label(Nt.Name.succ(), Te.con.nat(c0), 1n+p, Ds.Val.size(Fl.Val.nat{1n+c0}), Gc.Tree.words(Re.Tree.of(Fl.Val.nat{1n+c0})))
    case Fl.Val.u32{U32{+c0}}:
      one.label(Nt.Name.u32(), Te.con.nil(c0), 1n+p, Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b)))
    case Fl.Val.word{0n, +c0}:
      one.label(Pg.Program.name.wnil(), Fl.Val.nil{}, 1n+p, Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b)))
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      one.label(Pg.Program.name.wcon(), Te.con.bool(c1, c0, c2), 1n+p, Ds.Val.size(Fl.Val.word{1n+c0, WCon{c1, c2}}), Gc.Tree.words(Re.Tree.of(Fl.Val.word{1n+c0, WCon{c1, c2}})))
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

# LEMMA: two fields in it
def two.strict(+p: Nat, +b: Fl.Val, +good: K.Yes(Re.is_good.value(b))) -> Two.some(Ds.Strict.fields(2n+p, b), Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b))):
  match b:
    case Fl.Val.lab{+c0}:
      By.bool(Te2.is_eq.unit(c0), e => Two.some(Fl.Fields.end(e), Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b))), Unit{}, Unit{})
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      By.maybe(Fl.Val, Ds.Strict.fields(1n+p, c1), vs2 => @g: One.some(vs2, Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b))) -> Two.some(Maybe.map(&2, Fl.Val, Fl.Val, ws2 => Fl.Val.con{c0, ws2}, vs2), Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b))), g => Unit{}, ws2 => g => two.map.of(ws2, c0, Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b)), tup.first(Bk.Quan.Q1{}, c0, c1, tup.a(c0, c1, good)), g))(By.maybe(Fl.Val, Ds.Strict.fields(1n+p, c1), ws => @h: One.some(ws, Ds.Val.size(c1), Gc.Tree.words(Re.Tree.of(c1))) -> One.some(ws, Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b))), h => Unit{}, vs => h => one.up(vs, Ds.Val.size(c1), Gc.Tree.words(Re.Tree.of(c1)), Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b)), L.le.up(1n+Ds.Val.size(c0), Ds.Val.size(c1)), (+x = Gc.Tree.words(Re.Tree.of(c0)); +y = Gc.Tree.words(Re.Tree.of(c1)); K.le.trans(y, Nat.add(y, 0n), 2n+Nat.add(x, Nat.add(y, 0n)), K.le.add(y, 0n), L.le.up(2n+x, Nat.add(y, 0n)))), h))(one.strict(p, c1, tup.b(c0, c1, good))))
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      two.label(c0, c1, 2n+p, Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b)), one.up(c1, Ds.Val.size(c1), Fields.words(c1), Ds.Val.size(Fl.Val.ctor{c0, c1}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{c0, c1})), A.le.next(Ds.Val.size(c1)), ctor.le(c1, c0, ctor.fields(c1, good)), {\{Fl.Val.lab: _ => h2 => Unit{}; \{Fl.Val.rfl: h2 => Unit{}; \{Fl.Val.opq: h2 => Unit{}; \{Fl.Val.tup: \{Bk.Quan.Q0: _ => _ => h2 => Unit{}; \{Bk.Quan.Q1: _ => _ => h2 => Unit{}; \{Bk.Quan.Q2: _ => _ => h2 => Unit{}; \{}}}}; \{Fl.Val.ctor: _ => _ => h2 => Unit{}; \{Fl.Val.nat: \{Zero: h2 => Unit{}; \{Succ: _ => h2 => Unit{}; \{}}}; \{Fl.Val.u32: \{U32: _ => h2 => Unit{}; \{}}; \{Fl.Val.word: \{Zero: _ => h2 => Unit{}; \{Succ: _ => \{WCon: _ => _ => h2 => Unit{}; \{}}; \{}}}; \{Fl.Val.odd: _ => h2 => Unit{}; \{Fl.Val.fun: _ => _ => h2 => Unit{}; \{Fl.Val.exp: _ => _ => h2 => Unit{}; \{Fl.Val.nil: h2 => Unit{}; \{Fl.Val.con: +c02 => \{Fl.Val.lab: _ => h2 => Unit{}; \{Fl.Val.rfl: h2 => Unit{}; \{Fl.Val.opq: h2 => Unit{}; \{Fl.Val.tup: \{Bk.Quan.Q0: _ => _ => h2 => Unit{}; \{Bk.Quan.Q1: _ => _ => h2 => Unit{}; \{Bk.Quan.Q2: _ => _ => h2 => Unit{}; \{}}}}; \{Fl.Val.ctor: _ => _ => h2 => Unit{}; \{Fl.Val.nat: \{Zero: h2 => Unit{}; \{Succ: _ => h2 => Unit{}; \{}}}; \{Fl.Val.u32: \{U32: _ => h2 => Unit{}; \{}}; \{Fl.Val.word: \{Zero: _ => h2 => Unit{}; \{Succ: _ => \{WCon: _ => _ => h2 => Unit{}; \{}}; \{}}}; \{Fl.Val.odd: _ => h2 => Unit{}; \{Fl.Val.fun: _ => _ => h2 => Unit{}; \{Fl.Val.exp: _ => _ => h2 => Unit{}; \{Fl.Val.nil: h2 => field.first(c02, Fl.Val.nil{}, field.good(c02, Fl.Val.nil{}, h2)); \{Fl.Val.con: _ => _ => h2 => Unit{}; \{}}}}}}}}}}}}}}; \{}}}}}}}}}}}}}} : @vs22: Fl.Val -> @+h2: K.Yes(Re.is_good.fields(vs22)) -> One.part(vs22, Ds.Val.size(vs22), Fields.words(vs22))}(c1, ctor.fields(c1, good))))
    case Fl.Val.nat{0n}:
      two.label(Nt.Name.zero(), Fl.Val.nil{}, 2n+p, Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b)), Unit{})
    case Fl.Val.nat{1n+(+c0)}:
      two.label(Nt.Name.succ(), Te.con.nat(c0), 2n+p, Ds.Val.size(Fl.Val.nat{1n+c0}), Gc.Tree.words(Re.Tree.of(Fl.Val.nat{1n+c0})), part.nat(c0, good, Ds.Val.size(Fl.Val.nat{1n+c0}), Gc.Tree.words(Re.Tree.of(Fl.Val.nat{1n+c0}))))
    case Fl.Val.u32{U32{+c0}}:
      two.label(Nt.Name.u32(), Te.con.nil(c0), 2n+p, Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b)), {\{WCon: _ => _ => ({==}, (K.le.of_zero(Ds.Val.size(b)), K.le.of_zero(Gc.Tree.words(Re.Tree.of(b))))); \{}} : @+w2: Word(32n) -> Part(Fl.Val.word{32n, w2}, Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b)))}(c0))
    case Fl.Val.word{0n, +c0}:
      two.label(Pg.Program.name.wnil(), Fl.Val.nil{}, 2n+p, Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b)), Unit{})
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      two.label(Pg.Program.name.wcon(), Te.con.bool(c1, c0, c2), 2n+p, Ds.Val.size(Fl.Val.word{1n+c0, WCon{c1, c2}}), Gc.Tree.words(Re.Tree.of(Fl.Val.word{1n+c0, WCon{c1, c2}})), Unit{})
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

# The constructor that is read
# ----------------------------

# f is a field of v
def Field(+f: Fl.Val, +v: Fl.Val) -> Data:
  Gc.And(Re.Yes.is_term(f), Gc.And(Gc.Le(1n+Ds.Val.size(f), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f)), Gc.Tree.words(Re.Tree.of(v)))))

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
  Te.is_eq.con(k) || Te.is_eq.do(k)

def Read.fields(c: Maybe<&2, Fl.View>, +v: Fl.Val) -> Data:
  match c:
    case Some{Fl.View{+k, vs}}:
      Fields.of(Is.known(k), vs, v)
    case None{}:
      Unit

def fields.one(vs: Fl.Val, +a: Fl.Val, +v: Fl.Val, +s: Nat, +l: Nat, +hs: Gc.Le(1n+s, Ds.Val.size(v)), +hl: Gc.Le(1n+l, Gc.Tree.words(Re.Tree.of(v))), h: Two.parts(Fl.Val.con{a, vs}, s, l)) -> Fields.of(True{}, Fl.Val.con{a, vs}, v):
  match vs:
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(_)}:
      Unit{}
    case Fl.Val.u32{U32{_}}:
      Unit{}
    case Fl.Val.word{0n, _}:
      Unit{}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+c0, +c1}:
      match c1:
        case Fl.Val.lab{_}:
          Unit{}
        case Fl.Val.rfl{}:
          Unit{}
        case Fl.Val.opq{}:
          Unit{}
        case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
          Unit{}
        case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
          Unit{}
        case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
          Unit{}
        case Fl.Val.ctor{_, _}:
          Unit{}
        case Fl.Val.nat{0n}:
          Unit{}
        case Fl.Val.nat{1n+(_)}:
          Unit{}
        case Fl.Val.u32{U32{_}}:
          Unit{}
        case Fl.Val.word{0n, _}:
          Unit{}
        case Fl.Val.word{1n+(_), WCon{_, _}}:
          Unit{}
        case Fl.Val.odd{_}:
          Unit{}
        case Fl.Val.fun{_, _}:
          Unit{}
        case Fl.Val.exp{_, _}:
          Unit{}
        case Fl.Val.nil{}:
          (ha, hb) = h
          (field.of(a, v, s, l, hs, hl, ha), field.of(c0, v, s, l, hs, hl, hb))
        case Fl.Val.con{_, _}:
          Unit{}

def fields.yes(vs: Fl.Val, +v: Fl.Val, +s: Nat, +l: Nat, +hs: Gc.Le(1n+s, Ds.Val.size(v)), +hl: Gc.Le(1n+l, Gc.Tree.words(Re.Tree.of(v))), h: Two.parts(vs, s, l)) -> Fields.of(True{}, vs, v):
  match vs:
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(_)}:
      Unit{}
    case Fl.Val.u32{U32{_}}:
      Unit{}
    case Fl.Val.word{0n, _}:
      Unit{}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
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


def read.ctor(vs: Fl.Val, +k: List<&2, Word(8n)>, +good: K.Yes(Re.Val.is_good(vs, Re.Place.fields{}))) -> Fields.of(Is.known(k), vs, Fl.Val.ctor{k, vs}):
  match vs:
    case Fl.Val.lab{+c0}:
      fields.if(Is.known(k), vs, Fl.Val.ctor{k, vs}, Unit{})
    case Fl.Val.rfl{}:
      fields.if(Is.known(k), vs, Fl.Val.ctor{k, vs}, Unit{})
    case Fl.Val.opq{}:
      fields.if(Is.known(k), vs, Fl.Val.ctor{k, vs}, Unit{})
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      fields.if(Is.known(k), vs, Fl.Val.ctor{k, vs}, Unit{})
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      fields.if(Is.known(k), vs, Fl.Val.ctor{k, vs}, Unit{})
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      fields.if(Is.known(k), vs, Fl.Val.ctor{k, vs}, Unit{})
    case Fl.Val.ctor{+c0, +c1}:
      fields.if(Is.known(k), vs, Fl.Val.ctor{k, vs}, Unit{})
    case Fl.Val.nat{0n}:
      fields.if(Is.known(k), vs, Fl.Val.ctor{k, vs}, Unit{})
    case Fl.Val.nat{1n+(+c0)}:
      fields.if(Is.known(k), Fl.Val.nat{1n+c0}, Fl.Val.ctor{k, Fl.Val.nat{1n+c0}}, Unit{})
    case Fl.Val.u32{U32{+c0}}:
      fields.if(Is.known(k), vs, Fl.Val.ctor{k, vs}, Unit{})
    case Fl.Val.word{0n, +c0}:
      fields.if(Is.known(k), vs, Fl.Val.ctor{k, vs}, Unit{})
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      fields.if(Is.known(k), Fl.Val.word{1n+c0, WCon{c1, c2}}, Fl.Val.ctor{k, Fl.Val.word{1n+c0, WCon{c1, c2}}}, Unit{})
    case Fl.Val.odd{+c0}:
      fields.if(Is.known(k), vs, Fl.Val.ctor{k, vs}, Unit{})
    case Fl.Val.fun{+c0, +c1}:
      fields.if(Is.known(k), vs, Fl.Val.ctor{k, vs}, Unit{})
    case Fl.Val.exp{+c0, +c1}:
      fields.if(Is.known(k), vs, Fl.Val.ctor{k, vs}, Unit{})
    case Fl.Val.nil{}:
      fields.if(Is.known(k), vs, Fl.Val.ctor{k, vs}, Unit{})
    case Fl.Val.con{+c0, +c1}:
      fields.if(Is.known(k), vs, Fl.Val.ctor{k, vs}, fields.yes(vs, Fl.Val.ctor{k, vs}, Ds.Val.size(vs), Fields.words(vs), K.le.refl(1n+Ds.Val.size(vs)), L.le.up(Gc.Tree.count(Re.Val.tree(c1, True{})), Fields.words(Fl.Val.con{c0, c1})), {\{Fl.Val.lab: _ => h2 => Unit{}; \{Fl.Val.rfl: h2 => Unit{}; \{Fl.Val.opq: h2 => Unit{}; \{Fl.Val.tup: \{Bk.Quan.Q0: _ => _ => h2 => Unit{}; \{Bk.Quan.Q1: _ => _ => h2 => Unit{}; \{Bk.Quan.Q2: _ => _ => h2 => Unit{}; \{}}}}; \{Fl.Val.ctor: _ => _ => h2 => Unit{}; \{Fl.Val.nat: \{Zero: h2 => Unit{}; \{Succ: _ => h2 => Unit{}; \{}}}; \{Fl.Val.u32: \{U32: _ => h2 => Unit{}; \{}}; \{Fl.Val.word: \{Zero: _ => h2 => Unit{}; \{Succ: _ => \{WCon: _ => _ => h2 => Unit{}; \{}}; \{}}}; \{Fl.Val.odd: _ => h2 => Unit{}; \{Fl.Val.fun: _ => _ => h2 => Unit{}; \{Fl.Val.exp: _ => _ => h2 => Unit{}; \{Fl.Val.nil: h2 => Unit{}; \{Fl.Val.con: c02 => c12 => h2 => two.own.of(c12, c02, h2); \{}}}}}}}}}}}}}} : @vs2: Fl.Val -> @+h2: K.Yes(Re.Val.is_good(vs2, Re.Place.fields{})) -> Two.parts(vs2, Ds.Val.size(vs2), Fields.words(vs2))}(vs, good)))

# LEMMA: the two fields of a list or a request that v is read as are fields of v
def read.fields(v: Fl.Val, +good: K.Yes(Re.is_good.value(v))) -> Read.fields(Dr.Read(v), v):
  match v:
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      Unit{}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      +t2 = Re.Tree.of(c1)
      {\{Fl.Val.lab: +c02 => (+t1: Fl.Val = Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{c02}, c1}; By.maybe(Fl.Val, Ds.Strict.fields(15n, c1), F => @h: Two.some(F, Ds.Val.size(c1), Gc.Tree.words(t2)) -> Read.fields(Dr.Pairs(c02, F), t1), h => Unit{}, +vs => h => fields.if(Is.known(c02), vs, t1, fields.yes(vs, t1, Ds.Val.size(c1), Gc.Tree.words(t2), K.le.refl(1n+Ds.Val.size(c1)), K.le.trans(Gc.Tree.words(t2), Nat.add(Gc.Tree.words(t2), 0n), 1n+Nat.add(Gc.Tree.words(t2), 0n), K.le.add(Gc.Tree.words(t2), 0n), A.le.next(Nat.add(Gc.Tree.words(t2), 0n))), h)))(two.strict(13n, c1, tup.b(c0, c1, good)))); \{Fl.Val.rfl: Unit{}; \{Fl.Val.opq: Unit{}; \{Fl.Val.tup: \{Bk.Quan.Q0: _ => _ => Unit{}; \{Bk.Quan.Q1: _ => _ => Unit{}; \{Bk.Quan.Q2: _ => _ => Unit{}; \{}}}}; \{Fl.Val.ctor: _ => _ => Unit{}; \{Fl.Val.nat: \{Zero: Unit{}; \{Succ: _ => Unit{}; \{}}}; \{Fl.Val.u32: \{U32: _ => Unit{}; \{}}; \{Fl.Val.word: \{Zero: _ => Unit{}; \{Succ: _ => \{WCon: _ => _ => Unit{}; \{}}; \{}}}; \{Fl.Val.odd: _ => Unit{}; \{Fl.Val.fun: _ => _ => Unit{}; \{Fl.Val.exp: _ => _ => Unit{}; \{Fl.Val.nil: Unit{}; \{Fl.Val.con: _ => _ => Unit{}; \{}}}}}}}}}}}}}} : @a2: Fl.Val -> Read.fields(Dr.Read(Te.tup.Q1(a2, c1)), Te.tup.Q1(a2, c1))}(c0)
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      Unit{}
    case Fl.Val.ctor{+c0, +c1}:
      read.ctor(c1, c0, ctor.fields(c1, good))
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+(_)}:
      Unit{}
    case Fl.Val.u32{U32{_}}:
      Unit{}
    case Fl.Val.word{0n, _}:
      Unit{}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}
