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
import ../../Flow/proofs/view.bend as Vf
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_lin.bend as L
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_good.bend as Sg
import ./done_spec.bend as Ds
import ./done_read.bend as Dr
import ../../../Shared/proofs/nums.bend as Nu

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
  Vf.val.at.f(11n, Data, ws, u => One.part(Fl.Val.con{a, u}, t, k), _ => Unit, u => R => One.part(Fl.Val.con{a, u}, s, l) -> R, _ => _ => Unit{}, {==},
    h0 => part.up(a, s, l, t, k, hs, hl, h0))(h)

def one.up(ws: Fl.Val, +s: Nat, +l: Nat, +t: Nat, +k: Nat, +hs: Gc.Le(s, t), +hl: Gc.Le(l, k), h: One.part(ws, s, l)) -> One.part(ws, t, k):
  Vf.val.at.f(12n, Data, ws, u => One.part(u, t, k), _ => Unit, u => R => One.part(u, s, l) -> R, _ => _ => Unit{}, {==},
    c0 => c1 => h0 => one.up.con(c1, c0, s, l, t, k, hs, hl, h0))(h)

def one.some.up(ws: Maybe<&2, Fl.Val>, +s: Nat, +l: Nat, +t: Nat, +k: Nat, +hs: Gc.Le(s, t), +hl: Gc.Le(l, k), h: One.some(ws, s, l)) -> One.some(ws, t, k):
  match ws:
    case Some{+vs}: one.up(vs, s, l, t, k, hs, hl, h)
    case None{}: Unit{}

# the field a before the fields vs
def one.map.of(vs: Fl.Val, +a: Fl.Val, +s: Nat, +l: Nat, h: Part(a, s, l)) -> One.part(Fl.Val.con{a, vs}, s, l):
  Vf.val.at.f(11n, Data, vs, u => One.part(Fl.Val.con{a, u}, s, l), _ => Unit, _ => R => Part(a, s, l) -> R, _ => _ => Unit{}, {==}, h0 => h0)(h)

def one.map(vs: Maybe<&2, Fl.Val>, +a: Fl.Val, +s: Nat, +l: Nat, h: Part(a, s, l)) -> One.some(Maybe.map(&2, Fl.Val, Fl.Val, ws => Fl.Val.con{a, ws}, vs), s, l):
  match vs:
    case Some{+ws}: one.map.of(ws, a, s, l, h)
    case None{}: Unit{}

def two.map.con(vs: Fl.Val, +a: Fl.Val, +b: Fl.Val, +s: Nat, +l: Nat, h: Part(a, s, l), g: One.part(Fl.Val.con{b, vs}, s, l)) -> Two.parts(Fl.Val.con{a, Fl.Val.con{b, vs}}, s, l):
  Vf.val.at.f(11n, Data, vs, u => Two.parts(Fl.Val.con{a, Fl.Val.con{b, u}}, s, l), _ => Unit, u => R => Part(a, s, l) -> One.part(Fl.Val.con{b, u}, s, l) -> R,
    _ => _ => _ => Unit{}, {==}, h0 => g0 => (h0, g0))(h, g)

def two.map.of(vs: Fl.Val, +a: Fl.Val, +s: Nat, +l: Nat, h: Part(a, s, l), g: One.part(vs, s, l)) -> Two.parts(Fl.Val.con{a, vs}, s, l):
  Vf.val.at.f(12n, Data, vs, u => Two.parts(Fl.Val.con{a, u}, s, l), _ => Unit, u => R => Part(a, s, l) -> One.part(u, s, l) -> R,
    _ => _ => _ => Unit{}, {==}, c0 => c1 => h0 => g0 => two.map.con(c1, a, c0, s, l, h0, g0))(h, g)

def two.map(vs: Maybe<&2, Fl.Val>, +a: Fl.Val, +s: Nat, +l: Nat, h: Part(a, s, l), g: One.some(vs, s, l)) -> Two.some(Maybe.map(&2, Fl.Val, Fl.Val, ws => Fl.Val.con{a, ws}, vs), s, l):
  match vs:
    case Some{+ws}: two.map.of(ws, a, s, l, h, g)
    case None{}: Unit{}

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
    case 0n: ({==}, (K.le.of_zero(s), K.le.of_zero(l)))
    case 1n+(+p): (Sg.fits.less(1n+p, 2n+p, Sg.le.one(1n+p), h), (K.le.of_zero(s), K.le.of_zero(l)))

def part.word(+w: Word(Nu.n32()), +s: Nat, +l: Nat) -> Part(Fl.Val.word{Nu.n32(), w}, s, l):
  match w:
    case WCon{+b, +t}: ({==}, (K.le.of_zero(s), K.le.of_zero(l)))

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
  Vf.val.at.f(11n, Data, ws, u => One.part(Fl.Val.con{a, u}, Ds.Val.size(Fl.Val.con{a, u}), Fields.words(Fl.Val.con{a, u})), _ => Unit,
    u => R => @+g: Ss.T(Re.Val.is_good(Fl.Val.con{a, u}, Re.Place.fields{})) -> R, _ => _ => Unit{}, {==},
    g => field.first(a, Fl.Val.nil{}, field.good(a, Fl.Val.nil{}, g)))(h)

def one.own(vs: Fl.Val, +h: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> One.part(vs, Ds.Val.size(vs), Fields.words(vs)):
  Vf.val.at.f(12n, Data, vs, u => One.part(u, Ds.Val.size(u), Fields.words(u)), _ => Unit,
    u => R => @+g: Ss.T(Re.Val.is_good(u, Re.Place.fields{})) -> R, _ => _ => Unit{}, {==},
    c0 => c1 => g => one.own.con(c1, c0, g))(h)

def two.own.con(ws: Fl.Val, +a: Fl.Val, +b: Fl.Val, +h: Ss.T(Re.Val.is_good(Fl.Val.con{a, Fl.Val.con{b, ws}}, Re.Place.fields{}))) ->
  Two.parts(Fl.Val.con{a, Fl.Val.con{b, ws}}, Ds.Val.size(Fl.Val.con{a, Fl.Val.con{b, ws}}), Fields.words(Fl.Val.con{a, Fl.Val.con{b, ws}})):
  Vf.val.at.f(11n, Data, ws, u => Two.parts(Fl.Val.con{a, Fl.Val.con{b, u}}, Ds.Val.size(Fl.Val.con{a, Fl.Val.con{b, u}}), Fields.words(Fl.Val.con{a, Fl.Val.con{b, u}})), _ => Unit,
    u => R => @+g: Ss.T(Re.Val.is_good(Fl.Val.con{a, Fl.Val.con{b, u}}, Re.Place.fields{})) -> R, _ => _ => Unit{}, {==},
    g => (field.first(a, Fl.Val.con{b, Fl.Val.nil{}}, field.good(a, Fl.Val.con{b, Fl.Val.nil{}}, g)), field.next(b, a, Fl.Val.con{b, Fl.Val.nil{}}, field.first(b, Fl.Val.nil{}, field.good(b, Fl.Val.nil{}, Sg.and.r(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(Fl.Val.con{b, Fl.Val.nil{}}, Re.Place.fields{}), g))))))(h)

def two.own.of(ws: Fl.Val, +a: Fl.Val, +h: Ss.T(Re.Val.is_good(Fl.Val.con{a, ws}, Re.Place.fields{}))) -> Two.parts(Fl.Val.con{a, ws}, Ds.Val.size(Fl.Val.con{a, ws}), Fields.words(Fl.Val.con{a, ws})):
  Vf.val.at.f(12n, Data, ws, u => Two.parts(Fl.Val.con{a, u}, Ds.Val.size(Fl.Val.con{a, u}), Fields.words(Fl.Val.con{a, u})), _ => Unit,
    u => R => @+g: Ss.T(Re.Val.is_good(Fl.Val.con{a, u}, Re.Place.fields{})) -> R, _ => _ => Unit{}, {==},
    c0 => c1 => g => two.own.con(c1, a, c0, g))(h)

# LEMMA: the two fields of a constructor
def two.own(vs: Fl.Val, +h: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Two.parts(vs, Ds.Val.size(vs), Fields.words(vs)):
  Vf.val.at.f(12n, Data, vs, u => Two.parts(u, Ds.Val.size(u), Fields.words(u)), _ => Unit,
    u => R => @+g: Ss.T(Re.Val.is_good(u, Re.Place.fields{})) -> R, _ => _ => Unit{}, {==},
    c0 => c1 => g => two.own.of(c1, c0, g))(h)

# LEMMA: the words of the fields vs are words of their constructor
def ctor.le(vs: Fl.Val, +k: List<&2, Word(8n)>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Gc.Le(Fields.words(vs), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, vs}))):
  Vf.val.list_elim(vs, u => Re.Val.is_good(u, Re.Place.fields{}), u => Gc.Le(Fields.words(u), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, u}))), good, {==},
    _ => {==},
    c0 => c1 => _ => L.le.up(1n+Gc.Tree.count(Re.Val.tree(c1, True{})), Fields.words(Fl.Val.con{c0, c1})))

def ctor.fields(+vs: Fl.Val, +good: Ss.T(Nat.is_lt(Fl.Val.length(vs), Nu.n16()) && Re.Val.is_good(vs, Re.Place.fields{}))) -> Ss.T(Re.Val.is_good(vs, Re.Place.fields{})):
  Sg.and.r(Nat.is_lt(Fl.Val.length(vs), Nu.n16()), Re.Val.is_good(vs, Re.Place.fields{}), good)

# What the pairs hold
# -------------------

def one.end(e: Bool, +s: Nat, +l: Nat) -> One.some(Fl.Fields.end(e), s, l):
  match e:
    case True{}: Unit{}
    case False{}: Unit{}

def two.end(e: Bool, +s: Nat, +l: Nat) -> Two.some(Fl.Fields.end(e), s, l):
  match e:
    case True{}: Unit{}
    case False{}: Unit{}

def one.ctor(e: Bool, +vs: Fl.Val, +s: Nat, +l: Nat, h: One.part(vs, s, l)) -> One.some(Fl.Fields.ctor(e, vs), s, l):
  match e:
    case True{}: h
    case False{}: Unit{}

def two.ctor(e: Bool, +vs: Fl.Val, +s: Nat, +l: Nat, h: Two.parts(vs, s, l)) -> Two.some(Fl.Fields.ctor(e, vs), s, l):
  match e:
    case True{}: h
    case False{}: Unit{}

def one.pick(b: Bool, m: Maybe<&2, Fl.Val>, +s: Nat, +l: Nat, h: One.some(m, s, l)) -> One.some(Bool.pick(Maybe<&2, Fl.Val>, b, None{}, m), s, l):
  match b:
    case True{}: Unit{}
    case False{}: h

def two.pick(b: Bool, m: Maybe<&2, Fl.Val>, +s: Nat, +l: Nat, h: Two.some(m, s, l)) -> Two.some(Bool.pick(Maybe<&2, Fl.Val>, b, None{}, m), s, l):
  match b:
    case True{}: Unit{}
    case False{}: h

# the constructor k with the fields vs, after its label
def one.label(+k: List<&2, Word(8n)>, +vs: Fl.Val, +p: Nat, +s: Nat, +l: Nat) -> One.some(Ds.Fields.open(Some{Fl.View{k, vs}}, p), s, l):
  one.pick(Ds.View.leaf(Some{Fl.View{k, vs}}), Fl.Fields.view(Some{Fl.View{k, vs}}, p), s, l, one.ctor(Nat.is_lt(Fl.Val.length(vs), p), Fl.Val.con{Fl.Val.lab{k}, vs}, s, l, one.map.of(vs, Fl.Val.lab{k}, s, l, part.lab(k, s, l))))

def two.label(+k: List<&2, Word(8n)>, +vs: Fl.Val, +p: Nat, +s: Nat, +l: Nat, h: One.part(vs, s, l)) -> Two.some(Ds.Fields.open(Some{Fl.View{k, vs}}, p), s, l):
  two.pick(Ds.View.leaf(Some{Fl.View{k, vs}}), Fl.Fields.view(Some{Fl.View{k, vs}}, p), s, l, two.ctor(Nat.is_lt(Fl.Val.length(vs), p), Fl.Val.con{Fl.Val.lab{k}, vs}, s, l, two.map.of(vs, Fl.Val.lab{k}, s, l, part.lab(k, s, l), h)))

# the only field of the constructor k

def own.up(+k: List<&2, Word(8n)>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> One.part(vs, Ds.Val.size(Fl.Val.ctor{k, vs}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, vs}))):
  one.up(vs, Ds.Val.size(vs), Fields.words(vs), Ds.Val.size(Fl.Val.ctor{k, vs}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, vs})), Sg.le.one(Ds.Val.size(vs)), ctor.le(vs, k, good), one.own(vs, good))

def one.view(m: Maybe<&2, Fl.View>, +p: Nat, +s: Nat, +l: Nat) -> One.some(Ds.Fields.open(m, 1n+p), s, l):
  match m:
    case Some{Fl.View{+c0, +c1}}: one.label(c0, c1, 1n+p, s, l)
    case None{}: Unit{}

def one.tup(+p: Nat, q: Bk.Quan, +c0: Fl.Val, +c1: Fl.Val, +good: Ss.T(Re.Val.is_good(Fl.Val.tup{q, c0, c1}, Re.Place.value{}))) -> One.some(Ds.Strict.fields(1n+p, Fl.Val.tup{q, c0, c1}), Ds.Val.size(Fl.Val.tup{q, c0, c1}), Gc.Tree.words(Re.Tree.of(Fl.Val.tup{q, c0, c1}))):
  match q:
    case Bk.Quan.Q0{}: Unit{}
    case Bk.Quan.Q1{}: one.map(Ds.Strict.fields(p, c1), c0, Ds.Val.size(Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}), Gc.Tree.words(Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, c0, c1})), tup.first(Bk.Quan.Q1{}, c0, c1, tup.a(c0, c1, good)))
    case Bk.Quan.Q2{}: Unit{}

# LEMMA: one field in the value b
def one.strict(+p: Nat, b: Fl.Val, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> One.some(Ds.Strict.fields(1n+p, b), Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b))):
  Vf.val.at.f2(0n, 3n, Maybe<&2, Fl.Val>, b, u => Ds.Strict.fields(1n+p, u), u => Ds.Fields.open(Fl.Val.view(u), 1n+p),
    u => m => @+g: Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> One.some(m, Ds.Val.size(u), Gc.Tree.words(Re.Tree.of(u))),
    u => _ => one.view(Fl.Val.view(u), p, Ds.Val.size(u), Gc.Tree.words(Re.Tree.of(u))), {==},
    c0 => _ => one.end(Sd.Name.is_eq(c0, Pg.Program.name.unit()), Ds.Val.size(Fl.Val.lab{c0}), Gc.Tree.words(Re.Tree.of(Fl.Val.lab{c0}))),
    q => c0 => c1 => g => one.tup(p, q, c0, c1, g))(good)

def View.One(m: Maybe<&2, Fl.View>, +s: Nat, +l: Nat) -> Data:
  match m:
    case Some{Fl.View{_, vs}}: One.part(vs, s, l)
    case None{}: Unit

def two.view(m: Maybe<&2, Fl.View>, +p: Nat, +s: Nat, +l: Nat, h: View.One(m, s, l)) -> Two.some(Ds.Fields.open(m, 2n+p), s, l):
  match m:
    case Some{Fl.View{+c0, +c1}}: two.label(c0, c1, 2n+p, s, l, h)
    case None{}: Unit{}

def view.one.part(b: Fl.Val, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> View.One(Fl.Val.view(b), Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b))):
  match b:
    case Fl.Val.ctor{+c0, +c1}: own.up(c0, c1, ctor.fields(c1, good))
    case Fl.Val.nat{0n}: Unit{}
    case Fl.Val.nat{1n+(+c0)}: part.nat(c0, good, Ds.Val.size(Fl.Val.nat{1n+c0}), Gc.Tree.words(Re.Tree.of(Fl.Val.nat{1n+c0})))
    case Fl.Val.u32{U32{+c0}}: part.word(c0, Ds.Val.size(Fl.Val.u32{U32{c0}}), Gc.Tree.words(Re.Tree.of(Fl.Val.u32{U32{c0}})))
    case Fl.Val.word{0n, _}: Unit{}
    case Fl.Val.word{1n+_, WCon{_, _}}: Unit{}
    case Fl.Val.lab{_}: Unit{}
    case Fl.Val.rfl{}: Unit{}
    case Fl.Val.opq{}: Unit{}
    case Fl.Val.tup{_, _, _}: Unit{}
    case Fl.Val.odd{_}: Unit{}
    case Fl.Val.fun{_, _}: Unit{}
    case Fl.Val.exp{_, _}: Unit{}
    case Fl.Val.nil{}: Unit{}
    case Fl.Val.con{_, _}: Unit{}

def two.tup(+p: Nat, q: Bk.Quan, +c0: Fl.Val, +c1: Fl.Val, +good: Ss.T(Re.Val.is_good(Fl.Val.tup{q, c0, c1}, Re.Place.value{}))) -> Two.some(Ds.Strict.fields(2n+p, Fl.Val.tup{q, c0, c1}), Ds.Val.size(Fl.Val.tup{q, c0, c1}), Gc.Tree.words(Re.Tree.of(Fl.Val.tup{q, c0, c1}))):
  match q:
    case Bk.Quan.Q0{}: Unit{}
    case Bk.Quan.Q1{}:
      two.map(Ds.Strict.fields(1n+p, c1), c0, Ds.Val.size(Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}), Gc.Tree.words(Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, c0, c1})), tup.first(Bk.Quan.Q1{}, c0, c1, tup.a(c0, c1, good)),
        one.some.up(Ds.Strict.fields(1n+p, c1), Ds.Val.size(c1), Gc.Tree.words(Re.Tree.of(c1)), Ds.Val.size(Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}), Gc.Tree.words(Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, c0, c1})), tup.last.size(c0, c1), tup.last.words(Bk.Quan.Q1{}, c0, c1), one.strict(p, c1, tup.b(c0, c1, good))))
    case Bk.Quan.Q2{}: Unit{}

# LEMMA: two fields in it
def two.strict(+p: Nat, b: Fl.Val, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> Two.some(Ds.Strict.fields(2n+p, b), Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b))):
  Vf.val.at.f2(0n, 3n, Maybe<&2, Fl.Val>, b, u => Ds.Strict.fields(2n+p, u), u => Ds.Fields.open(Fl.Val.view(u), 2n+p),
    u => m => @+g: Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> Two.some(m, Ds.Val.size(u), Gc.Tree.words(Re.Tree.of(u))),
    u => g => two.view(Fl.Val.view(u), p, Ds.Val.size(u), Gc.Tree.words(Re.Tree.of(u)), view.one.part(u, g)), {==},
    c0 => _ => two.end(Sd.Name.is_eq(c0, Pg.Program.name.unit()), Ds.Val.size(Fl.Val.lab{c0}), Gc.Tree.words(Re.Tree.of(Fl.Val.lab{c0}))),
    q => c0 => c1 => g => two.tup(p, q, c0, c1, g))(good)

# The constructor that is read
# ----------------------------

# f is a field of v
def Field(+f: Fl.Val, +v: Fl.Val) -> Data:
  Gc.And(Ss.T(Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{})), Gc.And(Gc.Le(1n+Ds.Val.size(f), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f)), Gc.Tree.words(Re.Tree.of(v)))))

def field.of(+f: Fl.Val, +v: Fl.Val, +s: Nat, +l: Nat, +hs: Gc.Le(1n+s, Ds.Val.size(v)), +hl: Gc.Le(1n+l, Gc.Tree.words(Re.Tree.of(v))), h: Part(f, s, l)) -> Field(f, v):
  (g, +ab) = h
  (g, (K.le.trans(1n+Ds.Val.size(f), 1n+s, Ds.Val.size(v), L.fst(Gc.Le(Ds.Val.size(f), s), Gc.Le(Gc.Tree.words(Re.Tree.of(f)), l), ab), hs),
    K.le.trans(1n+Gc.Tree.words(Re.Tree.of(f)), 1n+l, Gc.Tree.words(Re.Tree.of(v)), L.snd(Gc.Le(Ds.Val.size(f), s), Gc.Le(Gc.Tree.words(Re.Tree.of(f)), l), ab), hl)))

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
  Vf.val.at.f(11n, Data, vs, u => Fields.of(True{}, Fl.Val.con{a, Fl.Val.con{b, u}}, v), _ => Unit, u => R => Two.parts(Fl.Val.con{a, Fl.Val.con{b, u}}, s, l) -> R,
    _ => _ => Unit{}, {==}, h0 => fields.both(a, b, v, s, l, hs, hl, h0))(h)

def fields.one(vs: Fl.Val, +a: Fl.Val, +v: Fl.Val, +s: Nat, +l: Nat, +hs: Gc.Le(1n+s, Ds.Val.size(v)), +hl: Gc.Le(1n+l, Gc.Tree.words(Re.Tree.of(v))), h: Two.parts(Fl.Val.con{a, vs}, s, l)) -> Fields.of(True{}, Fl.Val.con{a, vs}, v):
  Vf.val.at.f(12n, Data, vs, u => Fields.of(True{}, Fl.Val.con{a, u}, v), _ => Unit, u => R => Two.parts(Fl.Val.con{a, u}, s, l) -> R,
    _ => _ => Unit{}, {==}, c0 => c1 => h0 => fields.two(c1, a, c0, v, s, l, hs, hl, h0))(h)

def fields.yes(vs: Fl.Val, +v: Fl.Val, +s: Nat, +l: Nat, +hs: Gc.Le(1n+s, Ds.Val.size(v)), +hl: Gc.Le(1n+l, Gc.Tree.words(Re.Tree.of(v))), h: Two.parts(vs, s, l)) -> Fields.of(True{}, vs, v):
  Vf.val.at.f(12n, Data, vs, u => Fields.of(True{}, u, v), _ => Unit, u => R => Two.parts(u, s, l) -> R,
    _ => _ => Unit{}, {==}, c0 => c1 => h0 => fields.one(c1, c0, v, s, l, hs, hl, h0))(h)

def fields.if(yes: Bool, +vs: Fl.Val, +v: Fl.Val, h: Fields.of(True{}, vs, v)) -> Fields.of(yes, vs, v):
  match yes:
    case True{}: h
    case False{}: Unit{}

# the words of the cell of a constructor with a field
def cell.words(+k: List<&2, Word(8n)>, +vs: Fl.Val, +a: Fl.Val) -> Gc.Le(1n+Fields.words(Fl.Val.con{a, vs}), Gc.Tree.words(Re.Tree.of(Fl.Val.ctor{k, Fl.Val.con{a, vs}}))):
  L.le.up(Gc.Tree.count(Re.Val.tree(vs, True{})), Fields.words(Fl.Val.con{a, vs}))

def read.ctor(vs: Fl.Val, +k: List<&2, Word(8n)>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Fields.of(Is.known(k), vs, Fl.Val.ctor{k, vs}):
  Vf.val.at.f(12n, Data, vs, u => Fields.of(True{}, u, Fl.Val.ctor{k, u}), _ => Unit,
    u => R => @+g: Ss.T(Re.Val.is_good(u, Re.Place.fields{})) -> (R -> Fields.of(True{}, u, Fl.Val.ctor{k, u})) -> Fields.of(Is.known(k), u, Fl.Val.ctor{k, u}),
    u => _ => f => fields.if(Is.known(k), u, Fl.Val.ctor{k, u}, f(Unit{})), {==},
    c0 => c1 => g => _ => fields.if(Is.known(k), Fl.Val.con{c0, c1}, Fl.Val.ctor{k, Fl.Val.con{c0, c1}}, fields.yes(Fl.Val.con{c0, c1}, Fl.Val.ctor{k, Fl.Val.con{c0, c1}}, Ds.Val.size(Fl.Val.con{c0, c1}), Fields.words(Fl.Val.con{c0, c1}), K.le.refl(1n+Ds.Val.size(Fl.Val.con{c0, c1})), cell.words(k, c1, c0), two.own(Fl.Val.con{c0, c1}, g))))(good, x => x)

# the words of a pair past its label
def pair.words(+k: List<&2, Word(8n)>, +b: Fl.Val) -> Gc.Le(1n+Gc.Tree.words(Re.Tree.of(b)), Gc.Tree.words(Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, b}))):
  K.le.trans(Gc.Tree.words(Re.Tree.of(b)), Nat.add(Gc.Tree.words(Re.Tree.of(b)), 0n), 1n+Nat.add(Gc.Tree.words(Re.Tree.of(b)), 0n), K.le.add(Gc.Tree.words(Re.Tree.of(b)), 0n), Sg.le.one(Nat.add(Gc.Tree.words(Re.Tree.of(b)), 0n)))

def read.pairs(F: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, +b: Fl.Val, h: Two.some(F, Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b)))) -> Read.fields(Dr.Pairs(k, F), Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, b}):
  match F:
    case Some{+vs}: fields.if(Is.known(k), vs, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, b}, fields.yes(vs, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, b}, Ds.Val.size(b), Gc.Tree.words(Re.Tree.of(b)), K.le.refl(1n+Ds.Val.size(b)), pair.words(k, b), h))
    case None{}: Unit{}

def read.tup(a: Fl.Val, +b: Fl.Val, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> Read.fields(Dr.Read(Fl.Val.tup{Bk.Quan.Q1{}, a, b}), Fl.Val.tup{Bk.Quan.Q1{}, a, b}):
  Vf.val.at.f(0n, Data, a, u => Read.fields(Dr.Read(Fl.Val.tup{Bk.Quan.Q1{}, u, b}), Fl.Val.tup{Bk.Quan.Q1{}, u, b}), _ => Unit,
    _ => R => R, _ => Unit{}, {==},
    c0 => read.pairs(Ds.Strict.fields(15n, b), c0, b, two.strict(13n, b, good)))

# LEMMA: the two fields of a list or a request that v is read as are fields of v
def read.fields(v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Read.fields(Dr.Read(v), v):
  match v:
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}: read.tup(c0, c1, tup.b(c0, c1, good))
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}: Unit{}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}: Unit{}
    case Fl.Val.ctor{+c0, +c1}: read.ctor(c1, c0, ctor.fields(c1, good))
    case Fl.Val.nat{0n}: Unit{}
    case Fl.Val.nat{1n+_}: Unit{}
    case Fl.Val.u32{U32{_}}: Unit{}
    case Fl.Val.word{0n, _}: Unit{}
    case Fl.Val.word{1n+_, WCon{_, _}}: Unit{}
    case Fl.Val.lab{_}: Unit{}
    case Fl.Val.rfl{}: Unit{}
    case Fl.Val.opq{}: Unit{}
    case Fl.Val.odd{_}: Unit{}
    case Fl.Val.fun{_, _}: Unit{}
    case Fl.Val.exp{_, _}: Unit{}
    case Fl.Val.nil{}: Unit{}
    case Fl.Val.con{_, _}: Unit{}
