# selection: which constructor the last value of a turn is
# ========================================================
#
# The tests of Rt.done and Rt.output, and what Flow reads for each answer.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../shared/wasm/kit.bend as K
import ../../Prims/proofs/kit.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_good.bend as Sg
import ./rt_kit.bend as Rk
import ./done_spec.bend as Ds
import ./done_read.bend as Dr
import ./done_ask.bend as Da
import ./ctor_open.bend as Co

# The fields are good
# -------------------

def shape.fst(-vs: Fl.Val, h: Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), Gc.Le(Fl.Val.length(vs), 15n))) -> Ss.T(Re.Val.is_good(vs, Re.Place.fields{})):
  (g, _) = h
  g

def shape.good(u: Fl.Val, h: Co.Shape(u)) -> Ss.T(Sg.Fields.good(Fl.Val.view(u))):
  match u:
    case Fl.Val.lab{+c0}:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.lab{c0}))), h)
    case Fl.Val.rfl{}:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.rfl{}))), h)
    case Fl.Val.opq{}:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.opq{}))), h)
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}))), h)
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}))), h)
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}))), h)
    case Fl.Val.ctor{+c0, +c1}:
      shape.fst(c1, h)
    case Fl.Val.nat{0n}:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.nat{0n}))), h)
    case Fl.Val.nat{1n+(+c0)}:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.nat{1n+c0}))), h)
    case Fl.Val.u32{U32{+c0}}:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.u32{U32{c0}}))), h)
    case Fl.Val.word{0n, +c0}:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.word{0n, c0}))), h)
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.word{1n+c0, WCon{c1, c2}}))), h)
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.fun{c0, c1}))), h)
    case Fl.Val.exp{+c0, +c1}:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.exp{c0, c1}))), h)
    case Fl.Val.nil{}:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.nil{}))), h)
    case Fl.Val.con{+c0, +c1}:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(Fl.Val.con{c0, c1}))), h)

# LEMMA: so are those of the constructor that v is read as
def read.good(v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Ss.T(Sg.Fields.good(Dr.Read(v))):
  match v:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      shape.good(Ds.Val.strict(Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}), Co.strict.shape(Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}, good))
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      shape.good(Ds.Val.strict(Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}), Co.strict.shape(Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}, good))
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      shape.good(Ds.Val.strict(Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}), Co.strict.shape(Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}, good))
    case Fl.Val.ctor{+c0, +c1}:
      Sg.view.good(Fl.Val.ctor{c0, c1}, good)
    case Fl.Val.nat{0n}:
      Sg.view.good(Fl.Val.nat{0n}, good)
    case Fl.Val.nat{1n+(+c0)}:
      Sg.view.good(Fl.Val.nat{1n+c0}, good)
    case Fl.Val.u32{U32{+c0}}:
      Sg.view.good(Fl.Val.u32{U32{c0}}, good)
    case Fl.Val.word{0n, +c0}:
      Sg.view.good(Fl.Val.word{0n, c0}, good)
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      Sg.view.good(Fl.Val.word{1n+c0, WCon{c1, c2}}, good)
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      {==}

# Lists
# -----

# c is Con with two fields, or Nil, or it is no list
def List.case(+c: Maybe<&2, Fl.View>) -> Data:
  Gc.Alt(Hp.Ex(List<&2, Word(8n)>, k => Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => Gc.And({c == Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, {Sd.Name.is_eq(k, Pg.Program.name.con()) == True{} : Bool})))),
    Gc.And({Co.Is.exact(c, Pg.Program.name.con(), 2n) == False{} : Bool}, Gc.Alt(Gc.And({Co.Is.exact(c, Pg.Program.name.nil(), 0n) == True{} : Bool}, {Dr.List.of(c) == Some{Nil{}} : Maybe<&2, List<&2, Word(8n)>>}),
      Gc.And({Co.Is.exact(c, Pg.Program.name.nil(), 0n) == False{} : Bool}, {Dr.List.of(c) == None{} : Maybe<&2, List<&2, Word(8n)>>}))))

def nil.yes(c: Bool) -> {Dr.List.at(c, True{}, Fl.Val.nil{}) == Some{Nil{}} : Maybe<&2, List<&2, Word(8n)>>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def nil.no(c: Bool) -> {Dr.List.at(c, False{}, Fl.Val.nil{}) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def at.no(z: Bool, +a: Fl.Val, +b: Fl.Val) -> {Dr.List.at(False{}, z, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def at.nil(c: Bool, z: Bool, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(k, Pg.Program.name.con()) == c : Bool}, +f: {Sd.Name.is_eq(k, Pg.Program.name.nil()) == z : Bool}) -> List.case(Some{Fl.View{k, Fl.Val.nil{}}}):
  match z:
    case True{}:
      Inr{(K.and.f(Sd.Name.is_eq(k, Pg.Program.name.con())), Inl{(K.and.i(Sd.Name.is_eq(k, Pg.Program.name.nil()), True{}, f, {==}),
        (%Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.nil()), True{}, f) : {Dr.List.at(Sd.Name.is_eq(k, Pg.Program.name.con()), _, Fl.Val.nil{}) == Some{Nil{}} : Maybe<&2, List<&2, Word(8n)>>}; nil.yes(Sd.Name.is_eq(k, Pg.Program.name.con()))))})}
    case False{}:
      Inr{(K.and.f(Sd.Name.is_eq(k, Pg.Program.name.con())), Inr{((%Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.nil()), False{}, f) : {Bool.and(_, True{}) == False{} : Bool}; {==}),
        (%Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.nil()), False{}, f) : {Dr.List.at(Sd.Name.is_eq(k, Pg.Program.name.con()), _, Fl.Val.nil{}) == None{} : Maybe<&2, List<&2, Word(8n)>>}; nil.no(Sd.Name.is_eq(k, Pg.Program.name.con()))))})}

def at.two(c: Bool, +k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +e: {Sd.Name.is_eq(k, Pg.Program.name.con()) == c : Bool}) -> List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}}):
  match c:
    case True{}:
      Inl{(k, (a, (b, ({==}, e))))}
    case False{}:
      Inr{((%Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.con()), False{}, e) : {Bool.and(_, True{}) == False{} : Bool}; {==}), Inr{(K.and.f(Sd.Name.is_eq(k, Pg.Program.name.nil())),
        (%Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.con()), False{}, e) : {Dr.List.at(_, Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}) == None{} : Maybe<&2, List<&2, Word(8n)>>}; at.no(Sd.Name.is_eq(k, Pg.Program.name.nil()), a, b)))})}

# other fields
def at.other(+k: List<&2, Word(8n)>, +vs: Fl.Val, +h: {Dr.Is.other(vs) == True{} : Bool}, +two: {Nat.is_eq(2n, Fl.Val.length(vs)) == False{} : Bool}, +zero: {Nat.is_eq(0n, Fl.Val.length(vs)) == False{} : Bool}) -> List.case(Some{Fl.View{k, vs}}):
  Inr{((%Equal.sym(Bool, Nat.is_eq(2n, Fl.Val.length(vs)), False{}, two) : {Bool.and(Sd.Name.is_eq(k, Pg.Program.name.con()), _) == False{} : Bool}; K.and.f(Sd.Name.is_eq(k, Pg.Program.name.con()))),
    Inr{((%Equal.sym(Bool, Nat.is_eq(0n, Fl.Val.length(vs)), False{}, zero) : {Bool.and(Sd.Name.is_eq(k, Pg.Program.name.nil()), _) == False{} : Bool}; K.and.f(Sd.Name.is_eq(k, Pg.Program.name.nil()))),
      Equal.sym(Maybe<&2, List<&2, Word(8n)>>, None{}, Dr.List.at(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), vs), Dr.other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), vs, h)))})}

def list.two(ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +good: Ss.T(Re.Val.is_good(ws, Re.Place.fields{}))) -> List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, ws}}}}):
  match ws:
    case Fl.Val.lab{+c0}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.lab{c0}}}}}), good)
    case Fl.Val.rfl{}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.rfl{}}}}}), good)
    case Fl.Val.opq{}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.opq{}}}}}), good)
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}}}}}), good)
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}}}}}), good)
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}}}}}), good)
    case Fl.Val.ctor{+c0, +c1}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.ctor{c0, c1}}}}}), good)
    case Fl.Val.nat{0n}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nat{0n}}}}}), good)
    case Fl.Val.nat{1n+(+c0)}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nat{1n+c0}}}}}), good)
    case Fl.Val.u32{U32{+c0}}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.u32{U32{c0}}}}}}), good)
    case Fl.Val.word{0n, +c0}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.word{0n, c0}}}}}), good)
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.word{1n+c0, WCon{c1, c2}}}}}}), good)
    case Fl.Val.odd{+c0}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.odd{c0}}}}}), good)
    case Fl.Val.fun{+c0, +c1}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.fun{c0, c1}}}}}), good)
    case Fl.Val.exp{+c0, +c1}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.exp{c0, c1}}}}}), good)
    case Fl.Val.nil{}:
      at.two(Sd.Name.is_eq(k, Pg.Program.name.con()), k, a, b, {==})
    case Fl.Val.con{+c0, +c1}:
      at.other(k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.con{c0, c1}}}, {==}, {==}, {==})

def list.one(ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val, +good: Ss.T(Re.Val.is_good(ws, Re.Place.fields{}))) -> List.case(Some{Fl.View{k, Fl.Val.con{a, ws}}}):
  match ws:
    case Fl.Val.lab{+c0}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.lab{c0}}}}), good)
    case Fl.Val.rfl{}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.rfl{}}}}), good)
    case Fl.Val.opq{}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.opq{}}}}), good)
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}}}}), good)
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}}}}), good)
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}}}}), good)
    case Fl.Val.ctor{+c0, +c1}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.ctor{c0, c1}}}}), good)
    case Fl.Val.nat{0n}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.nat{0n}}}}), good)
    case Fl.Val.nat{1n+(+c0)}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.nat{1n+c0}}}}), good)
    case Fl.Val.u32{U32{+c0}}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.u32{U32{c0}}}}}), good)
    case Fl.Val.word{0n, +c0}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.word{0n, c0}}}}), good)
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.word{1n+c0, WCon{c1, c2}}}}}), good)
    case Fl.Val.odd{+c0}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.odd{c0}}}}), good)
    case Fl.Val.fun{+c0, +c1}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.fun{c0, c1}}}}), good)
    case Fl.Val.exp{+c0, +c1}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.exp{c0, c1}}}}), good)
    case Fl.Val.nil{}:
      at.other(k, Fl.Val.con{a, Fl.Val.nil{}}, {==}, {==}, {==})
    case Fl.Val.con{+c0, +c1}:
      list.two(c1, k, a, c0, Rk.field.rest(c0, c1, good))

def list.fields(vs: Fl.Val, +k: List<&2, Word(8n)>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> List.case(Some{Fl.View{k, vs}}):
  match vs:
    case Fl.Val.lab{+c0}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.lab{c0}}}), good)
    case Fl.Val.rfl{}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.rfl{}}}), good)
    case Fl.Val.opq{}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.opq{}}}), good)
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}}}), good)
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}}}), good)
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}}}), good)
    case Fl.Val.ctor{+c0, +c1}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.ctor{c0, c1}}}), good)
    case Fl.Val.nat{0n}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.nat{0n}}}), good)
    case Fl.Val.nat{1n+(+c0)}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.nat{1n+c0}}}), good)
    case Fl.Val.u32{U32{+c0}}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.u32{U32{c0}}}}), good)
    case Fl.Val.word{0n, +c0}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.word{0n, c0}}}), good)
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.word{1n+c0, WCon{c1, c2}}}}), good)
    case Fl.Val.odd{+c0}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.odd{c0}}}), good)
    case Fl.Val.fun{+c0, +c1}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.fun{c0, c1}}}), good)
    case Fl.Val.exp{+c0, +c1}:
      K.ff(List.case(Some{Fl.View{k, Fl.Val.exp{c0, c1}}}), good)
    case Fl.Val.nil{}:
      at.nil(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), k, {==}, {==})
    case Fl.Val.con{+c0, +c1}:
      list.one(c1, k, c0, Rk.field.rest(c0, c1, good))

# LEMMA: one of the three
def list.case(c: Maybe<&2, Fl.View>, +good: Ss.T(Sg.Fields.good(c))) -> List.case(c):
  match c:
    case Some{Fl.View{+k, +vs}}:
      list.fields(vs, k, good)
    case None{}:
      Inr{({==}, Inr{({==}, {==})})}

# the bytes of Con
def con.bytes(+k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +e: {Sd.Name.is_eq(k, Pg.Program.name.con()) == True{} : Bool}) ->
  {Dr.List.of(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}}) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(a), Fs.Val.bytes(b)) : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.con()), True{}, e) : {Dr.List.at(_, Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(a), Fs.Val.bytes(b)) : Maybe<&2, List<&2, Word(8n)>>}
  Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes.con(True{}, Ds.Val.byte(a), Fs.Val.bytes(b)), Dr.List.at(True{}, Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}), Dr.two.fields(True{}, Sd.Name.is_eq(k, Pg.Program.name.nil()), a, b))

# the test of the name j for two fields
def two.exact(+k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +e: {Sd.Name.is_eq(k, j) == True{} : Bool}) -> {Co.Is.exact(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}}, j, 2n) == True{} : Bool}:
  K.and.i(Sd.Name.is_eq(k, j), True{}, e, {==})

# Requests
# --------

# c is Do with two fields, or it is no request
def Ask.case(+c: Maybe<&2, Fl.View>) -> Data:
  Gc.Alt(Hp.Ex(List<&2, Word(8n)>, k => Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => Gc.And({c == Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool})))),
    Gc.And({Co.Is.exact(c, Sn.Session.name.do(), 2n) == False{} : Bool}, {Da.Ask.of(c) == Fs.Turn.none{} : Fs.Turn}))

def if.not(-m: Maybe<&2, List<&2, Word(8n)>>, -b: Fl.Val) -> {Fs.Ask.if(False{}, m, b) == Fs.Turn.none{} : Fs.Turn}:
  {==}

def ask.at(d: Bool, +k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +e: {Sd.Name.is_eq(k, Sn.Session.name.do()) == d : Bool}) -> Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}}):
  match d:
    case True{}:
      Inl{(k, (a, (b, ({==}, e))))}
    case False{}:
      Inr{((%Equal.sym(Bool, Sd.Name.is_eq(k, Sn.Session.name.do()), False{}, e) : {Bool.and(_, True{}) == False{} : Bool}; {==}),
        (%Equal.sym(Bool, Sd.Name.is_eq(k, Sn.Session.name.do()), False{}, e) : {Fs.Ask.if(_, Fs.Val.bytes(a), b) == Fs.Turn.none{} : Fs.Turn}; if.not(Fs.Val.bytes(a), b)))}

def ask.other(+k: List<&2, Word(8n)>, +vs: Fl.Val, +h: {Dr.Is.other(vs) == True{} : Bool}, +two: {Nat.is_eq(2n, Fl.Val.length(vs)) == False{} : Bool}) -> Ask.case(Some{Fl.View{k, vs}}):
  Inr{((%Equal.sym(Bool, Nat.is_eq(2n, Fl.Val.length(vs)), False{}, two) : {Bool.and(Sd.Name.is_eq(k, Sn.Session.name.do()), _) == False{} : Bool}; K.and.f(Sd.Name.is_eq(k, Sn.Session.name.do()))),
    Equal.sym(Fs.Turn, Fs.Turn.none{}, Da.Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), vs), Da.other(Sd.Name.is_eq(k, Sn.Session.name.do()), vs, h)))}

def ask.two(ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +good: Ss.T(Re.Val.is_good(ws, Re.Place.fields{}))) -> Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, ws}}}}):
  match ws:
    case Fl.Val.lab{+c0}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.lab{c0}}}}}), good)
    case Fl.Val.rfl{}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.rfl{}}}}}), good)
    case Fl.Val.opq{}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.opq{}}}}}), good)
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}}}}}), good)
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}}}}}), good)
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}}}}}), good)
    case Fl.Val.ctor{+c0, +c1}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.ctor{c0, c1}}}}}), good)
    case Fl.Val.nat{0n}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nat{0n}}}}}), good)
    case Fl.Val.nat{1n+(+c0)}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nat{1n+c0}}}}}), good)
    case Fl.Val.u32{U32{+c0}}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.u32{U32{c0}}}}}}), good)
    case Fl.Val.word{0n, +c0}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.word{0n, c0}}}}}), good)
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.word{1n+c0, WCon{c1, c2}}}}}}), good)
    case Fl.Val.odd{+c0}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.odd{c0}}}}}), good)
    case Fl.Val.fun{+c0, +c1}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.fun{c0, c1}}}}}), good)
    case Fl.Val.exp{+c0, +c1}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.exp{c0, c1}}}}}), good)
    case Fl.Val.nil{}:
      ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), k, a, b, {==})
    case Fl.Val.con{+c0, +c1}:
      ask.other(k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.con{c0, c1}}}, {==}, {==})

def ask.one(ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val, +good: Ss.T(Re.Val.is_good(ws, Re.Place.fields{}))) -> Ask.case(Some{Fl.View{k, Fl.Val.con{a, ws}}}):
  match ws:
    case Fl.Val.lab{+c0}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.lab{c0}}}}), good)
    case Fl.Val.rfl{}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.rfl{}}}}), good)
    case Fl.Val.opq{}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.opq{}}}}), good)
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}}}}), good)
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}}}}), good)
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}}}}), good)
    case Fl.Val.ctor{+c0, +c1}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.ctor{c0, c1}}}}), good)
    case Fl.Val.nat{0n}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.nat{0n}}}}), good)
    case Fl.Val.nat{1n+(+c0)}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.nat{1n+c0}}}}), good)
    case Fl.Val.u32{U32{+c0}}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.u32{U32{c0}}}}}), good)
    case Fl.Val.word{0n, +c0}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.word{0n, c0}}}}), good)
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.word{1n+c0, WCon{c1, c2}}}}}), good)
    case Fl.Val.odd{+c0}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.odd{c0}}}}), good)
    case Fl.Val.fun{+c0, +c1}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.fun{c0, c1}}}}), good)
    case Fl.Val.exp{+c0, +c1}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.exp{c0, c1}}}}), good)
    case Fl.Val.nil{}:
      ask.other(k, Fl.Val.con{a, Fl.Val.nil{}}, {==}, {==})
    case Fl.Val.con{+c0, +c1}:
      ask.two(c1, k, a, c0, Rk.field.rest(c0, c1, good))

def ask.fields(vs: Fl.Val, +k: List<&2, Word(8n)>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Ask.case(Some{Fl.View{k, vs}}):
  match vs:
    case Fl.Val.lab{+c0}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.lab{c0}}}), good)
    case Fl.Val.rfl{}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.rfl{}}}), good)
    case Fl.Val.opq{}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.opq{}}}), good)
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}}}), good)
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}}}), good)
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}}}), good)
    case Fl.Val.ctor{+c0, +c1}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.ctor{c0, c1}}}), good)
    case Fl.Val.nat{0n}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.nat{0n}}}), good)
    case Fl.Val.nat{1n+(+c0)}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.nat{1n+c0}}}), good)
    case Fl.Val.u32{U32{+c0}}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.u32{U32{c0}}}}), good)
    case Fl.Val.word{0n, +c0}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.word{0n, c0}}}), good)
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.word{1n+c0, WCon{c1, c2}}}}), good)
    case Fl.Val.odd{+c0}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.odd{c0}}}), good)
    case Fl.Val.fun{+c0, +c1}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.fun{c0, c1}}}), good)
    case Fl.Val.exp{+c0, +c1}:
      K.ff(Ask.case(Some{Fl.View{k, Fl.Val.exp{c0, c1}}}), good)
    case Fl.Val.nil{}:
      Inr{(K.and.f(Sd.Name.is_eq(k, Sn.Session.name.do())), {==})}
    case Fl.Val.con{+c0, +c1}:
      ask.one(c1, k, c0, Rk.field.rest(c0, c1, good))

# LEMMA: one of the two
def ask.case(c: Maybe<&2, Fl.View>, +good: Ss.T(Sg.Fields.good(c))) -> Ask.case(c):
  match c:
    case Some{Fl.View{+k, +vs}}:
      ask.fields(vs, k, good)
    case None{}:
      Inr{({==}, {==})}

# the request of Do, which is no list
def do.ask(+k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +e: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}) -> {Da.Ask.of(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}}) == Fs.Ask.if(True{}, Fs.Val.bytes(a), b) : Fs.Turn}:
  %Equal.sym(Bool, Sd.Name.is_eq(k, Sn.Session.name.do()), True{}, e) : {Fs.Ask.if(_, Fs.Val.bytes(a), b) == Fs.Ask.if(True{}, Fs.Val.bytes(a), b) : Fs.Turn}
  {==}

def do.bytes(+k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +e: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}) -> {Dr.List.of(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}}) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(List<&2, Word(8n)>, k, Sn.Session.name.do(), Nm.name.eq(k, Sn.Session.name.do(), e)) : {Dr.List.of(Some{Fl.View{_, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}}) == None{} : Maybe<&2, List<&2, Word(8n)>>}
  {==}
