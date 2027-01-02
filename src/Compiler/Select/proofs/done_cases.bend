# selection: which constructor the last value of a turn is
# ========================================================
#
# The tests of Rt.done and Rt.output, and what Flow reads for each answer.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../../Shared/proofs/kit.bend as K
import ../../Prims/proofs/kit.bend as Nm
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
import ../../../Shared/proofs/split.bend as By
import ./good_list.bend as Gl
import ./terms.bend as Te

# The fields are good
# -------------------

def shape.good(u: Fl.Val, h: Co.Shape(u)) -> K.Yes(Sg.Fields.good(Fl.Val.view(u))):
  match u:
    case Fl.Val.lab{_}:
      Sg.absurd.good(u, h)
    case Fl.Val.rfl{}:
      Sg.absurd.good(u, h)
    case Fl.Val.opq{}:
      Sg.absurd.good(u, h)
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      Sg.absurd.good(u, h)
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      Sg.absurd.good(u, h)
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      Sg.absurd.good(u, h)
    case Fl.Val.ctor{_, +c1}:
      (g, _) = h
      g
    case Fl.Val.nat{0n}:
      Sg.absurd.good(u, h)
    case Fl.Val.nat{1n+(+c0)}:
      Empty.absurd(K.Yes(Sg.Fields.good(Fl.Val.view(Fl.Val.nat{1n+c0}))), h)
    case Fl.Val.u32{U32{_}}:
      Sg.absurd.good(u, h)
    case Fl.Val.word{0n, _}:
      Sg.absurd.good(u, h)
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      Empty.absurd(K.Yes(Sg.Fields.good(Fl.Val.view(Fl.Val.word{1n+c0, WCon{c1, c2}}))), h)
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      Sg.absurd.good(u, h)
    case Fl.Val.exp{_, _}:
      Sg.absurd.good(u, h)
    case Fl.Val.nil{}:
      Sg.absurd.good(u, h)
    case Fl.Val.con{_, _}:
      Sg.absurd.good(u, h)

# LEMMA: so are those of the constructor that v is read as
def read.good(v: Fl.Val, +good: K.Yes(Re.is_good.value(v))) -> K.Yes(Sg.Fields.good(Dr.Read(v))):
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      shape.good(Ds.Val.strict(v), Co.strict.shape(v, good))
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      shape.good(Ds.Val.strict(v), Co.strict.shape(v, good))
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      shape.good(Ds.Val.strict(v), Co.strict.shape(v, good))
    case Fl.Val.ctor{+c0, +c1}:
      Sg.view.good(v, good)
    case Fl.Val.nat{0n}:
      Sg.view.good(v, good)
    case Fl.Val.nat{1n+(+c0)}:
      Sg.view.good(Fl.Val.nat{1n+c0}, good)
    case Fl.Val.u32{U32{+c0}}:
      Sg.view.good(v, good)
    case Fl.Val.word{0n, +c0}:
      Sg.view.good(v, good)
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      Sg.view.good(Fl.Val.word{1n+c0, WCon{c1, c2}}, good)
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

# Lists
# -----

# c is Con with two fields, or Nil, or it is no list
def List.case(+c: Maybe<&2, Fl.View>) -> Data:
  -t1 = Co.Is.exact(c, Pg.Program.name.nil(), 0n)
  Gc.Alt(Hp.Ex(List<&2, Word(8n)>, k => Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => Gc.And({c == Some{Fl.View{k, Te.con.con(a, b)}} : Maybe<&2, Fl.View>}, K.Yes(Te.is_eq.con(k)))))),
    Gc.And(K.No(Co.Is.exact(c, Pg.Program.name.con(), 2n)), Gc.Alt(Gc.And(K.Yes(t1), {Dr.List.of(c) == Some{Nil{}} : Maybe<&2, List<&2, Word(8n)>>}),
      Gc.And(K.No(t1), {Dr.List.of(c) == None{} : Maybe<&2, List<&2, Word(8n)>>}))))

# other fields
def at.other(+k: List<&2, Word(8n)>, +vs: Fl.Val, +h: K.Yes(Dr.Is.other(vs)), +two: K.No(Nat.is_eq(2n, Fl.Val.length(vs))), +zero: K.No(Nat.is_eq(0n, Fl.Val.length(vs)))) -> List.case(Some{Fl.View{k, vs}}):
  +t2 = Te.is_eq.nil(k)
  +t1 = Te.is_eq.con(k)
  Inr{((%Equal.sym(Bool, Nat.is_eq(2n, Fl.Val.length(vs)), False{}, two) : K.No(Bool.and(t1, _)); K.and.f(t1)),
    Inr{((%Equal.sym(Bool, Nat.is_eq(0n, Fl.Val.length(vs)), False{}, zero) : K.No(Bool.and(t2, _)); K.and.f(t2)),
      Equal.sym(Maybe<&2, List<&2, Word(8n)>>, None{}, Dr.List.at(t1, t2, vs), Dr.other(t1, t2, vs, h)))})}

def list.two(+ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +good: K.Yes(Re.is_good.fields(ws))) -> List.case(Some{Fl.View{k, Te.con.con2(a, b, ws)}}):
  Gl.cases(ws => List.case(Some{Fl.View{k, Te.con.con2(a, b, ws)}}), By.bool.of(Te.is_eq.con(k), c => List.case(Some{Fl.View{k, Te.con.con(a, b)}}), +e => Inl{(k, (a, (b, ({==}, e))))}, +e => Inr{((%Equal.sym(Bool, Te.is_eq.con(k), False{}, e) : K.No(Bool.and(_, True{})); {==}), Inr{(K.and.f(Te.is_eq.nil(k)), (%Equal.sym(Bool, Te.is_eq.con(k), False{}, e) : {Dr.List.at(_, Te.is_eq.nil(k), Te.con.con(a, b)) == None{} : Maybe<&2, List<&2, Word(8n)>>}; By.bool(Te.is_eq.nil(k), z => {Dr.List.at(False{}, z, Te.con.con(a, b)) == None{} : Maybe<&2, List<&2, Word(8n)>>}, {==}, {==})))})}), c0 => c1 => _ => at.other(k, Fl.Val.con{a, Te.con.con2(b, c0, c1)}, {==}, {==}, {==}), ws, good)

def list.one(+ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val, +good: K.Yes(Re.is_good.fields(ws))) -> List.case(Some{Fl.View{k, Fl.Val.con{a, ws}}}):
  Gl.cases(ws => List.case(Some{Fl.View{k, Fl.Val.con{a, ws}}}), at.other(k, Fl.Val.con{a, Fl.Val.nil{}}, {==}, {==}, {==}), +c0 => +c1 => +good => list.two(c1, k, a, c0, Gl.field.rest(c0, c1, good)), ws, good)

# LEMMA: one of the three
def list.case(c: Maybe<&2, Fl.View>, +good: K.Yes(Sg.Fields.good(c))) -> List.case(c):
  match c:
    case Some{Fl.View{+k, +vs}}:
      +t2 = Te.is_eq.nil(k)
      +t1 = Te.is_eq.con(k)
      Gl.cases(vs => List.case(Some{Fl.View{k, vs}}), By.bool.of(t2, z => List.case(Some{Fl.View{k, Fl.Val.nil{}}}), +f => Inr{(K.and.f(t1), Inl{(K.and.i(t2, True{}, f, {==}), (%Equal.sym(Bool, t2, True{}, f) : {Dr.List.at(t1, _, Fl.Val.nil{}) == Some{Nil{}} : Maybe<&2, List<&2, Word(8n)>>}; By.bool(t1, c22 => {Dr.List.at(c22, True{}, Fl.Val.nil{}) == Some{Nil{}} : Maybe<&2, List<&2, Word(8n)>>}, {==}, {==})))})}, +f => Inr{(K.and.f(t1), Inr{((%Equal.sym(Bool, t2, False{}, f) : K.No(Bool.and(_, True{})); {==}), (%Equal.sym(Bool, t2, False{}, f) : {Dr.List.at(t1, _, Fl.Val.nil{}) == None{} : Maybe<&2, List<&2, Word(8n)>>}; By.bool(t1, c3 => {Dr.List.at(c3, False{}, Fl.Val.nil{}) == None{} : Maybe<&2, List<&2, Word(8n)>>}, {==}, {==})))})}), +c0 => +c1 => g => list.one(c1, k, c0, Gl.field.rest(c0, c1, g)), vs, good)
    case None{}:
      Inr{({==}, Inr{({==}, {==})})}

# the test of the name j for two fields
def two.exact(+k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +e: K.Yes(Sd.Name.is_eq(k, j))) -> K.Yes(Co.Is.exact(Some{Fl.View{k, Te.con.con(a, b)}}, j, 2n)):
  K.and.i(Sd.Name.is_eq(k, j), True{}, e, {==})

# Requests
# --------

# c is Do with two fields, or it is no request
def Ask.case(+c: Maybe<&2, Fl.View>) -> Data:
  Gc.Alt(Hp.Ex(List<&2, Word(8n)>, k => Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => Gc.And({c == Some{Fl.View{k, Te.con.con(a, b)}} : Maybe<&2, Fl.View>}, K.Yes(Te.is_eq.do(k)))))),
    Gc.And(K.No(Co.Is.exact(c, Sn.Session.name.do(), 2n)), {Da.Ask.of(c) == Fs.Turn.none{} : Fs.Turn}))

def ask.other(+k: List<&2, Word(8n)>, +vs: Fl.Val, +h: K.Yes(Dr.Is.other(vs)), +two: K.No(Nat.is_eq(2n, Fl.Val.length(vs)))) -> Ask.case(Some{Fl.View{k, vs}}):
  Inr{((%Equal.sym(Bool, Nat.is_eq(2n, Fl.Val.length(vs)), False{}, two) : K.No(Bool.and(Te.is_eq.do(k), _)); K.and.f(Te.is_eq.do(k))),
    Equal.sym(Fs.Turn, Fs.Turn.none{}, Da.Ask.at(Te.is_eq.do(k), vs), Da.other(Te.is_eq.do(k), vs, h)))}

def ask.two(+ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +good: K.Yes(Re.is_good.fields(ws))) -> Ask.case(Some{Fl.View{k, Te.con.con2(a, b, ws)}}):
  Gl.cases(ws => Ask.case(Some{Fl.View{k, Te.con.con2(a, b, ws)}}), By.bool.of(Te.is_eq.do(k), d => Ask.case(Some{Fl.View{k, Te.con.con(a, b)}}), +e => Inl{(k, (a, (b, ({==}, e))))}, +e => Inr{((%Equal.sym(Bool, Te.is_eq.do(k), False{}, e) : K.No(Bool.and(_, True{})); {==}), (%Equal.sym(Bool, Te.is_eq.do(k), False{}, e) : {Fs.Ask.if(_, Fs.Val.bytes(a), b) == Fs.Turn.none{} : Fs.Turn}; {==}))}), c0 => c1 => _ => ask.other(k, Fl.Val.con{a, Te.con.con2(b, c0, c1)}, {==}, {==}), ws, good)

def ask.one(+ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val, +good: K.Yes(Re.is_good.fields(ws))) -> Ask.case(Some{Fl.View{k, Fl.Val.con{a, ws}}}):
  Gl.cases(ws => Ask.case(Some{Fl.View{k, Fl.Val.con{a, ws}}}), ask.other(k, Fl.Val.con{a, Fl.Val.nil{}}, {==}, {==}), +c0 => +c1 => +good => ask.two(c1, k, a, c0, Gl.field.rest(c0, c1, good)), ws, good)

# LEMMA: one of the two
def ask.case(c: Maybe<&2, Fl.View>, +good: K.Yes(Sg.Fields.good(c))) -> Ask.case(c):
  match c:
    case Some{Fl.View{+k, +vs}}:
      Gl.cases(vs => Ask.case(Some{Fl.View{k, vs}}), Inr{(K.and.f(Te.is_eq.do(k)), {==})}, +c0 => +c1 => g => ask.one(c1, k, c0, Gl.field.rest(c0, c1, g)), vs, good)
    case None{}:
      Inr{({==}, {==})}

# the bytes of Con
def con.bytes(+k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +e: K.Yes(Sd.Name.is_eq(k, Pg.Program.name.con()))) ->
  {Dr.List.of(Some{Fl.View{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}}}) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(a), Fs.Val.bytes(b)) : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.con()), True{}, e) : {Dr.List.at(_, Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(a), Fs.Val.bytes(b)) : Maybe<&2, List<&2, Word(8n)>>}
  Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes.con(True{}, Ds.Val.byte(a), Fs.Val.bytes(b)), Dr.List.at(True{}, Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}), Dr.two.fields(True{}, Sd.Name.is_eq(k, Pg.Program.name.nil()), a, b))
