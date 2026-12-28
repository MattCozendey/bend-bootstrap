# selection: the request that is read in the last value of a turn
# ==============================================================
#
# Flow reads Do{req, k} in the pairs of a value (Val.ask). It is the constructor that
# Rt.strict reads (done_read.bend).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./done_spec.bend as Ds
import ./done_read.bend as Dr

# Lists
# -----

# vs ends like a list
def Is.list(vs: Fl.Val) -> Bool:
  match vs:
    case Fl.Val.con{_, w}:
      Is.list(w)
    case Fl.Val.nil{}:
      True{}
    case _:
      False{}

def list.of(vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Ss.T(Is.list(vs)):
  match vs:
    case Fl.Val.lab{+c0}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.rfl{}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.opq{}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.ctor{+c0, +c1}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.nat{0n}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.nat{1n+(+c0)}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.u32{U32{+c0}}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.word{0n, +c0}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.odd{+c0}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.fun{+c0, +c1}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.exp{+c0, +c1}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      list.of(c1, K.and.r(Fl.Val.is_term(c0) && Re.Val.is_good(c0, Re.Place.value{}), Re.Val.is_good(c1, Re.Place.fields{}), good))

# Requests
# --------

# the request with the fields vs; yes: the constructor is Do
def Ask.at(yes: Bool, vs: Fl.Val) -> Fs.Turn:
  match vs:
    case Fl.Val.con{req, Fl.Val.con{+f, Fl.Val.nil{}}}:
      Fs.Ask.if(yes, Fs.Val.bytes(req), f)
    case _:
      Fs.Turn.none{}

def Ask.of(c: Maybe<&2, Fl.View>) -> Fs.Turn:
  match c:
    case Some{Fl.View{+k, vs}}:
      Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), vs)
    case None{}:
      Fs.Turn.none{}

def last(-yes: Bool, +a: Fl.Val, +b: Fl.Val, v: Fl.Val, h: {Dr.Is.last(v) == True{} : Bool}) -> {Fs.Turn.none{} == Ask.at(yes, Fl.Val.con{a, Fl.Val.con{b, v}}) : Fs.Turn}:
  match v:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      K.ff({Fs.Turn.none{} == Ask.at(yes, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}) : Fs.Turn}, h)
    case Fl.Val.con{+c0, +c1}:
      {==}

def rest(-yes: Bool, +a: Fl.Val, v: Fl.Val, h: {Dr.Is.rest(v) == True{} : Bool}) -> {Fs.Turn.none{} == Ask.at(yes, Fl.Val.con{a, v}) : Fs.Turn}:
  match v:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      last(yes, a, c0, c1, h)

# other fields are no request
def other(-yes: Bool, v: Fl.Val, h: {Dr.Is.other(v) == True{} : Bool}) -> {Fs.Turn.none{} == Ask.at(yes, v) : Fs.Turn}:
  match v:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      rest(yes, c0, c1, h)

def if.yes(yes: Bool, -bs: Maybe<&2, List<&2, Word(8n)>>, -f: Fl.Val) -> {Fs.Ask.if(Bool.and(yes, True{}), bs, f) == Fs.Ask.if(yes, bs, f) : Fs.Turn}:
  match yes:
    case True{}:
      {==}
    case False{}:
      {==}

def if.no(yes: Bool, -bs: Maybe<&2, List<&2, Word(8n)>>, -f: Fl.Val) -> {Fs.Ask.if(Bool.and(yes, False{}), bs, f) == Fs.Turn.none{} : Fs.Turn}:
  match yes:
    case True{}:
      {==}
    case False{}:
      {==}

def if.none(yes: Bool, -f: Fl.Val) -> {Fs.Ask.if(Bool.and(yes, True{}), None{}, f) == Fs.Turn.none{} : Fs.Turn}:
  match yes:
    case True{}:
      {==}
    case False{}:
      {==}

# Pairs
# -----

# the second component of a pair
def tup.b(+a: Fl.Val, +b: Fl.Val, +good: Ss.T(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}) && Re.Val.is_good(b, Re.Place.value{}))) -> Ss.T(Re.Val.is_good(b, Re.Place.value{})):
  K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), good)

def Got(+k: List<&2, Word(8n)>, F: Maybe<&2, Fl.Val>) -> Fs.Turn:
  Ask.of(Dr.Pairs(k, F))

def more.map(F: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val, +z: Fl.Val) ->
  {Fs.Turn.none{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{z, vs}, F)))) : Fs.Turn}:
  match F:
    case Some{+vs}:
      other(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{x, Fl.Val.con{y, Fl.Val.con{z, vs}}}, {==})
    case None{}:
      {==}

# the constructor j with the fields ws after the pairs of x and y, of x, or of none
def more.ctor(e: Bool, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val, +j: List<&2, Word(8n)>, +ws: Fl.Val) ->
  {Fs.Turn.none{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, ws})))) : Fs.Turn}:
  match e:
    case True{}:
      other(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{x, Fl.Val.con{y, Fl.Val.con{Fl.Val.lab{j}, ws}}}, {==})
    case False{}:
      {==}

def two.ctor(e: Bool, +k: List<&2, Word(8n)>, +x: Fl.Val, +j: List<&2, Word(8n)>, +y: Fl.Val, +ws: Fl.Val) ->
  {Fs.Turn.none{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}))) : Fs.Turn}:
  match e:
    case True{}:
      other(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}}, {==})
    case False{}:
      {==}

def one.ctor(e: Bool, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val, +z: Fl.Val, +ws: Fl.Val) -> {Fs.Turn.none{} == Got(k, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, Fl.Val.con{z, ws}}})) : Fs.Turn}:
  match e:
    case True{}:
      other(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, Fl.Val.con{z, ws}}}, {==})
    case False{}:
      {==}

# the pairs end with a label, which may be ()
def end.zero(e: Bool, +k: List<&2, Word(8n)>) -> {Fs.Turn.none{} == Got(k, Fl.Fields.end(e)) : Fs.Turn}:
  match e:
    case True{}:
      {==}
    case False{}:
      {==}

def end.one(e: Bool, +k: List<&2, Word(8n)>, +x: Fl.Val) -> {Fs.Turn.none{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Fl.Fields.end(e))) : Fs.Turn}:
  match e:
    case True{}:
      {==}
    case False{}:
      {==}

def end.two(e: Bool, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val) -> {Fs.Ask.if(Bool.and(Sd.Name.is_eq(k, Sn.Session.name.do()), e), Fs.Val.bytes(x), y) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Fl.Fields.end(e)))) : Fs.Turn}:
  match e:
    case True{}:
      if.yes(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.bytes(x), y)
    case False{}:
      if.no(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.bytes(x), y)

def pairs.two(b: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val) -> {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{y, b}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Ds.Strict.fields(13n, b)))) : Fs.Turn}:
  match b:
    case Fl.Val.lab{+c0}:
      end.two(Sd.Name.is_eq(c0, Pg.Program.name.unit()), k, x, y)
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      more.map(Ds.Strict.fields(12n, c1), k, x, y, c0)
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      %Dr.open.ctor(Ds.View.leaf(Some{Fl.View{c0, c1}}), Nat.is_lt(Fl.Val.length(c1), 13n), Fl.Val.con{Fl.Val.lab{c0}, c1}) : {Fs.Turn.none{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, _))) : Fs.Turn}
      more.ctor(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{c0, c1}})), Nat.is_lt(Fl.Val.length(c1), 13n)), k, x, y, c0, c1)
    case Fl.Val.nat{0n}:
      more.ctor(True{}, k, x, y, Nt.Name.zero(), Fl.Val.nil{})
    case Fl.Val.nat{1n+(+c0)}:
      more.ctor(True{}, k, x, y, Nt.Name.succ(), Fl.Val.con{Fl.Val.nat{c0}, Fl.Val.nil{}})
    case Fl.Val.u32{U32{+c0}}:
      more.ctor(True{}, k, x, y, Nt.Name.u32(), Fl.Val.con{Fl.Val.word{32n, c0}, Fl.Val.nil{}})
    case Fl.Val.word{0n, +c0}:
      more.ctor(True{}, k, x, y, Pg.Program.name.wnil(), Fl.Val.nil{})
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      more.ctor(True{}, k, x, y, Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(c1), Fl.Val.con{Fl.Val.word{c0, c2}, Fl.Val.nil{}}})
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

def ctor.one(ws: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val, +j: List<&2, Word(8n)>, list: Ss.T(Is.list(ws))) ->
  {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(ws)}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n))) : Fs.Turn}:
  match ws:
    case Fl.Val.lab{+c0}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(Fl.Val.lab{c0})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, Fl.Val.lab{c0}}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.rfl{}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(Fl.Val.rfl{})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, Fl.Val.rfl{}}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.opq{}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(Fl.Val.opq{})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, Fl.Val.opq{}}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(Fl.Val.tup{Bk.Quan.Q0{}, c0, c1})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(Fl.Val.tup{Bk.Quan.Q1{}, c0, c1})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(Fl.Val.tup{Bk.Quan.Q2{}, c0, c1})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.ctor{+c0, +c1}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(Fl.Val.ctor{c0, c1})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, Fl.Val.ctor{c0, c1}}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.nat{0n}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(Fl.Val.nat{0n})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, Fl.Val.nat{0n}}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.nat{1n+(+c0)}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(Fl.Val.nat{1n+c0})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, Fl.Val.nat{1n+c0}}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.u32{U32{+c0}}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(Fl.Val.u32{U32{c0}})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, Fl.Val.u32{U32{c0}}}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.word{0n, +c0}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(Fl.Val.word{0n, c0})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, Fl.Val.word{0n, c0}}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(Fl.Val.word{1n+c0, WCon{c1, c2}})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, Fl.Val.word{1n+c0, WCon{c1, c2}}}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.odd{+c0}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(Fl.Val.odd{c0})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, Fl.Val.odd{c0}}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.fun{+c0, +c1}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(Fl.Val.fun{c0, c1})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, Fl.Val.fun{c0, c1}}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.exp{+c0, +c1}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(Fl.Val.exp{c0, c1})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, Fl.Val.exp{c0, c1}}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.nil{}:
      if.yes(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.bytes(x), Fl.Val.lab{j})
    case Fl.Val.con{+c0, +c1}:
      %Dr.open.ctor(Ds.View.leaf(Some{Fl.View{j, Fl.Val.con{c0, c1}}}), Nat.is_lt(1n+Fl.Val.length(c1), 14n), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{c0, c1}}) : {Fs.Turn.none{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, _)) : Fs.Turn}
      two.ctor(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{j, Fl.Val.con{c0, c1}}})), Nat.is_lt(1n+Fl.Val.length(c1), 14n)), k, x, j, c0, c1)

def pairs.one(b: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Fs.Val.live(b)) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Strict.fields(14n, b))) : Fs.Turn}:
  match b:
    case Fl.Val.lab{+c0}:
      end.one(Sd.Name.is_eq(c0, Pg.Program.name.unit()), k, x)
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      pairs.two(c1, k, x, c0)
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      ctor.one(c1, k, x, c0, list.of(c1, K.and.r(Nat.is_lt(Fl.Val.length(c1), 16n), Re.Val.is_good(c1, Re.Place.fields{}), good)))
    case Fl.Val.nat{0n}:
      ctor.one(Fl.Val.nil{}, k, x, Nt.Name.zero(), {==})
    case Fl.Val.nat{1n+(+c0)}:
      ctor.one(Fl.Val.con{Fl.Val.nat{c0}, Fl.Val.nil{}}, k, x, Nt.Name.succ(), {==})
    case Fl.Val.u32{U32{+c0}}:
      ctor.one(Fl.Val.con{Fl.Val.word{32n, c0}, Fl.Val.nil{}}, k, x, Nt.Name.u32(), {==})
    case Fl.Val.word{0n, +c0}:
      ctor.one(Fl.Val.nil{}, k, x, Pg.Program.name.wnil(), {==})
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      ctor.one(Fl.Val.con{Fl.Val.bool(c1), Fl.Val.con{Fl.Val.word{c0, c2}, Fl.Val.nil{}}}, k, x, Pg.Program.name.wcon(), {==})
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

# a constructor of one field right after the label; b: it is a leaf of an array
def rest.other(b: Bool, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val, +ws: Fl.Val, h: {Dr.Is.last(ws) == True{} : Bool}) -> {Fs.Ask.if(Bool.and(Sd.Name.is_eq(k, Sn.Session.name.do()), True{}), None{}, y) == Got(k, Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(True{}, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}))) : Fs.Turn}:
  match b:
    case True{}:
      if.none(Sd.Name.is_eq(k, Sn.Session.name.do()), y)
    case False{}:
      Equal.trans(Fs.Turn, Fs.Ask.if(Bool.and(Sd.Name.is_eq(k, Sn.Session.name.do()), True{}), None{}, y), Fs.Turn.none{}, Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}), if.none(Sd.Name.is_eq(k, Sn.Session.name.do()), y), other(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}, h))

def rest.nil(b: Bool, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val) -> {Fs.Ask.if(Bool.and(Sd.Name.is_eq(k, Sn.Session.name.do()), True{}), None{}, y) == Got(k, Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(True{}, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, Fl.Val.nil{}}}))) : Fs.Turn}:
  match b:
    case True{}:
      if.none(Sd.Name.is_eq(k, Sn.Session.name.do()), y)
    case False{}:
      if.yes(Sd.Name.is_eq(k, Sn.Session.name.do()), None{}, y)

def ctor.rest(ws: Fl.Val, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val) ->
  {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.lab{j}, Some{Fs.Live{y, Fl.Val.chain(ws)}}) == Got(k, Ds.Fields.open(Some{Fl.View{j, Fl.Val.con{y, ws}}}, 15n)) : Fs.Turn}:
  match ws:
    case Fl.Val.lab{+c0}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.lab{c0}, {==})
    case Fl.Val.rfl{}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.rfl{}, {==})
    case Fl.Val.opq{}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.opq{}, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}, {==})
    case Fl.Val.ctor{+c0, +c1}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.ctor{c0, c1}, {==})
    case Fl.Val.nat{0n}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.nat{0n}, {==})
    case Fl.Val.nat{1n+(+c0)}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.nat{1n+c0}, {==})
    case Fl.Val.u32{U32{+c0}}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.u32{U32{c0}}, {==})
    case Fl.Val.word{0n, +c0}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.word{0n, c0}, {==})
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.word{1n+c0, WCon{c1, c2}}, {==})
    case Fl.Val.odd{+c0}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.odd{c0}, {==})
    case Fl.Val.fun{+c0, +c1}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.fun{c0, c1}, {==})
    case Fl.Val.exp{+c0, +c1}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.exp{c0, c1}, {==})
    case Fl.Val.nil{}:
      rest.nil(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y)
    case Fl.Val.con{+c0, +c1}:
      one.ctor(Nat.is_lt(2n+Fl.Val.length(c1), 15n), k, j, y, c0, c1)

def ctor.zero(ws: Fl.Val, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>) ->
  {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.lab{j}, Fs.Val.live(Fl.Val.chain(ws))) == Got(k, Ds.Fields.open(Some{Fl.View{j, ws}}, 15n)) : Fs.Turn}:
  match ws:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      ctor.rest(c1, k, j, c0)

# the pairs b after the label k
def pairs(b: Fl.Val, +k: List<&2, Word(8n)>, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> {Fs.Ask.fields(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.live(b)) == Got(k, Ds.Strict.fields(15n, b)) : Fs.Turn}:
  match b:
    case Fl.Val.lab{+c0}:
      end.zero(Sd.Name.is_eq(c0, Pg.Program.name.unit()), k)
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      pairs.one(c1, k, c0, tup.b(c0, c1, good))
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      ctor.zero(c1, k, c0)
    case Fl.Val.nat{0n}:
      ctor.zero(Fl.Val.nil{}, k, Nt.Name.zero())
    case Fl.Val.nat{1n+(+c0)}:
      ctor.zero(Fl.Val.con{Fl.Val.nat{c0}, Fl.Val.nil{}}, k, Nt.Name.succ())
    case Fl.Val.u32{U32{+c0}}:
      ctor.zero(Fl.Val.con{Fl.Val.word{32n, c0}, Fl.Val.nil{}}, k, Nt.Name.u32())
    case Fl.Val.word{0n, +c0}:
      ctor.zero(Fl.Val.nil{}, k, Pg.Program.name.wnil())
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      ctor.zero(Fl.Val.con{Fl.Val.bool(c1), Fl.Val.con{Fl.Val.word{c0, c2}, Fl.Val.nil{}}}, k, Pg.Program.name.wcon())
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

# a constructor
def self.two(ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, list: Ss.T(Is.list(ws))) -> {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(ws)}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, ws}}) : Fs.Turn}:
  match ws:
    case Fl.Val.lab{+c0}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(Fl.Val.lab{c0})}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.lab{c0}}}) : Fs.Turn}, list)
    case Fl.Val.rfl{}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(Fl.Val.rfl{})}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.rfl{}}}) : Fs.Turn}, list)
    case Fl.Val.opq{}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(Fl.Val.opq{})}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.opq{}}}) : Fs.Turn}, list)
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(Fl.Val.tup{Bk.Quan.Q0{}, c0, c1})}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}}}) : Fs.Turn}, list)
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(Fl.Val.tup{Bk.Quan.Q1{}, c0, c1})}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}}}) : Fs.Turn}, list)
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(Fl.Val.tup{Bk.Quan.Q2{}, c0, c1})}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}}}) : Fs.Turn}, list)
    case Fl.Val.ctor{+c0, +c1}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(Fl.Val.ctor{c0, c1})}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.ctor{c0, c1}}}) : Fs.Turn}, list)
    case Fl.Val.nat{0n}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(Fl.Val.nat{0n})}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nat{0n}}}) : Fs.Turn}, list)
    case Fl.Val.nat{1n+(+c0)}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(Fl.Val.nat{1n+c0})}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nat{1n+c0}}}) : Fs.Turn}, list)
    case Fl.Val.u32{U32{+c0}}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(Fl.Val.u32{U32{c0}})}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.u32{U32{c0}}}}) : Fs.Turn}, list)
    case Fl.Val.word{0n, +c0}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(Fl.Val.word{0n, c0})}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.word{0n, c0}}}) : Fs.Turn}, list)
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(Fl.Val.word{1n+c0, WCon{c1, c2}})}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.word{1n+c0, WCon{c1, c2}}}}) : Fs.Turn}, list)
    case Fl.Val.odd{+c0}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(Fl.Val.odd{c0})}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.odd{c0}}}) : Fs.Turn}, list)
    case Fl.Val.fun{+c0, +c1}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(Fl.Val.fun{c0, c1})}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.fun{c0, c1}}}) : Fs.Turn}, list)
    case Fl.Val.exp{+c0, +c1}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(Fl.Val.exp{c0, c1})}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.exp{c0, c1}}}) : Fs.Turn}, list)
    case Fl.Val.nil{}:
      if.yes(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.bytes(a), b)
    case Fl.Val.con{+c0, +c1}:
      {==}

def self.one(ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val, list: Ss.T(Is.list(ws))) -> {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Fs.Val.live(Fl.Val.chain(ws))) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, ws}) : Fs.Turn}:
  match ws:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      self.two(c1, k, a, c0, list)

def self(vs: Fl.Val, +k: List<&2, Word(8n)>, list: Ss.T(Is.list(vs))) -> {Fs.Ask.fields(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.live(Fl.Val.chain(vs))) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), vs) : Fs.Turn}:
  match vs:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      self.one(c1, k, c0, list)

def tup.ask(a: Fl.Val, +b: Fl.Val, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> {Fs.Val.ask(Fs.Val.live(Fl.Val.tup{Bk.Quan.Q1{}, a, b})) == Ask.of(Dr.Read(Fl.Val.tup{Bk.Quan.Q1{}, a, b})) : Fs.Turn}:
  match a:
    case Fl.Val.lab{+c0}:
      pairs(b, c0, good)
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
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

# LEMMA: the request that a value is
def ask.read(v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> {Fs.Val.ask(Fs.Val.live(v)) == Ask.of(Dr.Read(v)) : Fs.Turn}:
  match v:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      tup.ask(c0, c1, tup.b(c0, c1, good))
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      self(c1, c0, list.of(c1, K.and.r(Nat.is_lt(Fl.Val.length(c1), 16n), Re.Val.is_good(c1, Re.Place.fields{}), good)))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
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
