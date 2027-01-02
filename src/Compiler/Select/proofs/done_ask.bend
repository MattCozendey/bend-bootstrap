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
import ../../../Shared/proofs/split.bend as By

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
    case Fl.Val.lab{_}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.rfl{}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.opq{}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.ctor{_, _}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.nat{0n}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.nat{1n+(_)}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.u32{U32{_}}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.word{0n, _}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.odd{_}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.fun{_, _}:
      K.ff(Ss.T(False{}), good)
    case Fl.Val.exp{_, _}:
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

def rest(-yes: Bool, +a: Fl.Val, v: Fl.Val, h: {Dr.Is.rest(v) == True{} : Bool}) -> {Fs.Turn.none{} == Ask.at(yes, Fl.Val.con{a, v}) : Fs.Turn}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      match c1:
        case Fl.Val.lab{_}:
          {==}
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
          {==}
        case Fl.Val.ctor{_, _}:
          {==}
        case Fl.Val.nat{0n}:
          {==}
        case Fl.Val.nat{1n+(_)}:
          {==}
        case Fl.Val.u32{U32{_}}:
          {==}
        case Fl.Val.word{0n, _}:
          {==}
        case Fl.Val.word{1n+(_), WCon{_, _}}:
          {==}
        case Fl.Val.odd{_}:
          {==}
        case Fl.Val.fun{_, _}:
          {==}
        case Fl.Val.exp{_, _}:
          {==}
        case Fl.Val.nil{}:
          K.ff({Fs.Turn.none{} == Ask.at(yes, Fl.Val.con{a, Fl.Val.con{c0, c1}}) : Fs.Turn}, h)
        case Fl.Val.con{_, _}:
          {==}

# other fields are no request
def other(-yes: Bool, v: Fl.Val, h: {Dr.Is.other(v) == True{} : Bool}) -> {Fs.Turn.none{} == Ask.at(yes, v) : Fs.Turn}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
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

# the constructor j with the fields ws after the pairs of x and y, of x, or of none
def more.ctor(e: Bool, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val, +j: List<&2, Word(8n)>, +ws: Fl.Val) ->
  {Fs.Turn.none{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, ws})))) : Fs.Turn}:
  match e:
    case True{}:
      other(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{x, Fl.Val.con{y, Fl.Val.con{Fl.Val.lab{j}, ws}}}, {==})
    case False{}:
      {==}

def ctor.one(ws: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val, +j: List<&2, Word(8n)>, list: Ss.T(Is.list(ws))) ->
  {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(ws)}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n))) : Fs.Turn}:
  match ws:
    case Fl.Val.lab{_}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(ws)}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.rfl{}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(ws)}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.opq{}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(ws)}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(ws)}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(ws)}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(ws)}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.ctor{_, _}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(ws)}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.nat{0n}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(ws)}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.nat{1n+(+c0)}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(Fl.Val.nat{1n+c0})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, Fl.Val.nat{1n+c0}}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.u32{U32{_}}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(ws)}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.word{0n, _}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(ws)}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(Fl.Val.word{1n+c0, WCon{c1, c2}})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, Fl.Val.word{1n+c0, WCon{c1, c2}}}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.odd{_}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(ws)}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.fun{_, _}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(ws)}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.exp{_, _}:
      K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(ws)}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.nil{}:
      if.yes(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.bytes(x), Fl.Val.lab{j})
    case Fl.Val.con{+c0, +c1}:
      %Dr.open.ctor(Ds.View.leaf(Some{Fl.View{j, ws}}), Nat.is_lt(1n+Fl.Val.length(c1), 14n), Fl.Val.con{Fl.Val.lab{j}, ws}) : {Fs.Turn.none{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, _)) : Fs.Turn}
      By.bool(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{j, ws}})), Nat.is_lt(1n+Fl.Val.length(c1), 14n)), e => {Fs.Turn.none{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs2 => Fl.Val.con{x, vs2}, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{c0, c1}}))) : Fs.Turn}, other(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{c0, c1}}}, {==}), {==})

# a constructor of one field right after the label; b: it is a leaf of an array
def rest.other(b: Bool, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val, +ws: Fl.Val, h: {Dr.Is.last(ws) == True{} : Bool}) -> {Fs.Ask.if(Bool.and(Sd.Name.is_eq(k, Sn.Session.name.do()), True{}), None{}, y) == Got(k, Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(True{}, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}))) : Fs.Turn}:
  match b:
    case True{}:
      if.none(Sd.Name.is_eq(k, Sn.Session.name.do()), y)
    case False{}:
      Equal.trans(Fs.Turn, Fs.Ask.if(Bool.and(Sd.Name.is_eq(k, Sn.Session.name.do()), True{}), None{}, y), Fs.Turn.none{}, Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}), if.none(Sd.Name.is_eq(k, Sn.Session.name.do()), y), other(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}, h))

def ctor.zero(ws: Fl.Val, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>) ->
  {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.lab{j}, Fs.Val.live(Fl.Val.chain(ws))) == Got(k, Ds.Fields.open(Some{Fl.View{j, ws}}, 15n)) : Fs.Turn}:
  match ws:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      match c1:
        case Fl.Val.lab{+c02}:
          rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, c0, c1, {==})
        case Fl.Val.rfl{}:
          rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, c0, c1, {==})
        case Fl.Val.opq{}:
          rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, c0, c1, {==})
        case Fl.Val.tup{Bk.Quan.Q0{}, +c02, +c12}:
          rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, c0, c1, {==})
        case Fl.Val.tup{Bk.Quan.Q1{}, +c02, +c12}:
          rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, c0, c1, {==})
        case Fl.Val.tup{Bk.Quan.Q2{}, +c02, +c12}:
          rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, c0, c1, {==})
        case Fl.Val.ctor{+c02, +c12}:
          rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, c0, c1, {==})
        case Fl.Val.nat{0n}:
          rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, c0, c1, {==})
        case Fl.Val.nat{1n+(+c02)}:
          rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, c0, Fl.Val.nat{1n+c02}, {==})
        case Fl.Val.u32{U32{+c02}}:
          rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, c0, c1, {==})
        case Fl.Val.word{0n, +c02}:
          rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, c0, c1, {==})
        case Fl.Val.word{1n+(+c02), WCon{+c12, +c2}}:
          rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, c0, Fl.Val.word{1n+c02, WCon{c12, c2}}, {==})
        case Fl.Val.odd{+c02}:
          rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, c0, c1, {==})
        case Fl.Val.fun{+c02, +c12}:
          rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, c0, c1, {==})
        case Fl.Val.exp{+c02, +c12}:
          rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, c0, c1, {==})
        case Fl.Val.nil{}:
          By.bool(Sd.Name.is_eq(j, Sl.Name.leaf()), b => {Fs.Ask.if(Bool.and(Sd.Name.is_eq(k, Sn.Session.name.do()), True{}), None{}, c0) == Got(k, Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(True{}, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{c0, Fl.Val.nil{}}}))) : Fs.Turn}, if.none(Sd.Name.is_eq(k, Sn.Session.name.do()), c0), if.yes(Sd.Name.is_eq(k, Sn.Session.name.do()), None{}, c0))
        case Fl.Val.con{+c02, +c12}:
          By.bool(Nat.is_lt(2n+Fl.Val.length(c12), 15n), e => {Fs.Turn.none{} == Got(k, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{c0, Fl.Val.con{c02, c12}}})) : Fs.Turn}, other(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{c0, Fl.Val.con{c02, c12}}}, {==}), {==})

def self.one(ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val, list: Ss.T(Is.list(ws))) -> {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Fs.Val.live(Fl.Val.chain(ws))) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, ws}) : Fs.Turn}:
  match ws:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      match c1:
        case Fl.Val.lab{_}:
          K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{c0, Fl.Val.chain(c1)}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{c0, c1}}) : Fs.Turn}, list)
        case Fl.Val.rfl{}:
          K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{c0, Fl.Val.chain(c1)}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{c0, c1}}) : Fs.Turn}, list)
        case Fl.Val.opq{}:
          K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{c0, Fl.Val.chain(c1)}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{c0, c1}}) : Fs.Turn}, list)
        case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
          K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{c0, Fl.Val.chain(c1)}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{c0, c1}}) : Fs.Turn}, list)
        case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
          K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{c0, Fl.Val.chain(c1)}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{c0, c1}}) : Fs.Turn}, list)
        case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
          K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{c0, Fl.Val.chain(c1)}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{c0, c1}}) : Fs.Turn}, list)
        case Fl.Val.ctor{_, _}:
          K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{c0, Fl.Val.chain(c1)}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{c0, c1}}) : Fs.Turn}, list)
        case Fl.Val.nat{0n}:
          K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{c0, Fl.Val.chain(c1)}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{c0, c1}}) : Fs.Turn}, list)
        case Fl.Val.nat{1n+(+c02)}:
          K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{c0, Fl.Val.chain(Fl.Val.nat{1n+c02})}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{c0, Fl.Val.nat{1n+c02}}}) : Fs.Turn}, list)
        case Fl.Val.u32{U32{_}}:
          K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{c0, Fl.Val.chain(c1)}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{c0, c1}}) : Fs.Turn}, list)
        case Fl.Val.word{0n, _}:
          K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{c0, Fl.Val.chain(c1)}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{c0, c1}}) : Fs.Turn}, list)
        case Fl.Val.word{1n+(+c02), WCon{+c12, +c2}}:
          K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{c0, Fl.Val.chain(Fl.Val.word{1n+c02, WCon{c12, c2}})}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{c0, Fl.Val.word{1n+c02, WCon{c12, c2}}}}) : Fs.Turn}, list)
        case Fl.Val.odd{_}:
          K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{c0, Fl.Val.chain(c1)}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{c0, c1}}) : Fs.Turn}, list)
        case Fl.Val.fun{_, _}:
          K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{c0, Fl.Val.chain(c1)}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{c0, c1}}) : Fs.Turn}, list)
        case Fl.Val.exp{_, _}:
          K.ff({Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{c0, Fl.Val.chain(c1)}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{c0, c1}}) : Fs.Turn}, list)
        case Fl.Val.nil{}:
          if.yes(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.bytes(a), c0)
        case Fl.Val.con{_, _}:
          {==}

def tup.ask(a: Fl.Val, +b: Fl.Val, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> {Fs.Val.ask(Fs.Val.live(Fl.Val.tup{Bk.Quan.Q1{}, a, b})) == Ask.of(Dr.Read(Fl.Val.tup{Bk.Quan.Q1{}, a, b})) : Fs.Turn}:
  match a:
    case Fl.Val.lab{+c0}:
      match b:
        case Fl.Val.lab{+c04}:
          By.bool(Sd.Name.is_eq(c04, Pg.Program.name.unit()), e => {Fs.Turn.none{} == Got(c0, Fl.Fields.end(e)) : Fs.Turn}, {==}, {==})
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q1{}, +c04, +c1}:
          {\{Fl.Val.lab: +c03 => +good2 => By.bool(Sd.Name.is_eq(c03, Pg.Program.name.unit()), e3 => {Fs.Turn.none{} == Got(c0, Maybe.map(&2, Fl.Val, Fl.Val, vs2 => Fl.Val.con{c04, vs2}, Fl.Fields.end(e3))) : Fs.Turn}, {==}, {==}); \{Fl.Val.rfl: +good2 => {==}; \{Fl.Val.opq: +good2 => {==}; \{Fl.Val.tup: \{Bk.Quan.Q0: _ => _ => +good2 => {==}; \{Bk.Quan.Q1: +c03 => \{Fl.Val.lab: +c02 => +good2 => By.bool(Sd.Name.is_eq(c02, Pg.Program.name.unit()), e2 => {Fs.Ask.if(Bool.and(Sd.Name.is_eq(c0, Sn.Session.name.do()), e2), Fs.Val.bytes(c04), c03) == Got(c0, Maybe.map(&2, Fl.Val, Fl.Val, vs3 => Fl.Val.con{c04, vs3}, Maybe.map(&2, Fl.Val, Fl.Val, vs3 => Fl.Val.con{c03, vs3}, Fl.Fields.end(e2)))) : Fs.Turn}, if.yes(Sd.Name.is_eq(c0, Sn.Session.name.do()), Fs.Val.bytes(c04), c03), By.bool(Sd.Name.is_eq(c0, Sn.Session.name.do()), yes => {Fs.Ask.if(Bool.and(yes, False{}), Fs.Val.bytes(c04), c03) == Fs.Turn.none{} : Fs.Turn}, {==}, {==})); \{Fl.Val.rfl: +good2 => {==}; \{Fl.Val.opq: +good2 => {==}; \{Fl.Val.tup: \{Bk.Quan.Q0: _ => _ => +good2 => {==}; \{Bk.Quan.Q1: +c02 => +c12 => +good2 => By.maybe(Fl.Val, Ds.Strict.fields(12n, c12), F => {Fs.Turn.none{} == Got(c0, Maybe.map(&2, Fl.Val, Fl.Val, vs22 => Fl.Val.con{c04, vs22}, Maybe.map(&2, Fl.Val, Fl.Val, vs22 => Fl.Val.con{c03, vs22}, Maybe.map(&2, Fl.Val, Fl.Val, vs22 => Fl.Val.con{c02, vs22}, F)))) : Fs.Turn}, {==}, +vs22 => other(Sd.Name.is_eq(c0, Sn.Session.name.do()), Fl.Val.con{c04, Fl.Val.con{c03, Fl.Val.con{c02, vs22}}}, {==})); \{Bk.Quan.Q2: _ => _ => +good2 => {==}; \{}}}}; \{Fl.Val.ctor: +c02 => +c12 => +good2 => (%Dr.open.ctor(Ds.View.leaf(Some{Fl.View{c02, c12}}), Nat.is_lt(Fl.Val.length(c12), 13n), Fl.Val.con{Fl.Val.lab{c02}, c12}) : {Fs.Turn.none{} == Got(c0, Maybe.map(&2, Fl.Val, Fl.Val, vs4 => Fl.Val.con{c04, vs4}, Maybe.map(&2, Fl.Val, Fl.Val, vs4 => Fl.Val.con{c03, vs4}, _))) : Fs.Turn}; more.ctor(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{c02, c12}})), Nat.is_lt(Fl.Val.length(c12), 13n)), c0, c04, c03, c02, c12)); \{Fl.Val.nat: \{Zero: +good2 => more.ctor(True{}, c0, c04, c03, Nt.Name.zero(), Fl.Val.nil{}); \{Succ: +c02 => +good2 => more.ctor(True{}, c0, c04, c03, Nt.Name.succ(), Fl.Val.con{Fl.Val.nat{c02}, Fl.Val.nil{}}); \{}}}; \{Fl.Val.u32: \{U32: +c02 => +good2 => more.ctor(True{}, c0, c04, c03, Nt.Name.u32(), Fl.Val.con{Fl.Val.word{32n, c02}, Fl.Val.nil{}}); \{}}; \{Fl.Val.word: \{Zero: _ => +good2 => more.ctor(True{}, c0, c04, c03, Pg.Program.name.wnil(), Fl.Val.nil{}); \{Succ: +c02 => \{WCon: +c12 => +c22 => +good2 => more.ctor(True{}, c0, c04, c03, Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(c12), Fl.Val.con{Fl.Val.word{c02, c22}, Fl.Val.nil{}}}); \{}}; \{}}}; \{Fl.Val.odd: _ => +good2 => {==}; \{Fl.Val.fun: _ => _ => +good2 => {==}; \{Fl.Val.exp: _ => _ => +good2 => {==}; \{Fl.Val.nil: +good2 => {==}; \{Fl.Val.con: _ => _ => +good2 => {==}; \{}}}}}}}}}}}}}}; \{Bk.Quan.Q2: _ => _ => +good2 => {==}; \{}}}}; \{Fl.Val.ctor: +c03 => +c13 => +good2 => ctor.one(c13, c0, c04, c03, list.of(c13, K.and.r(Nat.is_lt(Fl.Val.length(c13), 16n), Re.Val.is_good(c13, Re.Place.fields{}), good2))); \{Fl.Val.nat: \{Zero: +good2 => ctor.one(Fl.Val.nil{}, c0, c04, Nt.Name.zero(), {==}); \{Succ: +c03 => +good2 => ctor.one(Fl.Val.con{Fl.Val.nat{c03}, Fl.Val.nil{}}, c0, c04, Nt.Name.succ(), {==}); \{}}}; \{Fl.Val.u32: \{U32: +c03 => +good2 => ctor.one(Fl.Val.con{Fl.Val.word{32n, c03}, Fl.Val.nil{}}, c0, c04, Nt.Name.u32(), {==}); \{}}; \{Fl.Val.word: \{Zero: _ => +good2 => ctor.one(Fl.Val.nil{}, c0, c04, Pg.Program.name.wnil(), {==}); \{Succ: +c03 => \{WCon: +c13 => +c23 => +good2 => ctor.one(Fl.Val.con{Fl.Val.bool(c13), Fl.Val.con{Fl.Val.word{c03, c23}, Fl.Val.nil{}}}, c0, c04, Pg.Program.name.wcon(), {==}); \{}}; \{}}}; \{Fl.Val.odd: _ => +good2 => {==}; \{Fl.Val.fun: _ => _ => +good2 => {==}; \{Fl.Val.exp: _ => _ => +good2 => {==}; \{Fl.Val.nil: +good2 => {==}; \{Fl.Val.con: _ => _ => +good2 => {==}; \{}}}}}}}}}}}}}} : @b2: Fl.Val -> @+good2: Ss.T(Re.Val.is_good(b2, Re.Place.value{})) -> {Fs.Ask.end(Sd.Name.is_eq(c0, Sn.Session.name.do()), c04, Fs.Val.live(b2)) == Got(c0, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{c04, vs}, Ds.Strict.fields(14n, b2))) : Fs.Turn}}(c1, tup.b(c04, c1, good))
        case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
          {==}
        case Fl.Val.ctor{+c04, +c1}:
          ctor.zero(c1, c0, c04)
        case Fl.Val.nat{0n}:
          ctor.zero(Fl.Val.nil{}, c0, Nt.Name.zero())
        case Fl.Val.nat{1n+(+c04)}:
          ctor.zero(Fl.Val.con{Fl.Val.nat{c04}, Fl.Val.nil{}}, c0, Nt.Name.succ())
        case Fl.Val.u32{U32{+c04}}:
          ctor.zero(Fl.Val.con{Fl.Val.word{32n, c04}, Fl.Val.nil{}}, c0, Nt.Name.u32())
        case Fl.Val.word{0n, _}:
          ctor.zero(Fl.Val.nil{}, c0, Pg.Program.name.wnil())
        case Fl.Val.word{1n+(+c04), WCon{+c1, +c2}}:
          ctor.zero(Fl.Val.con{Fl.Val.bool(c1), Fl.Val.con{Fl.Val.word{c04, c2}, Fl.Val.nil{}}}, c0, Pg.Program.name.wcon())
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
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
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

# LEMMA: the request that a value is
def ask.read(v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> {Fs.Val.ask(Fs.Val.live(v)) == Ask.of(Dr.Read(v)) : Fs.Turn}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      tup.ask(c0, c1, tup.b(c0, c1, good))
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {\{Fl.Val.lab: _ => list2 => {==}; \{Fl.Val.rfl: list2 => {==}; \{Fl.Val.opq: list2 => {==}; \{Fl.Val.tup: \{Bk.Quan.Q0: _ => _ => list2 => {==}; \{Bk.Quan.Q1: _ => _ => list2 => {==}; \{Bk.Quan.Q2: _ => _ => list2 => {==}; \{}}}}; \{Fl.Val.ctor: _ => _ => list2 => {==}; \{Fl.Val.nat: \{Zero: list2 => {==}; \{Succ: _ => list2 => {==}; \{}}}; \{Fl.Val.u32: \{U32: _ => list2 => {==}; \{}}; \{Fl.Val.word: \{Zero: _ => list2 => {==}; \{Succ: _ => \{WCon: _ => _ => list2 => {==}; \{}}; \{}}}; \{Fl.Val.odd: _ => list2 => {==}; \{Fl.Val.fun: _ => _ => list2 => {==}; \{Fl.Val.exp: _ => _ => list2 => {==}; \{Fl.Val.nil: list2 => {==}; \{Fl.Val.con: +c02 => +c12 => list2 => self.one(c12, c0, c02, list2); \{}}}}}}}}}}}}}} : @vs2: Fl.Val -> @list2: Ss.T(Is.list(vs2)) -> {Fs.Ask.fields(Sd.Name.is_eq(c0, Sn.Session.name.do()), Fs.Val.live(Fl.Val.chain(vs2))) == Ask.at(Sd.Name.is_eq(c0, Sn.Session.name.do()), vs2) : Fs.Turn}}(c1, list.of(c1, K.and.r(Nat.is_lt(Fl.Val.length(c1), 16n), Re.Val.is_good(c1, Re.Place.fields{}), good)))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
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
