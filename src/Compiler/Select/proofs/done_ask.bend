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
import ../../Flow/proofs/view.bend as Vf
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
  Vf.val.con.rec(~Unit, ~Bool, ~(_ => u => Re.Val.is_good(u, Re.Place.fields{})), ~(_ => u => Is.list(u)),
    ~(_ => u => b => @+g: {b == True{} : Bool} -> Ss.T(Is.list(u))),
    ~(_ => _ => g => g),
    ~(_ => c0 => c1 => ih => g => ih(K.and.r(Fl.Val.is_term(c0) && Re.Val.is_good(c0, Re.Place.value{}), Re.Val.is_good(c1, Re.Place.fields{}), g))),
    ~(_ => {==}), Unit{}, vs)(good)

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
  Vf.val.at.f(11n, Fs.Turn, v, u => Ask.at(yes, Fl.Val.con{a, Fl.Val.con{b, u}}), _ => Fs.Turn.none{}, u => r => {Dr.Is.last(u) == True{} : Bool} -> {Fs.Turn.none{} == r : Fs.Turn},
    _ => _ => {==}, {==}, h0 => K.ff({Fs.Turn.none{} == Ask.at(yes, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}) : Fs.Turn}, h0))(h)

def rest(-yes: Bool, +a: Fl.Val, v: Fl.Val, h: {Dr.Is.rest(v) == True{} : Bool}) -> {Fs.Turn.none{} == Ask.at(yes, Fl.Val.con{a, v}) : Fs.Turn}:
  Vf.val.at.f(12n, Fs.Turn, v, u => Ask.at(yes, Fl.Val.con{a, u}), _ => Fs.Turn.none{}, u => r => {Dr.Is.rest(u) == True{} : Bool} -> {Fs.Turn.none{} == r : Fs.Turn},
    _ => _ => {==}, {==}, c0 => c1 => h0 => last(yes, a, c0, c1, h0))(h)

# other fields are no request
def other(-yes: Bool, v: Fl.Val, h: {Dr.Is.other(v) == True{} : Bool}) -> {Fs.Turn.none{} == Ask.at(yes, v) : Fs.Turn}:
  Vf.val.at.f(12n, Fs.Turn, v, u => Ask.at(yes, u), _ => Fs.Turn.none{}, u => r => {Dr.Is.other(u) == True{} : Bool} -> {Fs.Turn.none{} == r : Fs.Turn},
    _ => _ => {==}, {==}, c0 => c1 => h0 => rest(yes, c0, c1, h0))(h)

def if.yes(yes: Bool, -bs: Maybe<&2, List<&2, Word(8n)>>, -f: Fl.Val) -> {Fs.Ask.if(Bool.and(yes, True{}), bs, f) == Fs.Ask.if(yes, bs, f) : Fs.Turn}:
  match yes:
    case True{}: {==}
    case False{}: {==}

def if.no(yes: Bool, -bs: Maybe<&2, List<&2, Word(8n)>>, -f: Fl.Val) -> {Fs.Ask.if(Bool.and(yes, False{}), bs, f) == Fs.Turn.none{} : Fs.Turn}:
  match yes:
    case True{}: {==}
    case False{}: {==}

def if.none(yes: Bool, -f: Fl.Val) -> {Fs.Ask.if(Bool.and(yes, True{}), None{}, f) == Fs.Turn.none{} : Fs.Turn}:
  match yes:
    case True{}: {==}
    case False{}: {==}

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
    case Some{+vs}: other(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{x, Fl.Val.con{y, Fl.Val.con{z, vs}}}, {==})
    case None{}: {==}

# the constructor j with the fields ws after the pairs of x and y, of x, or of none
def more.ctor(e: Bool, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val, +j: List<&2, Word(8n)>, +ws: Fl.Val) ->
  {Fs.Turn.none{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, ws})))) : Fs.Turn}:
  match e:
    case True{}: other(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{x, Fl.Val.con{y, Fl.Val.con{Fl.Val.lab{j}, ws}}}, {==})
    case False{}: {==}

def two.ctor(e: Bool, +k: List<&2, Word(8n)>, +x: Fl.Val, +j: List<&2, Word(8n)>, +y: Fl.Val, +ws: Fl.Val) ->
  {Fs.Turn.none{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}))) : Fs.Turn}:
  match e:
    case True{}: other(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}}, {==})
    case False{}: {==}

def one.ctor(e: Bool, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val, +z: Fl.Val, +ws: Fl.Val) -> {Fs.Turn.none{} == Got(k, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, Fl.Val.con{z, ws}}})) : Fs.Turn}:
  match e:
    case True{}: other(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, Fl.Val.con{z, ws}}}, {==})
    case False{}: {==}

# the pairs end with a label, which may be ()
def end.zero(e: Bool, +k: List<&2, Word(8n)>) -> {Fs.Turn.none{} == Got(k, Fl.Fields.end(e)) : Fs.Turn}:
  match e:
    case True{}: {==}
    case False{}: {==}

def end.one(e: Bool, +k: List<&2, Word(8n)>, +x: Fl.Val) -> {Fs.Turn.none{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Fl.Fields.end(e))) : Fs.Turn}:
  match e:
    case True{}: {==}
    case False{}: {==}

def end.two(e: Bool, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val) -> {Fs.Ask.if(Bool.and(Sd.Name.is_eq(k, Sn.Session.name.do()), e), Fs.Val.bytes(x), y) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Fl.Fields.end(e)))) : Fs.Turn}:
  match e:
    case True{}: if.yes(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.bytes(x), y)
    case False{}: if.no(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.bytes(x), y)

def view.two(m: Maybe<&2, Fl.View>, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val) ->
  {Fs.Turn.none{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Ds.Fields.open(m, 13n)))) : Fs.Turn}:
  match m:
    case Some{Fl.View{+c0, +c1}}:
      %Dr.open.ctor(Ds.View.leaf(Some{Fl.View{c0, c1}}), Nat.is_lt(Fl.Val.length(c1), 13n), Fl.Val.con{Fl.Val.lab{c0}, c1}) : {Fs.Turn.none{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, _))) : Fs.Turn}
      more.ctor(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{c0, c1}})), Nat.is_lt(Fl.Val.length(c1), 13n)), k, x, y, c0, c1)
    case None{}: {==}

def tup.two(q: Bk.Quan, +c0: Fl.Val, +c1: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val) ->
  {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{y, Fl.Val.tup{q, c0, c1}}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Ds.Strict.fields(13n, Fl.Val.tup{q, c0, c1})))) : Fs.Turn}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: more.map(Ds.Strict.fields(12n, c1), k, x, y, c0)
    case Bk.Quan.Q2{}: {==}

type PairT is Data:
  PairT{lhs: Fs.Turn, rhs: Fs.Turn}

def PairT.eq(r: PairT) -> Type:
  match r:
    case PairT{l, rhs}: {l == rhs : Fs.Turn}

def pairs.two(b: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val) -> {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{y, b}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Ds.Strict.fields(13n, b)))) : Fs.Turn}:
  Vf.val.at.f2(0n, 3n, PairT, b,
    u => PairT{Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{y, u}}), Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Ds.Strict.fields(13n, u))))},
    u => PairT{Fs.Turn.none{}, Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Ds.Fields.open(Fl.Val.view(u), 13n))))},
    _ => r => PairT.eq(r),
    u => view.two(Fl.Val.view(u), k, x, y), {==},
    c0 => end.two(Sd.Name.is_eq(c0, Pg.Program.name.unit()), k, x, y),
    q => c0 => c1 => tup.two(q, c0, c1, k, x, y))

def ctor.one(ws: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val, +j: List<&2, Word(8n)>, list: Ss.T(Is.list(ws))) ->
  {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(ws)}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n))) : Fs.Turn}:
  Vf.val.list_elim(ws, u => Is.list(u),
    u => {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(u)}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, u}}, 14n))) : Fs.Turn},
    list, {==},
    _ => if.yes(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.bytes(x), Fl.Val.lab{j}),
    c0 => c1 => _ =>
      (%Dr.open.ctor(Ds.View.leaf(Some{Fl.View{j, Fl.Val.con{c0, c1}}}), Nat.is_lt(1n+Fl.Val.length(c1), 14n), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{c0, c1}}) : {Fs.Turn.none{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, _)) : Fs.Turn};
      two.ctor(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{j, Fl.Val.con{c0, c1}}})), Nat.is_lt(1n+Fl.Val.length(c1), 14n)), k, x, j, c0, c1)))

def View.List(m: Maybe<&2, Fl.View>) -> Data:
  match m:
    case Some{Fl.View{_, ws}}: Ss.T(Is.list(ws))
    case None{}: Unit

def view.list(v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> View.List(Fl.Val.view(v)):
  match v:
    case Fl.Val.ctor{_, +c1}: list.of(c1, K.and.r(Nat.is_lt(Fl.Val.length(c1), 16n), Re.Val.is_good(c1, Re.Place.fields{}), good))
    case Fl.Val.nat{0n}: {==}
    case Fl.Val.nat{1n+_}: {==}
    case Fl.Val.u32{U32{_}}: {==}
    case Fl.Val.word{0n, _}: {==}
    case Fl.Val.word{1n+_, WCon{_, _}}: {==}
    case Fl.Val.lab{_}: Unit{}
    case Fl.Val.rfl{}: Unit{}
    case Fl.Val.opq{}: Unit{}
    case Fl.Val.tup{_, _, _}: Unit{}
    case Fl.Val.odd{_}: Unit{}
    case Fl.Val.fun{_, _}: Unit{}
    case Fl.Val.exp{_, _}: Unit{}
    case Fl.Val.nil{}: Unit{}
    case Fl.Val.con{_, _}: Unit{}

def view.one(m: Maybe<&2, Fl.View>, +k: List<&2, Word(8n)>, +x: Fl.Val, l: View.List(m)) ->
  {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Fs.Two.live(Fl.View.two(m))) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(m, 14n))) : Fs.Turn}:
  match m:
    case Some{Fl.View{+j, +ws}}: ctor.one(ws, k, x, j, l)
    case None{}: {==}

def tup.one(q: Bk.Quan, +c0: Fl.Val, +c1: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val, +good: Ss.T(Re.Val.is_good(Fl.Val.tup{q, c0, c1}, Re.Place.value{}))) ->
  {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Fs.Val.live(Fl.Val.tup{q, c0, c1})) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Strict.fields(14n, Fl.Val.tup{q, c0, c1}))) : Fs.Turn}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: pairs.two(c1, k, x, c0)
    case Bk.Quan.Q2{}: {==}

def pairs.one(b: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Fs.Val.live(b)) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Strict.fields(14n, b))) : Fs.Turn}:
  Vf.val.at.f2(0n, 3n, PairT, b,
    u => PairT{Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Fs.Val.live(u)), Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Strict.fields(14n, u)))},
    u => PairT{Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Fs.Two.live(Fl.View.two(Fl.Val.view(u)))), Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Fl.Val.view(u), 14n)))},
    u => r => @+g: Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> PairT.eq(r),
    u => g => view.one(Fl.Val.view(u), k, x, view.list(u, g)), {==},
    c0 => _ => end.one(Sd.Name.is_eq(c0, Pg.Program.name.unit()), k, x),
    q => c0 => c1 => g => tup.one(q, c0, c1, k, x, g))(good)

# a constructor of one field right after the label; b: it is a leaf of an array
def rest.other(b: Bool, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val, +ws: Fl.Val, h: {Dr.Is.last(ws) == True{} : Bool}) -> {Fs.Ask.if(Bool.and(Sd.Name.is_eq(k, Sn.Session.name.do()), True{}), None{}, y) == Got(k, Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(True{}, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}))) : Fs.Turn}:
  match b:
    case True{}: if.none(Sd.Name.is_eq(k, Sn.Session.name.do()), y)
    case False{}: Equal.trans(Fs.Turn, Fs.Ask.if(Bool.and(Sd.Name.is_eq(k, Sn.Session.name.do()), True{}), None{}, y), Fs.Turn.none{}, Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}), if.none(Sd.Name.is_eq(k, Sn.Session.name.do()), y), other(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}, h))

def rest.nil(b: Bool, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val) -> {Fs.Ask.if(Bool.and(Sd.Name.is_eq(k, Sn.Session.name.do()), True{}), None{}, y) == Got(k, Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(True{}, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, Fl.Val.nil{}}}))) : Fs.Turn}:
  match b:
    case True{}: if.none(Sd.Name.is_eq(k, Sn.Session.name.do()), y)
    case False{}: if.yes(Sd.Name.is_eq(k, Sn.Session.name.do()), None{}, y)

def ctor.rest.if(b: Bool, ws: Fl.Val, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val) ->
  {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.lab{j}, Some{Fs.Live{y, Fl.Val.chain(ws)}}) == Got(k, Bool.pick(Maybe<&2, Fl.Val>, Nat.is_eq(0n, Fl.Val.length(ws)) && b, None{}, Fl.Fields.ctor(Nat.is_lt(1n+Fl.Val.length(ws), 15n), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}))) : Fs.Turn}:
  match b:
    case True{}:
      Vf.val.at.f2(11n, 12n, PairT, ws,
        u => PairT{Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.lab{j}, Some{Fs.Live{y, Fl.Val.chain(u)}}), Got(k, Bool.pick(Maybe<&2, Fl.Val>, Nat.is_eq(0n, Fl.Val.length(u)) && True{}, None{}, Fl.Fields.ctor(Nat.is_lt(1n+Fl.Val.length(u), 15n), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, u}})))},
        _ => PairT{Fs.Ask.if(Bool.and(Sd.Name.is_eq(k, Sn.Session.name.do()), True{}), None{}, y), Fs.Turn.none{}},
        _ => r => PairT.eq(r),
        _ => if.none(Sd.Name.is_eq(k, Sn.Session.name.do()), y), {==},
        if.none(Sd.Name.is_eq(k, Sn.Session.name.do()), y),
        c0 => c1 => one.ctor(Nat.is_lt(2n+Fl.Val.length(c1), 15n), k, j, y, c0, c1))
    case False{}:
      Vf.val.at.f2(11n, 12n, PairT, ws,
        u => PairT{Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.lab{j}, Some{Fs.Live{y, Fl.Val.chain(u)}}), Got(k, Bool.pick(Maybe<&2, Fl.Val>, Nat.is_eq(0n, Fl.Val.length(u)) && False{}, None{}, Fl.Fields.ctor(Nat.is_lt(1n+Fl.Val.length(u), 15n), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, u}})))},
        _ => PairT{Fs.Ask.if(Bool.and(Sd.Name.is_eq(k, Sn.Session.name.do()), True{}), None{}, y), Fs.Turn.none{}},
        _ => r => PairT.eq(r),
        _ => if.none(Sd.Name.is_eq(k, Sn.Session.name.do()), y), {==},
        if.yes(Sd.Name.is_eq(k, Sn.Session.name.do()), None{}, y),
        c0 => c1 => one.ctor(Nat.is_lt(2n+Fl.Val.length(c1), 15n), k, j, y, c0, c1))

def ctor.rest(ws: Fl.Val, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val) ->
  {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.lab{j}, Some{Fs.Live{y, Fl.Val.chain(ws)}}) == Got(k, Ds.Fields.open(Some{Fl.View{j, Fl.Val.con{y, ws}}}, 15n)) : Fs.Turn}:
  ctor.rest.if(Sd.Name.is_eq(j, Sl.Name.leaf()), ws, k, j, y)

def ctor.zero(ws: Fl.Val, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>) ->
  {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.lab{j}, Fs.Val.live(Fl.Val.chain(ws))) == Got(k, Ds.Fields.open(Some{Fl.View{j, ws}}, 15n)) : Fs.Turn}:
  Vf.val.at.f(12n, PairT, ws,
    u => PairT{Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.lab{j}, Fs.Val.live(Fl.Val.chain(u))), Got(k, Ds.Fields.open(Some{Fl.View{j, u}}, 15n))},
    _ => PairT{Fs.Turn.none{}, Fs.Turn.none{}},
    _ => r => PairT.eq(r),
    _ => {==}, {==},
    c0 => c1 => ctor.rest(c1, k, j, c0))

def view.zero(m: Maybe<&2, Fl.View>, +k: List<&2, Word(8n)>) ->
  {Fs.Ask.fields(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Two.live(Fl.View.two(m))) == Got(k, Ds.Fields.open(m, 15n)) : Fs.Turn}:
  match m:
    case Some{Fl.View{+j, +ws}}: ctor.zero(ws, k, j)
    case None{}: {==}

def tup.zero(q: Bk.Quan, +c0: Fl.Val, +c1: Fl.Val, +k: List<&2, Word(8n)>, +good: Ss.T(Re.Val.is_good(Fl.Val.tup{q, c0, c1}, Re.Place.value{}))) ->
  {Fs.Ask.fields(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.live(Fl.Val.tup{q, c0, c1})) == Got(k, Ds.Strict.fields(15n, Fl.Val.tup{q, c0, c1})) : Fs.Turn}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: pairs.one(c1, k, c0, tup.b(c0, c1, good))
    case Bk.Quan.Q2{}: {==}

# the pairs b after the label k
def pairs(b: Fl.Val, +k: List<&2, Word(8n)>, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> {Fs.Ask.fields(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.live(b)) == Got(k, Ds.Strict.fields(15n, b)) : Fs.Turn}:
  Vf.val.at.f2(0n, 3n, PairT, b,
    u => PairT{Fs.Ask.fields(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.live(u)), Got(k, Ds.Strict.fields(15n, u))},
    u => PairT{Fs.Ask.fields(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Two.live(Fl.View.two(Fl.Val.view(u)))), Got(k, Ds.Fields.open(Fl.Val.view(u), 15n))},
    u => r => @+g: Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> PairT.eq(r),
    u => _ => view.zero(Fl.Val.view(u), k), {==},
    c0 => _ => end.zero(Sd.Name.is_eq(c0, Pg.Program.name.unit()), k),
    q => c0 => c1 => g => tup.zero(q, c0, c1, k, g))(good)

# a constructor
def self.two(ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, list: Ss.T(Is.list(ws))) -> {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(ws)}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, ws}}) : Fs.Turn}:
  Vf.val.list_elim(ws, u => Is.list(u),
    u => {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(u)}}) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, u}}) : Fs.Turn},
    list, {==},
    _ => if.yes(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.bytes(a), b),
    _ => _ => _ => {==})

def self.one(ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val, list: Ss.T(Is.list(ws))) -> {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Fs.Val.live(Fl.Val.chain(ws))) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, ws}) : Fs.Turn}:
  Vf.val.at.f(12n, PairT, ws,
    u => PairT{Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Fs.Val.live(Fl.Val.chain(u))), Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, u})},
    _ => PairT{Fs.Turn.none{}, Fs.Turn.none{}},
    u => r => Ss.T(Is.list(u)) -> PairT.eq(r),
    _ => _ => {==}, {==},
    c0 => c1 => l => self.two(c1, k, a, c0, l))(list)

def self(vs: Fl.Val, +k: List<&2, Word(8n)>, list: Ss.T(Is.list(vs))) -> {Fs.Ask.fields(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.live(Fl.Val.chain(vs))) == Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), vs) : Fs.Turn}:
  Vf.val.at.f(12n, PairT, vs,
    u => PairT{Fs.Ask.fields(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.live(Fl.Val.chain(u))), Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), u)},
    _ => PairT{Fs.Turn.none{}, Fs.Turn.none{}},
    u => r => Ss.T(Is.list(u)) -> PairT.eq(r),
    _ => _ => {==}, {==},
    c0 => c1 => l => self.one(c1, k, c0, l))(list)

def tup.ask(a: Fl.Val, +b: Fl.Val, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> {Fs.Val.ask(Fs.Val.live(Fl.Val.tup{Bk.Quan.Q1{}, a, b})) == Ask.of(Dr.Read(Fl.Val.tup{Bk.Quan.Q1{}, a, b})) : Fs.Turn}:
  Vf.val.at.f(0n, PairT, a,
    u => PairT{Fs.Val.ask(Fs.Val.live(Fl.Val.tup{Bk.Quan.Q1{}, u, b})), Ask.of(Dr.Read(Fl.Val.tup{Bk.Quan.Q1{}, u, b}))},
    _ => PairT{Fs.Turn.none{}, Fs.Turn.none{}},
    _ => r => PairT.eq(r),
    _ => {==}, {==},
    c0 => pairs(b, c0, good))

# LEMMA: the request that a value is
def ask.read(v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> {Fs.Val.ask(Fs.Val.live(v)) == Ask.of(Dr.Read(v)) : Fs.Turn}:
  match v:
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}: tup.ask(c0, c1, tup.b(c0, c1, good))
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}: {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}: {==}
    case Fl.Val.ctor{+c0, +c1}: self(c1, c0, list.of(c1, K.and.r(Nat.is_lt(Fl.Val.length(c1), 16n), Re.Val.is_good(c1, Re.Place.fields{}), good)))
    case Fl.Val.nat{0n}: {==}
    case Fl.Val.nat{1n+_}: {==}
    case Fl.Val.u32{U32{_}}: {==}
    case Fl.Val.word{0n, _}: {==}
    case Fl.Val.word{1n+_, WCon{_, _}}: {==}
    case Fl.Val.lab{_}: {==}
    case Fl.Val.rfl{}: {==}
    case Fl.Val.opq{}: {==}
    case Fl.Val.odd{_}: {==}
    case Fl.Val.fun{_, _}: {==}
    case Fl.Val.exp{_, _}: {==}
    case Fl.Val.nil{}: {==}
    case Fl.Val.con{_, _}: {==}
