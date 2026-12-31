# The request that a value is, for a small book
# ============================================
#
# ask.read of ../done_ask.bend. The front end cannot say its list.of, a second use of Vf.val.con.rec, in a book with Rt.output: here list.of is a plain recursion.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Session/impl.bend as Sn
import ../../../../Shared/proofs/kit.bend as K
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Flow/spec.bend as Fs
import ../../../Flow/proofs/view.bend as Vf
import ../../impl.bend as Sl
import ../rel.bend as Re
import ../sim_spec.bend as Ss
import ../done_spec.bend as Ds
import ../done_read.bend as Dr
import ../../../../Shared/proofs/nums.bend as Nu
import ../done_ask.bend as Da

def ask9.list.of(vs: Fl.Val, good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Ss.T(Da.Is.list(vs)):
  match vs:
    case Fl.Val.con{+a, +b}:
      ask9.list.of(b, K.and.r(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), good))
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.lab{_}:
      good
    case Fl.Val.rfl{}:
      good
    case Fl.Val.opq{}:
      good
    case Fl.Val.tup{_, _, _}:
      good
    case Fl.Val.ctor{_, _}:
      good
    case Fl.Val.nat{_}:
      good
    case Fl.Val.u32{_}:
      good
    case Fl.Val.word{_, _}:
      good
    case Fl.Val.odd{_}:
      good
    case Fl.Val.fun{_, _}:
      good
    case Fl.Val.exp{_, _}:
      good

def ask9.last(-yes: Bool, +a: Fl.Val, +b: Fl.Val, v: Fl.Val, h: {Dr.Is.last(v) == True{} : Bool}) -> {Fs.Turn.none{} == Da.Ask.at(yes, Fl.Val.con{a, Fl.Val.con{b, v}}) : Fs.Turn}:
  g9 = {Vf.val.at.f(11n, Fs.Turn, v, u => Da.Ask.at(yes, Fl.Val.con{a, Fl.Val.con{b, u}}), _ => Fs.Turn.none{}, u => r => {Dr.Is.last(u) == True{} : Bool} -> {Fs.Turn.none{} == r : Fs.Turn},
    _ => _ => {==}, {==}, h0 => K.ff({Fs.Turn.none{} == Da.Ask.at(yes, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}) : Fs.Turn}, h0)) : {Dr.Is.last(v) == True{} : Bool} -> {Fs.Turn.none{} == Da.Ask.at(yes, Fl.Val.con{a, Fl.Val.con{b, v}}) : Fs.Turn}}
  g9(h)

def ask9.rest(-yes: Bool, +a: Fl.Val, v: Fl.Val, h: {Dr.Is.rest(v) == True{} : Bool}) -> {Fs.Turn.none{} == Da.Ask.at(yes, Fl.Val.con{a, v}) : Fs.Turn}:
  g9 = {Vf.val.at.f(12n, Fs.Turn, v, u => Da.Ask.at(yes, Fl.Val.con{a, u}), _ => Fs.Turn.none{}, u => r => {Dr.Is.rest(u) == True{} : Bool} -> {Fs.Turn.none{} == r : Fs.Turn},
    _ => _ => {==}, {==}, c0 => c1 => h0 => ask9.last(yes, a, c0, c1, h0)) : {Dr.Is.rest(v) == True{} : Bool} -> {Fs.Turn.none{} == Da.Ask.at(yes, Fl.Val.con{a, v}) : Fs.Turn}}
  g9(h)

def ask9.other(-yes: Bool, v: Fl.Val, h: {Dr.Is.other(v) == True{} : Bool}) -> {Fs.Turn.none{} == Da.Ask.at(yes, v) : Fs.Turn}:
  g = {Vf.val.at.f(12n, Fs.Turn, v, u => Da.Ask.at(yes, u), _ => Fs.Turn.none{}, u => r => {Dr.Is.other(u) == True{} : Bool} -> {Fs.Turn.none{} == r : Fs.Turn},
    _ => _ => {==}, {==}, c0 => c1 => h0 => ask9.rest(yes, c0, c1, h0)) : {Dr.Is.other(v) == True{} : Bool} -> {Fs.Turn.none{} == Da.Ask.at(yes, v) : Fs.Turn}}
  g(h)

def ask9.if.yes(yes: Bool, -bs: Maybe<&2, List<&2, Word(8n)>>, -f: Fl.Val) -> {Fs.Ask.if(Bool.and(yes, True{}), bs, f) == Fs.Ask.if(yes, bs, f) : Fs.Turn}:
  match yes:
    case True{}: {==}
    case False{}: {==}

def ask9.if.no(yes: Bool, -bs: Maybe<&2, List<&2, Word(8n)>>, -f: Fl.Val) -> {Fs.Ask.if(Bool.and(yes, False{}), bs, f) == Fs.Turn.none{} : Fs.Turn}:
  match yes:
    case True{}: {==}
    case False{}: {==}

def ask9.if.none(yes: Bool, -f: Fl.Val) -> {Fs.Ask.if(Bool.and(yes, True{}), None{}, f) == Fs.Turn.none{} : Fs.Turn}:
  match yes:
    case True{}: {==}
    case False{}: {==}

def ask9.tup.b(+a: Fl.Val, +b: Fl.Val, +good: Ss.T(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}) && Re.Val.is_good(b, Re.Place.value{}))) -> Ss.T(Re.Val.is_good(b, Re.Place.value{})):
  K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), good)

def ask9.more.map(F: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val, +z: Fl.Val) ->
  {Fs.Turn.none{} == Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{z, vs}, F)))) : Fs.Turn}:
  match F:
    case Some{+vs}: ask9.other(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{x, Fl.Val.con{y, Fl.Val.con{z, vs}}}, {==})
    case None{}: {==}

def ask9.more.ctor(e: Bool, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val, +j: List<&2, Word(8n)>, +ws: Fl.Val) ->
  {Fs.Turn.none{} == Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, ws})))) : Fs.Turn}:
  match e:
    case True{}: ask9.other(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{x, Fl.Val.con{y, Fl.Val.con{Fl.Val.lab{j}, ws}}}, {==})
    case False{}: {==}

def ask9.two.ctor(e: Bool, +k: List<&2, Word(8n)>, +x: Fl.Val, +j: List<&2, Word(8n)>, +y: Fl.Val, +ws: Fl.Val) ->
  {Fs.Turn.none{} == Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}))) : Fs.Turn}:
  match e:
    case True{}: ask9.other(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}}, {==})
    case False{}: {==}

def ask9.one.ctor(e: Bool, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val, +z: Fl.Val, +ws: Fl.Val) -> {Fs.Turn.none{} == Da.Got(k, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, Fl.Val.con{z, ws}}})) : Fs.Turn}:
  match e:
    case True{}: ask9.other(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, Fl.Val.con{z, ws}}}, {==})
    case False{}: {==}

def ask9.end.zero(e: Bool, +k: List<&2, Word(8n)>) -> {Fs.Turn.none{} == Da.Got(k, Fl.Fields.end(e)) : Fs.Turn}:
  match e:
    case True{}: {==}
    case False{}: {==}

def ask9.end.one(e: Bool, +k: List<&2, Word(8n)>, +x: Fl.Val) -> {Fs.Turn.none{} == Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Fl.Fields.end(e))) : Fs.Turn}:
  match e:
    case True{}: {==}
    case False{}: {==}

def ask9.end.two(e: Bool, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val) -> {Fs.Ask.if(Bool.and(Sd.Name.is_eq(k, Sn.Session.name.do()), e), Fs.Val.bytes(x), y) == Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Fl.Fields.end(e)))) : Fs.Turn}:
  match e:
    case True{}: ask9.if.yes(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.bytes(x), y)
    case False{}: ask9.if.no(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.bytes(x), y)

def ask9.view.two(m: Maybe<&2, Fl.View>, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val) ->
  {Fs.Turn.none{} == Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Ds.Fields.open(m, 13n)))) : Fs.Turn}:
  match m:
    case Some{Fl.View{+c0, +c1}}:
      %Dr.open.ctor(Ds.View.leaf(Some{Fl.View{c0, c1}}), Nat.is_lt(Fl.Val.length(c1), 13n), Fl.Val.con{Fl.Val.lab{c0}, c1}) : {Fs.Turn.none{} == Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, _))) : Fs.Turn}
      ask9.more.ctor(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{c0, c1}})), Nat.is_lt(Fl.Val.length(c1), 13n)), k, x, y, c0, c1)
    case None{}: {==}

def ask9.tup.two(q: Bk.Quan, +c0: Fl.Val, +c1: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val) ->
  {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{y, Fl.Val.tup{q, c0, c1}}}) == Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Ds.Strict.fields(13n, Fl.Val.tup{q, c0, c1})))) : Fs.Turn}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: ask9.more.map(Ds.Strict.fields(12n, c1), k, x, y, c0)
    case Bk.Quan.Q2{}: {==}

def Ask9.PairT.eq(r: Da.PairT) -> Type:
  match r:
    case Da.PairT{l, rhs}: {l == rhs : Fs.Turn}

def ask9.pairs.two(b: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val) -> {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{y, b}}) == Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Ds.Strict.fields(13n, b)))) : Fs.Turn}:
  Vf.val.at.f2(0n, 3n, Da.PairT, b,
    u => Da.PairT{Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{y, u}}), Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Ds.Strict.fields(13n, u))))},
    u => Da.PairT{Fs.Turn.none{}, Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Ds.Fields.open(Fl.Val.view(u), 13n))))},
    _ => r => Ask9.PairT.eq(r),
    u => ask9.view.two(Fl.Val.view(u), k, x, y), {==},
    c0 => ask9.end.two(Sd.Name.is_eq(c0, Pg.Program.name.unit()), k, x, y),
    q => c0 => c1 => ask9.tup.two(q, c0, c1, k, x, y))

def ask9.ctor.one(ws: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val, +j: List<&2, Word(8n)>, list: Ss.T(Da.Is.list(ws))) ->
  {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(ws)}}) == Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n))) : Fs.Turn}:
  Vf.val.list_elim(ws, u => Da.Is.list(u),
    u => {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(u)}}) == Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, u}}, 14n))) : Fs.Turn},
    list, {==},
    _ => ask9.if.yes(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.bytes(x), Fl.Val.lab{j}),
    c0 => c1 => _ =>
      (%Dr.open.ctor(Ds.View.leaf(Some{Fl.View{j, Fl.Val.con{c0, c1}}}), Nat.is_lt(1n+Fl.Val.length(c1), 14n), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{c0, c1}}) : {Fs.Turn.none{} == Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, _)) : Fs.Turn};
      ask9.two.ctor(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{j, Fl.Val.con{c0, c1}}})), Nat.is_lt(1n+Fl.Val.length(c1), 14n)), k, x, j, c0, c1)))

def ask9.view.list(v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Da.View.List(Fl.Val.view(v)):
  match v:
    case Fl.Val.ctor{_, +c1}: ask9.list.of(c1, K.and.r(Nat.is_lt(Fl.Val.length(c1), Nu.n16()), Re.Val.is_good(c1, Re.Place.fields{}), good))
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

def ask9.view.one(m: Maybe<&2, Fl.View>, +k: List<&2, Word(8n)>, +x: Fl.Val, l: Da.View.List(m)) ->
  {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Fs.Two.live(Fl.View.two(m))) == Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(m, 14n))) : Fs.Turn}:
  match m:
    case Some{Fl.View{+j, +ws}}: ask9.ctor.one(ws, k, x, j, l)
    case None{}: {==}

def ask9.tup.one(q: Bk.Quan, +c0: Fl.Val, +c1: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val) ->
  {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Fs.Val.live(Fl.Val.tup{q, c0, c1})) == Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Strict.fields(14n, Fl.Val.tup{q, c0, c1}))) : Fs.Turn}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: ask9.pairs.two(c1, k, x, c0)
    case Bk.Quan.Q2{}: {==}

def ask9.pairs.one(b: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Fs.Val.live(b)) == Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Strict.fields(14n, b))) : Fs.Turn}:
  g9 = {Vf.val.at.f2(0n, 3n, Da.PairT, b,
    u => Da.PairT{Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Fs.Val.live(u)), Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Strict.fields(14n, u)))},
    u => Da.PairT{Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Fs.Two.live(Fl.View.two(Fl.Val.view(u)))), Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Fl.Val.view(u), 14n)))},
    u => r => @+g: Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> Ask9.PairT.eq(r),
    u => g => ask9.view.one(Fl.Val.view(u), k, x, ask9.view.list(u, g)), {==},
    c0 => _ => ask9.end.one(Sd.Name.is_eq(c0, Pg.Program.name.unit()), k, x),
    q => c0 => c1 => g => ask9.tup.one(q, c0, c1, k, x)) : @+x9: Ss.T(Re.Val.is_good(b, Re.Place.value{})) -> {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), x, Fs.Val.live(b)) == Da.Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Strict.fields(14n, b))) : Fs.Turn}}
  g9(good)

def ask9.ctor.rest.if(b: Bool, ws: Fl.Val, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val) ->
  {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.lab{j}, Some{Fs.Live{y, Fl.Val.chain(ws)}}) == Da.Got(k, Bool.pick(Maybe<&2, Fl.Val>, Nat.is_eq(0n, Fl.Val.length(ws)) && b, None{}, Fl.Fields.ctor(Nat.is_lt(1n+Fl.Val.length(ws), 15n), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}))) : Fs.Turn}:
  match b:
    case True{}:
      Vf.val.at.f2(11n, 12n, Da.PairT, ws,
        u => Da.PairT{Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.lab{j}, Some{Fs.Live{y, Fl.Val.chain(u)}}), Da.Got(k, Bool.pick(Maybe<&2, Fl.Val>, Nat.is_eq(0n, Fl.Val.length(u)) && True{}, None{}, Fl.Fields.ctor(Nat.is_lt(1n+Fl.Val.length(u), 15n), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, u}})))},
        _ => Da.PairT{Fs.Ask.if(Bool.and(Sd.Name.is_eq(k, Sn.Session.name.do()), True{}), None{}, y), Fs.Turn.none{}},
        _ => r => Ask9.PairT.eq(r),
        _ => ask9.if.none(Sd.Name.is_eq(k, Sn.Session.name.do()), y), {==},
        ask9.if.none(Sd.Name.is_eq(k, Sn.Session.name.do()), y),
        c0 => c1 => ask9.one.ctor(Nat.is_lt(2n+Fl.Val.length(c1), 15n), k, j, y, c0, c1))
    case False{}:
      Vf.val.at.f2(11n, 12n, Da.PairT, ws,
        u => Da.PairT{Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.lab{j}, Some{Fs.Live{y, Fl.Val.chain(u)}}), Da.Got(k, Bool.pick(Maybe<&2, Fl.Val>, Nat.is_eq(0n, Fl.Val.length(u)) && False{}, None{}, Fl.Fields.ctor(Nat.is_lt(1n+Fl.Val.length(u), 15n), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, u}})))},
        _ => Da.PairT{Fs.Ask.if(Bool.and(Sd.Name.is_eq(k, Sn.Session.name.do()), True{}), None{}, y), Fs.Turn.none{}},
        _ => r => Ask9.PairT.eq(r),
        _ => ask9.if.none(Sd.Name.is_eq(k, Sn.Session.name.do()), y), {==},
        ask9.if.yes(Sd.Name.is_eq(k, Sn.Session.name.do()), None{}, y),
        c0 => c1 => ask9.one.ctor(Nat.is_lt(2n+Fl.Val.length(c1), 15n), k, j, y, c0, c1))

def ask9.ctor.rest(ws: Fl.Val, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val) ->
  {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.lab{j}, Some{Fs.Live{y, Fl.Val.chain(ws)}}) == Da.Got(k, Ds.Fields.open(Some{Fl.View{j, Fl.Val.con{y, ws}}}, 15n)) : Fs.Turn}:
  ask9.ctor.rest.if(Sd.Name.is_eq(j, Sl.Name.leaf()), ws, k, j, y)

def ask9.ctor.zero(ws: Fl.Val, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>) ->
  {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.lab{j}, Fs.Val.live(Fl.Val.chain(ws))) == Da.Got(k, Ds.Fields.open(Some{Fl.View{j, ws}}, 15n)) : Fs.Turn}:
  Vf.val.at.f(12n, Da.PairT, ws,
    u => Da.PairT{Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.lab{j}, Fs.Val.live(Fl.Val.chain(u))), Da.Got(k, Ds.Fields.open(Some{Fl.View{j, u}}, 15n))},
    _ => Da.PairT{Fs.Turn.none{}, Fs.Turn.none{}},
    _ => r => Ask9.PairT.eq(r),
    _ => {==}, {==},
    c0 => c1 => ask9.ctor.rest(c1, k, j, c0))

def ask9.view.zero(m: Maybe<&2, Fl.View>, +k: List<&2, Word(8n)>) ->
  {Fs.Ask.fields(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Two.live(Fl.View.two(m))) == Da.Got(k, Ds.Fields.open(m, 15n)) : Fs.Turn}:
  match m:
    case Some{Fl.View{+j, +ws}}: ask9.ctor.zero(ws, k, j)
    case None{}: {==}

def ask9.tup.zero(q: Bk.Quan, +c0: Fl.Val, +c1: Fl.Val, +k: List<&2, Word(8n)>, +good: Ss.T(Re.Val.is_good(Fl.Val.tup{q, c0, c1}, Re.Place.value{}))) ->
  {Fs.Ask.fields(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.live(Fl.Val.tup{q, c0, c1})) == Da.Got(k, Ds.Strict.fields(15n, Fl.Val.tup{q, c0, c1})) : Fs.Turn}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: ask9.pairs.one(c1, k, c0, ask9.tup.b(c0, c1, good))
    case Bk.Quan.Q2{}: {==}

def ask9.pairs(b: Fl.Val, +k: List<&2, Word(8n)>, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> {Fs.Ask.fields(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.live(b)) == Da.Got(k, Ds.Strict.fields(15n, b)) : Fs.Turn}:
  g9 = {Vf.val.at.f2(0n, 3n, Da.PairT, b,
    u => Da.PairT{Fs.Ask.fields(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.live(u)), Da.Got(k, Ds.Strict.fields(15n, u))},
    u => Da.PairT{Fs.Ask.fields(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Two.live(Fl.View.two(Fl.Val.view(u)))), Da.Got(k, Ds.Fields.open(Fl.Val.view(u), 15n))},
    u => r => @+g: Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> Ask9.PairT.eq(r),
    u => _ => ask9.view.zero(Fl.Val.view(u), k), {==},
    c0 => _ => ask9.end.zero(Sd.Name.is_eq(c0, Pg.Program.name.unit()), k),
    q => c0 => c1 => g => ask9.tup.zero(q, c0, c1, k, g)) : @+x9: Ss.T(Re.Val.is_good(b, Re.Place.value{})) -> {Fs.Ask.fields(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.live(b)) == Da.Got(k, Ds.Strict.fields(15n, b)) : Fs.Turn}}
  g9(good)

def ask9.self.two(ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, list: Ss.T(Da.Is.list(ws))) -> {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(ws)}}) == Da.Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, ws}}) : Fs.Turn}:
  Vf.val.list_elim(ws, u => Da.Is.list(u),
    u => {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Some{Fs.Live{b, Fl.Val.chain(u)}}) == Da.Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, Fl.Val.con{b, u}}) : Fs.Turn},
    list, {==},
    _ => ask9.if.yes(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.bytes(a), b),
    _ => _ => _ => {==})

def ask9.self.one(ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val, list: Ss.T(Da.Is.list(ws))) -> {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Fs.Val.live(Fl.Val.chain(ws))) == Da.Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, ws}) : Fs.Turn}:
  g9 = {Vf.val.at.f(12n, Da.PairT, ws,
    u => Da.PairT{Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Fs.Val.live(Fl.Val.chain(u))), Da.Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, u})},
    _ => Da.PairT{Fs.Turn.none{}, Fs.Turn.none{}},
    u => r => Ss.T(Da.Is.list(u)) -> Ask9.PairT.eq(r),
    _ => _ => {==}, {==},
    c0 => c1 => l => ask9.self.two(c1, k, a, c0, l)) : Ss.T(Da.Is.list(ws)) -> {Fs.Ask.end(Sd.Name.is_eq(k, Sn.Session.name.do()), a, Fs.Val.live(Fl.Val.chain(ws))) == Da.Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), Fl.Val.con{a, ws}) : Fs.Turn}}
  g9(list)

def ask9.self(vs: Fl.Val, +k: List<&2, Word(8n)>, list: Ss.T(Da.Is.list(vs))) -> {Fs.Ask.fields(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.live(Fl.Val.chain(vs))) == Da.Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), vs) : Fs.Turn}:
  g9 = {Vf.val.at.f(12n, Da.PairT, vs,
    u => Da.PairT{Fs.Ask.fields(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.live(Fl.Val.chain(u))), Da.Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), u)},
    _ => Da.PairT{Fs.Turn.none{}, Fs.Turn.none{}},
    u => r => Ss.T(Da.Is.list(u)) -> Ask9.PairT.eq(r),
    _ => _ => {==}, {==},
    c0 => c1 => l => ask9.self.one(c1, k, c0, l)) : Ss.T(Da.Is.list(vs)) -> {Fs.Ask.fields(Sd.Name.is_eq(k, Sn.Session.name.do()), Fs.Val.live(Fl.Val.chain(vs))) == Da.Ask.at(Sd.Name.is_eq(k, Sn.Session.name.do()), vs) : Fs.Turn}}
  g9(list)

def ask9.tup.ask(a: Fl.Val, +b: Fl.Val, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> {Fs.Val.ask(Fs.Val.live(Fl.Val.tup{Bk.Quan.Q1{}, a, b})) == Da.Ask.of(Dr.Read(Fl.Val.tup{Bk.Quan.Q1{}, a, b})) : Fs.Turn}:
  Vf.val.at.f(0n, Da.PairT, a,
    u => Da.PairT{Fs.Val.ask(Fs.Val.live(Fl.Val.tup{Bk.Quan.Q1{}, u, b})), Da.Ask.of(Dr.Read(Fl.Val.tup{Bk.Quan.Q1{}, u, b}))},
    _ => Da.PairT{Fs.Turn.none{}, Fs.Turn.none{}},
    _ => r => Ask9.PairT.eq(r),
    _ => {==}, {==},
    c0 => ask9.pairs(b, c0, good))

def ask.read(v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> {Fs.Val.ask(Fs.Val.live(v)) == Da.Ask.of(Dr.Read(v)) : Fs.Turn}:
  match v:
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}: ask9.tup.ask(c0, c1, ask9.tup.b(c0, c1, good))
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}: {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}: {==}
    case Fl.Val.ctor{+c0, +c1}: ask9.self(c1, c0, ask9.list.of(c1, K.and.r(Nat.is_lt(Fl.Val.length(c1), Nu.n16()), Re.Val.is_good(c1, Re.Place.fields{}), good)))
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
