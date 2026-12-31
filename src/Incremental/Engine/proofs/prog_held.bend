# The engine: the homes of a tested program
# =========================================
#
# The engine tests only the homes that it looked at (Us). Of the other ones it knows that they
# were right in the last program (Kept). Here both give, for each home of the new table (Hs):
# its object is the one of the engine now (object), it is there for the start or for a home
# that names it (held), and each home that it names is there or has no def (there).

import Base
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/shared/proofs/home_order.bend as O
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/ctrl.bend as Ct
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ../core.bend as Co
import ../spec.bend as Sp
import ./sets.bend as St
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./tab_laws.bend as Tl
import ./prog_one.bend as Po
import ../../../Shared/proofs/bools.bend as Bo
import ./prog_names.bend as Pn
import ./prog_looked.bend as Pl
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../../../Compiler/Native/proofs/same.bend as Same
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/parts.bend as Pt

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def F(b: Bool) -> Data:
  {b == False{} : Bool}

# What the law is about
# ---------------------

# n, h, ds, t, ts: the engine, its book and its turns; as: what it was asked for since then;
# js, ps: what the search proposes; ss: the homes that the start names now
type Cx is Data:
  Cx{n: Op.Seed<Ob.Obj>, h: Op.Ops(Ob.Obj, Lk.Linked), ds: List<&2, Bk.Def>, t: Tn.Turn, ts: Tn.Turns(), as: List<&2, Nt.Home>, js: List<&2, Nt.Home>, ps: Hm.Homes<Wk.Seen<Ob.Obj>>, ss: List<&2, Nt.Home>}

def Seed(c: Cx) -> Op.Seed<Ob.Obj>:
  match c:
    case Cx{n, _, _, _, _, _, _, _, _}:
      n

def Ops(c: Cx) -> Op.Ops(Ob.Obj, Lk.Linked):
  match c:
    case Cx{_, h, _, _, _, _, _, _, _}:
      h

def Ds(c: Cx) -> List<&2, Bk.Def>:
  match c:
    case Cx{_, _, ds, _, _, _, _, _, _}:
      ds

def One(c: Cx) -> Tn.Turn:
  match c:
    case Cx{_, _, _, t, _, _, _, _, _}:
      t

def Rest(c: Cx) -> Tn.Turns():
  match c:
    case Cx{_, _, _, _, ts, _, _, _, _}:
      ts

def Asks(c: Cx) -> List<&2, Nt.Home>:
  match c:
    case Cx{_, _, _, _, _, as, _, _, _}:
      as

def Js(c: Cx) -> List<&2, Nt.Home>:
  match c:
    case Cx{_, _, _, _, _, _, js, _, _}:
      js

def Ps(c: Cx) -> Hm.Homes<Wk.Seen<Ob.Obj>>:
  match c:
    case Cx{_, _, _, _, _, _, _, ps, _}:
      ps

def Ss(c: Cx) -> List<&2, Nt.Home>:
  match c:
    case Cx{_, _, _, _, _, _, _, _, ss}:
      ss

# the engine with its last program, and the engine now
def Old(+c: Cx) -> En.Engine:
  Op.run(Ops(c), Seed(c))

def New(+c: Cx) -> En.Engine:
  Op.run(Op.asks(Ob.Obj, Lk.Linked, Asks(c), Ops(c)), Seed(c))

def Last(+c: Cx) -> Co.Last<Ob.Obj, Lk.Linked>:
  En.Engine.last(Old(c))

def Marks(+c: Cx) -> Co.Picked:
  En.Last.changes(Last(c))

# the homes that were looked at, and the tables before and now
def Us(+c: Cx) -> List<&2, Nt.Home>:
  La.Looked(Ob.Obj, Lk.Linked, Last(c), Js(c))

def Was(+c: Cx) -> Hm.Homes<Wk.Seen<Ob.Obj>>:
  En.Last.homes(Last(c))

def Hs(+c: Cx) -> Hm.Homes<Wk.Seen<Ob.Obj>>:
  En.Homes.renew(Us(c), Ps(c), New(c), Was(c))

# the last program
def Reg(+c: Cx) -> G.Reg(Ob.Obj):
  Tn.Turns.homes(Con{One(c), Rest(c)})

def Obj(+c: Cx, +i: Nt.Home) -> Maybe<&2, Ob.Obj>:
  La.Object(Op.Seed.fuel(Ob.Obj, Seed(c)), Ds(c), i)

def Given(+c: Cx) -> Data:
  K.P2(Op.Same(Ob.Obj, Lk.Linked, Ds(c), Ops(c)), K.P2(La.Kept(Seed(c), Ops(c), Con{One(c), Rest(c)}), T(En.Homes.are_program(Us(c), Hs(c), Was(c), En.Last.start(Last(c)), Ss(c), New(c)))))

# The parts of what is given
# --------------------------

def given.same(+c: Cx, g: Given(c)) -> Op.Same(Ob.Obj, Lk.Linked, Ds(c), Ops(c)):
  (a, _) = g
  a

def given.kept(+c: Cx, g: Given(c)) -> La.Kept(Seed(c), Ops(c), Con{One(c), Rest(c)}):
  (_, (a, _)) = g
  a

def given.fine(+c: Cx, g: Given(c)) -> T(En.Homes.are_program(Us(c), Hs(c), Was(c), En.Last.start(Last(c)), Ss(c), New(c))):
  (_, (_, a)) = g
  a

def kept.good(-t: Tn.Turn, -r: Tn.Turns(), -la: Co.Last<Ob.Obj, Lk.Linked>, -st: En.Engine, k: La.Kept.in(Con{t, r}, la, st)) -> St.Good(En.Last.changes(la)):
  (_, (_, (_, (_, (a, _))))) = k
  a

def kept.table(-t: Tn.Turn, -r: Tn.Turns(), -la: Co.Last<Ob.Obj, Lk.Linked>, -st: En.Engine, k: La.Kept.in(Con{t, r}, la, st)) -> La.Table(En.Last.homes(la), Tn.Turns.homes(Con{t, r})):
  (_, (_, (_, (_, (_, (a, _)))))) = k
  a

def kept.stay(-t: Tn.Turn, -r: Tn.Turns(), -la: Co.Last<Ob.Obj, Lk.Linked>, -st: En.Engine, k: La.Kept.in(Con{t, r}, la, st)) -> La.Stay(Tn.Turns.homes(Con{t, r}), la, st):
  (_, (_, (_, (_, (_, (_, a)))))) = k
  a

def kept.odd(-t: Tn.Turn, -r: Tn.Turns(), -la: Co.Last<Ob.Obj, Lk.Linked>, -st: En.Engine, k: La.Kept.in(Con{t, r}, la, st)) -> Tn.Odd(Tn.Turns.homes(Con{t, r}), En.Last.odd(la)):
  (_, (_, (a, _))) = k
  a

def good(+c: Cx, g: Given(c)) -> St.Good(Marks(c)):
  kept.good(One(c), Rest(c), Last(c), Old(c), given.kept(c, g))

def table(+c: Cx, g: Given(c)) -> La.Table(Was(c), Reg(c)):
  kept.table(One(c), Rest(c), Last(c), Old(c), given.kept(c, g))

def stay(+c: Cx, g: Given(c)) -> La.Stay(Reg(c), Last(c), Old(c)):
  kept.stay(One(c), Rest(c), Last(c), Old(c), given.kept(c, g))

def odd(+c: Cx, g: Given(c)) -> Tn.Odd(Reg(c), En.Last.odd(Last(c))):
  kept.odd(One(c), Rest(c), Last(c), Old(c), given.kept(c, g))

# the three parts of the test
def starts.held(+c: Cx, g: Given(c)) -> T(En.Homes.are_held(En.Last.start(Last(c)), Hs(c), Ss(c))):
  +a = En.Homes.are_held(En.Last.start(Last(c)), Hs(c), Ss(c))
  +b = En.Homes.are_there(Ss(c), Hs(c), En.Engine.defs(New(c)))
  K.and.l(a, b, K.and.l(Bool.and(a, b), En.Homes.are_fine(Us(c), Hs(c), Was(c), Ss(c), New(c)), given.fine(c, g)))

def starts.there(+c: Cx, g: Given(c)) -> T(En.Homes.are_there(Ss(c), Hs(c), En.Engine.defs(New(c)))):
  +a = En.Homes.are_held(En.Last.start(Last(c)), Hs(c), Ss(c))
  +b = En.Homes.are_there(Ss(c), Hs(c), En.Engine.defs(New(c)))
  K.and.r(a, b, K.and.l(Bool.and(a, b), En.Homes.are_fine(Us(c), Hs(c), Was(c), Ss(c), New(c)), given.fine(c, g)))

def looked.fine(+c: Cx, g: Given(c)) -> T(En.Homes.are_fine(Us(c), Hs(c), Was(c), Ss(c), New(c))):
  +a = En.Homes.are_held(En.Last.start(Last(c)), Hs(c), Ss(c))
  +b = En.Homes.are_there(Ss(c), Hs(c), En.Engine.defs(New(c)))
  K.and.r(Bool.and(a, b), En.Homes.are_fine(Us(c), Hs(c), Was(c), Ss(c), New(c)), given.fine(c, g))

# A home of the last program
# --------------------------

def stay.if(c: Cmp, +h: Nt.Home, +i: Nt.Home, +q: Ob.Obj, +o: Ob.Obj, -m: Maybe<&2, Nb.Part>, +la: Co.Last<Ob.Obj, Lk.Linked>, +st: En.Engine, ec: {Hm.Home.cmp(h, i) == c : Cmp}, e: {G.Its(Ob.Obj, Lb.Sorted.find.if(Nb.Part, c, Pt.Part{i, q}, u => m)) == Some{o} : Maybe<&2, Ob.Obj>},
  a: La.Stays(i, q, la, st), more: ({G.Its(Ob.Obj, m) == Some{o} : Maybe<&2, Ob.Obj>} -> La.Stays(h, o, la, st))) -> La.Stays(h, o, la, st):
  match c:
    case LT{}:
      K.none.some(Ob.Obj, La.Stays(h, o, la, st), o, e)
    case EQ{}:
      %K.some.inj(Ob.Obj, q, o, e) : La.Stays(h, _, la, st)
      %Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec)) : La.Stays(_, q, la, st)
      a
    case GT{}:
      more(e)

def stay.at(gs: G.Reg(Ob.Obj), +h: Nt.Home, +o: Ob.Obj, e: {G.Get(Ob.Obj, gs, h) == Some{o} : Maybe<&2, Ob.Obj>}, +la: Co.Last<Ob.Obj, Lk.Linked>, +st: En.Engine, s: La.Stay(gs, la, st)) -> La.Stays(h, o, la, st):
  match gs:
    case Nil{}:
      K.none.some(Ob.Obj, La.Stays(h, o, la, st), o, e)
    case Con{Pt.Part{+i, +q}, +rest}:
      (a, b) = s
      stay.if(Hm.Home.cmp(h, i), h, i, q, o, G.Find(Ob.Obj, rest, h), la, st, {==}, e, a, x => stay.at(rest, h, o, x, la, st, b))

def stays.seen(-i: Nt.Home, -o: Ob.Obj, -la: Co.Last<Ob.Obj, Lk.Linked>, -st: En.Engine, s: La.Stays(i, o, la, st)) -> {Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, En.Last.homes(la))) == Some{o} : Maybe<&2, Ob.Obj>}:
  (a, _) = s
  a

def stays.held(-i: Nt.Home, -o: Ob.Obj, -la: Co.Last<Ob.Obj, Lk.Linked>, -st: En.Engine, s: La.Stays(i, o, la, st)) -> T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, En.Last.homes(la)), i, En.Last.homes(la), En.Last.start(la))):
  (_, (a, _)) = s
  a

# what a home without a mark has
def Quiet(+i: Nt.Home, +o: Ob.Obj, +la: Co.Last<Ob.Obj, Lk.Linked>, +st: En.Engine) -> Data:
  K.P2({En.Engine.object(i, st) == Some{o} : Maybe<&2, Ob.Obj>}, T(En.Homes.are_there(Ob.Obj.homes(o, Nil{}), En.Last.homes(la), En.Engine.defs(st))))

def unless.no(b: Bool, -p: Data, e: F(b), h: La.Unless(b, p)) -> p:
  match b:
    case True{}:
      K.ft(p, e)
    case False{}:
      h

def stays.quiet(+i: Nt.Home, +o: Ob.Obj, +la: Co.Last<Ob.Obj, Lk.Linked>, +st: En.Engine, q: F(Co.Picked.has(En.Last.changes(la), Be.Home.name(i))), s: La.Stays(i, o, la, st)) -> Quiet(i, o, la, st):
  (_, (_, a)) = s
  unless.no(Co.Picked.has(En.Last.changes(la), Be.Home.name(i)), Quiet(i, o, la, st), q, a)

def was.if(m: Maybe<&2, Wk.Seen<Ob.Obj>>, x: Maybe<&2, Ob.Obj>, +c: Cx, +i: Nt.Home, +g: Given(c), +em: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Was(c)) == m : Maybe<&2, Wk.Seen<Ob.Obj>>}, +ex: {G.Get(Ob.Obj, Reg(c), i) == x : Maybe<&2, Ob.Obj>}) -> {Wk.Seen.obj(Ob.Obj, m) == x : Maybe<&2, Ob.Obj>}:
  match m x:
    case _ Some{+q}:
      %em : {Wk.Seen.obj(Ob.Obj, _) == Some{q} : Maybe<&2, Ob.Obj>}
      stays.seen(i, q, Last(c), Old(c), stay.at(Reg(c), i, q, ex, Last(c), Old(c), stay(c, g)))
    case None{} None{}:
      {==}
    case Some{+s} None{}:
      +has = {(%Equal.sym(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Was(c)), Some{s}, em) : T(Maybe.is_some(&2, Wk.Seen<Ob.Obj>, _)); {==}) : T(Wk.Homes.has(Wk.Seen<Ob.Obj>, i, Was(c)))}
      K.ff({Wk.Seen.obj(Ob.Obj, Some{s}) == None{} : Maybe<&2, Ob.Obj>}, (%ex : T(Maybe.is_some(&2, Ob.Obj, _)); Po.table.at(i, Was(c), Reg(c), has, table(c, g))))

# FACT: the old table has the objects of the last program
def was(+c: Cx, +i: Nt.Home, +g: Given(c)) -> {Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Was(c))) == G.Get(Ob.Obj, Reg(c), i) : Maybe<&2, Ob.Obj>}:
  was.if(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Was(c)), G.Get(Ob.Obj, Reg(c), i), c, i, g, {==}, {==})

# what is known of a home of the old table
def was.stays(+c: Cx, +i: Nt.Home, +g: Given(c), +s: Wk.Seen<Ob.Obj>, +o: Ob.Obj, +e: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Was(c)) == Some{s} : Maybe<&2, Wk.Seen<Ob.Obj>>}, eo: {Wk.Seen.obj(Ob.Obj, Some{s}) == Some{o} : Maybe<&2, Ob.Obj>}) -> La.Stays(i, o, Last(c), Old(c)):
  stay.at(Reg(c), i, o, Equal.trans(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, Reg(c), i), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Was(c))), Some{o}, Equal.sym(Maybe<&2, Ob.Obj>, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Was(c))), G.Get(Ob.Obj, Reg(c), i), was(c, i, g)),
    (%Equal.sym(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Was(c)), Some{s}, e) : {Wk.Seen.obj(Ob.Obj, _) == Some{o} : Maybe<&2, Ob.Obj>}; eo)), Last(c), Old(c), stay(c, g))

# Marks
# -----

def not.by(b: Bool, -a: Bool, f: (T(b) -> T(a)), n: F(a)) -> F(b):
  match b:
    case True{}:
      Pl.not.both(a, f({==}), n, F(True{}))
    case False{}:
      {==}

# a home whose def has a mark was looked at
def marked(+c: Cx, i: Nt.Home, +g: Given(c), d: T(E.Def.is(i)), e: T(Co.Picked.has(Marks(c), Be.Home.name(i)))) -> T(En.Homes.are_in(Us(c), i)):
  match i:
    case Nt.Home.rt{}:
      K.ff(T(En.Homes.are_in(Us(c), Nt.Home.rt{})), d)
    case Nt.Home.def{+s, +k}:
      +ks = Co.Picked.names(Marks(c))
      Pl.once.has(Be.Names.homes(ks, Js(c)), Nt.Home.def{s, k}, {==}, Pl.names.homes(ks, Js(c), s, k, Bo.or.l(Co.Names.has(ks, k), En.Homes.are_in(Js(c), Nt.Home.def{s, k}), (%St.picked.has(Marks(c), k, good(c, g)) : T(_); e))))

def quiet(+c: Cx, +i: Nt.Home, +g: Given(c), +d: T(E.Def.is(i)), n: F(En.Homes.are_in(Us(c), i))) -> F(Co.Picked.has(Marks(c), Be.Home.name(i))):
  not.by(Co.Picked.has(Marks(c), Be.Home.name(i)), En.Homes.are_in(Us(c), i), x => marked(c, i, g, d, x), n)

# The new table
# -------------

def some.def(i: Nt.Home, -hs: Hm.Homes<Wk.Seen<Ob.Obj>>, e: T(Wk.Homes.has(Wk.Seen<Ob.Obj>, i, hs))) -> T(E.Def.is(i)):
  match i:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      e

def has.some(-TO: Data, +i: Nt.Home, +hs: Hm.Homes<Wk.Seen<TO>>, -s: Wk.Seen<TO>, e: {Hm.Homes.get(Wk.Seen<TO>, i, hs) == Some{s} : Maybe<&2, Wk.Seen<TO>>}) -> T(Wk.Homes.has(Wk.Seen<TO>, i, hs)):
  %Equal.sym(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, i, hs), Some{s}, e) : T(Maybe.is_some(&2, Wk.Seen<TO>, _))
  {==}

# a home that was looked at is as the search proposes, with its object now; the others stay
def new.in(+c: Cx, +i: Nt.Home, d: T(E.Def.is(i)), e: T(En.Homes.are_in(Us(c), i))) -> {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Pl.Now(Ob.Obj, Ob.Obj, Lk.Linked, i, Ps(c), New(c)) : Maybe<&2, Wk.Seen<Ob.Obj>>}:
  (%e : {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Bool.pick(Maybe<&2, Wk.Seen<Ob.Obj>>, _, Pl.Now(Ob.Obj, Ob.Obj, Lk.Linked, i, Ps(c), New(c)), Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Was(c))) : Maybe<&2, Wk.Seen<Ob.Obj>>}; Pl.renew.get(Us(c), Ps(c), New(c), Was(c), i, d))

def new.out(+c: Cx, +i: Nt.Home, d: T(E.Def.is(i)), e: F(En.Homes.are_in(Us(c), i))) -> {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Was(c)) : Maybe<&2, Wk.Seen<Ob.Obj>>}:
  (%e : {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Bool.pick(Maybe<&2, Wk.Seen<Ob.Obj>>, _, Pl.Now(Ob.Obj, Ob.Obj, Lk.Linked, i, Ps(c), New(c)), Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Was(c))) : Maybe<&2, Wk.Seen<Ob.Obj>>}; Pl.renew.get(Us(c), Ps(c), New(c), Was(c), i, d))

def now.object(m: Maybe<&2, Wk.Seen<Ob.Obj>>, x: Maybe<&2, Ob.Obj>, +s: Wk.Seen<Ob.Obj>, +o: Ob.Obj, e: {Co.Seen.with(Ob.Obj, m, x) == Some{s} : Maybe<&2, Wk.Seen<Ob.Obj>>}, eo: {Wk.Seen.obj(Ob.Obj, Some{s}) == Some{o} : Maybe<&2, Ob.Obj>}) -> {x == Some{o} : Maybe<&2, Ob.Obj>}:
  match m x:
    case Some{Wk.Seen{_, +k, +q}} Some{+o0}:
      Equal.trans(Maybe<&2, Ob.Obj>, Some{o0}, Wk.Seen.obj(Ob.Obj, Some{s}), Some{o}, Equal.cong(Maybe<&2, Wk.Seen<Ob.Obj>>, Maybe<&2, Ob.Obj>, y => Wk.Seen.obj(Ob.Obj, y), Some{Wk.Seen{o0, k, q}}, Some{s}, e), eo)
    case Some{Wk.Seen{_, _, _}} None{}:
      K.none.some(Wk.Seen<Ob.Obj>, {None{} == Some{o} : Maybe<&2, Ob.Obj>}, s, e)
    case None{} Some{+o0}:
      K.none.some(Wk.Seen<Ob.Obj>, {Some{o0} == Some{o} : Maybe<&2, Ob.Obj>}, s, e)
    case None{} None{}:
      K.none.some(Wk.Seen<Ob.Obj>, {None{} == Some{o} : Maybe<&2, Ob.Obj>}, s, e)

# an object is there after more questions
def object.asks(as: List<&2, Nt.Home>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +i: Nt.Home, +o: Ob.Obj, has: {En.Engine.object(i, Op.run(h, n)) == Some{o} : Maybe<&2, Ob.Obj>}) -> {En.Engine.object(i, Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n)) == Some{o} : Maybe<&2, Ob.Obj>}:
  match as:
    case Nil{}:
      has
    case Con{Nt.Home.def{+s, +k}, +rest}:
      La.an_object_stays(n, Op.asks(Ob.Obj, Lk.Linked, rest, h), s, k, i, o, object.asks(rest, n, h, i, o, has))
    case Con{Nt.Home.rt{}, +rest}:
      object.asks(rest, n, h, i, o, has)

# what is known of a home that was not looked at
def old.quiet(+c: Cx, +i: Nt.Home, +g: Given(c), +d: T(E.Def.is(i)), +n: F(En.Homes.are_in(Us(c), i)), +s: Wk.Seen<Ob.Obj>, +o: Ob.Obj, +e: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Some{s} : Maybe<&2, Wk.Seen<Ob.Obj>>}, eo: {Wk.Seen.obj(Ob.Obj, Some{s}) == Some{o} : Maybe<&2, Ob.Obj>}) -> Quiet(i, o, Last(c), Old(c)):
  stays.quiet(i, o, Last(c), Old(c), quiet(c, i, g, d, n), was.stays(c, i, g, s, o, Equal.trans(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Was(c)), Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)), Some{s}, Equal.sym(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)), Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Was(c)), new.out(c, i, d, n)), e), eo))

def quiet.object(-i: Nt.Home, -o: Ob.Obj, -la: Co.Last<Ob.Obj, Lk.Linked>, -st: En.Engine, q: Quiet(i, o, la, st)) -> {En.Engine.object(i, st) == Some{o} : Maybe<&2, Ob.Obj>}:
  (a, _) = q
  a

def quiet.there(-i: Nt.Home, -o: Ob.Obj, -la: Co.Last<Ob.Obj, Lk.Linked>, -st: En.Engine, q: Quiet(i, o, la, st)) -> T(En.Homes.are_there(Ob.Obj.homes(o, Nil{}), En.Last.homes(la), En.Engine.defs(st))):
  (_, a) = q
  a

def object.if(b: Bool, +c: Cx, +i: Nt.Home, +g: Given(c), +d: T(E.Def.is(i)), +s: Wk.Seen<Ob.Obj>, +o: Ob.Obj, +e: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Some{s} : Maybe<&2, Wk.Seen<Ob.Obj>>}, eo: {Wk.Seen.obj(Ob.Obj, Some{s}) == Some{o} : Maybe<&2, Ob.Obj>}, +eb: {En.Homes.are_in(Us(c), i) == b : Bool}) -> {En.Engine.object(i, New(c)) == Some{o} : Maybe<&2, Ob.Obj>}:
  match b:
    case True{}:
      now.object(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Ps(c)), En.Engine.object(i, New(c)), s, o, Equal.trans(Maybe<&2, Wk.Seen<Ob.Obj>>, Pl.Now(Ob.Obj, Ob.Obj, Lk.Linked, i, Ps(c), New(c)), Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)), Some{s}, Equal.sym(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)), Pl.Now(Ob.Obj, Ob.Obj, Lk.Linked, i, Ps(c), New(c)), new.in(c, i, d, eb)), e), eo)
    case False{}:
      object.asks(Asks(c), Seed(c), Ops(c), i, o, quiet.object(i, o, Last(c), Old(c), old.quiet(c, i, g, d, eb, s, o, e, eo)))

# FACT: a home of the new table has the object that the engine has now
def object(+c: Cx, +i: Nt.Home, +g: Given(c), +s: Wk.Seen<Ob.Obj>, +o: Ob.Obj, +e: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Some{s} : Maybe<&2, Wk.Seen<Ob.Obj>>}, eo: {Wk.Seen.obj(Ob.Obj, Some{s}) == Some{o} : Maybe<&2, Ob.Obj>}) -> {En.Engine.object(i, New(c)) == Some{o} : Maybe<&2, Ob.Obj>}:
  object.if(En.Homes.are_in(Us(c), i), c, i, g, some.def(i, Hs(c), has.some(Ob.Obj, i, Hs(c), s, e)), s, o, e, eo, {==})

# A compile of the book
# ---------------------

def same.now(+c: Cx, g: Given(c)) -> Op.Same(Ob.Obj, Lk.Linked, Ds(c), Op.asks(Ob.Obj, Lk.Linked, Asks(c), Ops(c))):
  %Equal.sym(List<&2, Bk.Def>, Op.book(Ob.Obj, Lk.Linked, Op.asks(Ob.Obj, Lk.Linked, Asks(c), Ops(c))), Op.book(Ob.Obj, Lk.Linked, Ops(c)), Op.asks.book(Ob.Obj, Lk.Linked, Asks(c), Ops(c))) : Sp.Books.same(Ds(c), _)
  given.same(c, g)

def got.object.if(m: Maybe<&2, Wk.Out<Ob.Obj>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: En.Engine, +o: Ob.Obj, e: {Maybe.map(&2, Wk.Out<Ob.Obj>, Ob.Obj, x => Wk.Out.obj(Ob.Obj, x), m) == Some{o} : Maybe<&2, Ob.Obj>}) -> {La.Got.obj(En.Engine, En.Engine.look(m, s, k, st)) == Some{o} : Maybe<&2, Ob.Obj>}:
  match m:
    case Some{Wk.Out{_, _, _}}:
      e
    case None{}:
      K.none.some(Ob.Obj, {La.Got.obj(En.Engine, En.Engine.look(None{}, s, k, st)) == Some{o} : Maybe<&2, Ob.Obj>}, o, e)

def got.object(i: Nt.Home, +st: En.Engine, +o: Ob.Obj, e: {En.Engine.object(i, st) == Some{o} : Maybe<&2, Ob.Obj>}) -> {La.Got.obj(En.Engine, En.Engine.get(st, i)) == Some{o} : Maybe<&2, Ob.Obj>}:
  match i:
    case Nt.Home.rt{}:
      e
    case Nt.Home.def{+s, +k}:
      got.object.if(En.Entry.out(Nm.Trie.get(Co.Entry<Ob.Obj>, k, En.Engine.entries(st)), s), s, k, st, o, e)

# FACT: this object is the one of a fresh compile
def compiled(+c: Cx, +i: Nt.Home, g: Given(c), +o: Ob.Obj, e: {En.Engine.object(i, New(c)) == Some{o} : Maybe<&2, Ob.Obj>}) -> {Obj(c, i) == Some{o} : Maybe<&2, Ob.Obj>}:
  Equal.trans(Maybe<&2, Ob.Obj>, Obj(c, i), La.Got.obj(En.Engine, En.Engine.get(New(c), i)), Some{o}, Equal.sym(Maybe<&2, Ob.Obj>, La.Got.obj(En.Engine, En.Engine.get(New(c), i)), Obj(c, i), La.an_object(Seed(c), Op.asks(Ob.Obj, Lk.Linked, Asks(c), Ops(c)), Ds(c), same.now(c, g), i)), got.object(i, New(c), o, e))

# an object of some functions
def Made(+o: Ob.Obj) -> Data:
  Sigma<&2, &2, List<&2, Nt.Fun>, fs => {o == Ob.Obj.of(fs) : Ob.Obj}>

def made.opt(o: Dr.Opt, -ks: List<&2, List<&2, Word(8n)>>, -b: Bd.Book, +ob: Ob.Obj, e: {La.Got.obj(Bd.Book, Wk.Got{Some{Wk.Out.of(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, o, ks)}, b}) == Some{ob} : Maybe<&2, Ob.Obj>}) -> Made(ob):
  match o:
    case Dr.Opt{+bs, _}:
      (Sl.Home.funs(~Tune.limits(), bs), Equal.sym(Ob.Obj, Ob.Obj.of(Sl.Home.funs(~Tune.limits(), bs)), ob, K.some.inj(Ob.Obj, Ob.Obj.of(Sl.Home.funs(~Tune.limits(), bs)), ob, e)))

def made.known(kn: Bd.Known, +s: Nt.Side, +d: Bk.Def, -b: Bd.Book, +ob: Ob.Obj, e: {La.Got.obj(Bd.Book, Wk.Got{Some{Bui.Known.out(kn, s, d)}, b}) == Some{ob} : Maybe<&2, Ob.Obj>}) -> Made(ob):
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      +r = Bd.Scope.of(~Tune.limits(), Bd.Def.names(d), ifs)
      made.opt(Bd.Def.opt(~Tune.limits(), s, n, fd, sg, r, Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d), Bd.Scope.names(r), b, ob, e)

def made.def(m: Maybe<&2, Bk.Def>, +kn: Bd.Known, +s: Nt.Side, -b: Bd.Book, +ob: Ob.Obj, e: {La.Got.obj(Bd.Book, Wk.Got{Bui.Known.made(m, kn, s), b}) == Some{ob} : Maybe<&2, Ob.Obj>}) -> Made(ob):
  match m:
    case Some{+d}:
      made.known(kn, s, d, b, ob, e)
    case None{}:
      K.none.some(Ob.Obj, Made(ob), ob, e)

def made(+f: Nat, +ds: List<&2, Bk.Def>, i: Nt.Home, +ob: Ob.Obj, e: {La.Object(f, ds, i) == Some{ob} : Maybe<&2, Ob.Obj>}) -> Made(ob):
  match i:
    case Nt.Home.rt{}:
      K.none.some(Ob.Obj, Made(ob), ob, e)
    case Nt.Home.def{+s, +k}:
      made.def(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(f, ds), s, Op.Fresh.book(f, ds), ob, e)

def names.made(+o: Ob.Obj, m: Made(o), +j: Nt.Home, e: T(En.Homes.are_in(Ob.Obj.homes(o, Nil{}), j))) -> T(En.Obj.names(o, j)):
  (+fs, +eo) = m
  %Equal.sym(Ob.Obj, o, Ob.Obj.of(fs), eo) : T(En.Obj.names(_, j))
  Pn.names.found(fs, j, (%eo : T(En.Homes.are_in(Ob.Obj.homes(_, Nil{}), j)); e))

# Homes without a def
# -------------------

def free.if(m: Maybe<&2, Bk.Def>, -kn: Bd.Known, -s: Nt.Side, -b: Bd.Book, e: T(Bool.not(Maybe.is_some(&2, Bk.Def, m)))) -> {La.Got.obj(Bd.Book, Wk.Got{Bui.Known.made(m, kn, s), b}) == None{} : Maybe<&2, Ob.Obj>}:
  match m:
    case Some{+d}:
      K.ff({La.Got.obj(Bd.Book, Wk.Got{Bui.Known.made(Some{d}, kn, s), b}) == None{} : Maybe<&2, Ob.Obj>}, e)
    case None{}:
      {==}

# FACT: a compile makes nothing of a home without a def
def free.none(+c: Cx, j: Nt.Home, g: Given(c), e: T(Be.Home.is_free(j, En.Engine.defs(New(c))))) -> {Obj(c, j) == None{} : Maybe<&2, Ob.Obj>}:
  match j:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k}:
      free.if(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Ds(c))), Op.Fresh(Op.Seed.fuel(Ob.Obj, Seed(c)), Ds(c)), s, Op.Fresh.book(Op.Seed.fuel(Ob.Obj, Seed(c)), Ds(c)), (%La.the_defs(Seed(c), Op.asks(Ob.Obj, Lk.Linked, Asks(c), Ops(c)), Ds(c), same.now(c, g), k) : T(Bool.not(Maybe.is_some(&2, Bk.Def, _))); e))

def free.now(+c: Cx, j: Nt.Home, +g: Given(c), e: T(Be.Home.is_free(j, En.Engine.defs(Old(c))))) -> T(Be.Home.is_free(j, En.Engine.defs(New(c)))):
  match j:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{_, +k}:
      +old = Nm.Trie.get(Bk.Def, k, En.Engine.defs(Old(c)))
      +now = Nm.Trie.get(Bk.Def, k, En.Engine.defs(New(c)))
      +all = Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Ds(c)))
      %Equal.sym(Maybe<&2, Bk.Def>, now, all, La.the_defs(Seed(c), Op.asks(Ob.Obj, Lk.Linked, Asks(c), Ops(c)), Ds(c), same.now(c, g), k)) : T(Bool.not(Maybe.is_some(&2, Bk.Def, _)))
      (%La.the_defs(Seed(c), Ops(c), Ds(c), given.same(c, g), k) : T(Bool.not(Maybe.is_some(&2, Bk.Def, _))); e)

# The users of a home
# -------------------

# FACT: a home that names j is among the homes of the users of j
def user(+c: Cx, i: Nt.Home, +o: Ob.Obj, +e: {En.Engine.object(i, New(c)) == Some{o} : Maybe<&2, Ob.Obj>}, +j: Nt.Home, in: T(En.Homes.are_in(Ob.Obj.homes(o, Nil{}), j))) -> T(En.Homes.are_in(Be.Names.homes(Co.Home.users(j, En.Engine.users(New(c))), Nil{}), i)):
  match i:
    case Nt.Home.rt{}:
      K.none.some(Ob.Obj, T(En.Homes.are_in(Be.Names.homes(Co.Home.users(j, En.Engine.users(New(c))), Nil{}), Nt.Home.rt{})), o, e)
    case Nt.Home.def{+s, +k}:
      +ks = Co.Home.users(j, En.Engine.users(New(c)))
      Pl.names.homes(ks, Nil{}, s, k, Bo.or.l(Co.Names.has(ks, k), False{}, Po.uses.at(Ob.Obj.homes(o, Nil{}), k, En.Engine.users(New(c)), j, La.the_users(Seed(c), Op.asks(Ob.Obj, Lk.Linked, Asks(c), Ops(c)), Nt.Home.def{s, k}, o, e), in)))

# Each home is there for another one
# ----------------------------------

# the test of a home that was looked at, and of those that its old object names
def tested(+c: Cx, +i: Nt.Home, +g: Given(c), e: T(En.Homes.are_in(Us(c), i))) -> T(En.Seen.is_fine(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)), i, Hs(c), Ss(c), New(c))):
  K.and.l(En.Seen.is_fine(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)), i, Hs(c), Ss(c), New(c)), En.Homes.are_held(En.Seen.homes(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Was(c))), Hs(c), Ss(c)), Pl.fine.at(Us(c), Hs(c), Was(c), Ss(c), New(c), i, looked.fine(c, g), e))

def tested.old(+c: Cx, +i: Nt.Home, +g: Given(c), e: T(En.Homes.are_in(Us(c), i))) -> T(En.Homes.are_held(En.Seen.homes(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Was(c))), Hs(c), Ss(c))):
  K.and.r(En.Seen.is_fine(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)), i, Hs(c), Ss(c), New(c)), En.Homes.are_held(En.Seen.homes(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Was(c))), Hs(c), Ss(c)), Pl.fine.at(Us(c), Hs(c), Was(c), Ss(c), New(c), i, looked.fine(c, g), e))

def held.in(+c: Cx, +i: Nt.Home, +g: Given(c), +o: Ob.Obj, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<Ob.Obj>>}, b: T(En.Homes.are_in(Us(c), i))) -> T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)), i, Hs(c), Ss(c))):
  +all = {(%e : T(En.Seen.is_fine(_, i, Hs(c), Ss(c), New(c))); tested(c, i, g, b)) : T(Bool.and(En.Seen.is_held(Some{Wk.Seen{o, r, p}}, i, Hs(c), Ss(c)), En.Homes.are_there(Ob.Obj.homes(o, Nil{}), Hs(c), En.Engine.defs(New(c)))))}
  %Equal.sym(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)), Some{Wk.Seen{o, r, p}}, e) : T(En.Seen.is_held(_, i, Hs(c), Ss(c)))
  K.and.l(En.Seen.is_held(Some{Wk.Seen{o, r, p}}, i, Hs(c), Ss(c)), En.Homes.are_there(Ob.Obj.homes(o, Nil{}), Hs(c), En.Engine.defs(New(c))), all)

# h: the home that i is there for. b: h was looked at
def held.by(b: Bool, +c: Cx, +i: Nt.Home, +g: Given(c), +o: Ob.Obj, +r: Nat, +h: Nt.Home, +e: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Some{Wk.Seen{o, r, Some{h}}} : Maybe<&2, Wk.Seen<Ob.Obj>>}, +q: Ob.Obj, +r1: Nat, +p1: Maybe<&2, Nt.Home>, +em: {Hm.Homes.get(Wk.Seen<Ob.Obj>, h, Was(c)) == Some{Wk.Seen{q, r1, p1}} : Maybe<&2, Wk.Seen<Ob.Obj>>}, +a: T(Bool.and(Nat.is_lt(r1, r), En.Obj.names(q, i))),
  eb: {En.Homes.are_in(Us(c), h) == b : Bool}) -> T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)), i, Hs(c), Ss(c))):
  match b:
    case True{}:
      Pl.held.at(Ob.Obj.homes(q, Nil{}), Hs(c), Ss(c), i, (%em : T(En.Homes.are_held(En.Seen.homes(_), Hs(c), Ss(c))); tested.old(c, h, g, eb)), Po.names.in(q, i, K.and.r(Nat.is_lt(r1, r), En.Obj.names(q, i), a)))
    case False{}:
      %Equal.sym(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)), Some{Wk.Seen{o, r, Some{h}}}, e) : T(En.Seen.is_held(_, i, Hs(c), Ss(c)))
      %Equal.sym(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, Hs(c)), Hm.Homes.get(Wk.Seen<Ob.Obj>, h, Was(c)), new.out(c, h, some.def(h, Was(c), has.some(Ob.Obj, h, Was(c), Wk.Seen{q, r1, p1}, em)), eb)) : T(En.Seen.is_over(_, i, r))
      %Equal.sym(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, Was(c)), Some{Wk.Seen{q, r1, p1}}, em) : T(En.Seen.is_over(_, i, r))
      a

def held.for(m: Maybe<&2, Wk.Seen<Ob.Obj>>, +c: Cx, +i: Nt.Home, +g: Given(c), +o: Ob.Obj, +r: Nat, +h: Nt.Home, +e: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Some{Wk.Seen{o, r, Some{h}}} : Maybe<&2, Wk.Seen<Ob.Obj>>}, +em: {Hm.Homes.get(Wk.Seen<Ob.Obj>, h, Was(c)) == m : Maybe<&2, Wk.Seen<Ob.Obj>>}, +a: T(En.Seen.is_over(m, i, r))) -> T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)), i, Hs(c), Ss(c))):
  match m:
    case None{}:
      K.ff(T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)), i, Hs(c), Ss(c))), a)
    case Some{Wk.Seen{+q, +r1, +p1}}:
      held.by(En.Homes.are_in(Us(c), h), c, i, g, o, r, h, e, q, r1, p1, em, a, {==})

# a home that was not looked at: it was there for p before
def held.out(p: Maybe<&2, Nt.Home>, +c: Cx, +i: Nt.Home, +g: Given(c), +o: Ob.Obj, +r: Nat, +e: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<Ob.Obj>>}, a: T(En.Seen.is_held(Some{Wk.Seen{o, r, p}}, i, Was(c), En.Last.start(Last(c))))) -> T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)), i, Hs(c), Ss(c))):
  match p:
    case None{}:
      Pl.held.at(En.Last.start(Last(c)), Hs(c), Ss(c), i, starts.held(c, g), a)
    case Some{+h}:
      held.for(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, Was(c)), c, i, g, o, r, h, e, {==}, a)

def held.if(b: Bool, +c: Cx, +i: Nt.Home, +g: Given(c), +o: Ob.Obj, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<Ob.Obj>>}, +eb: {En.Homes.are_in(Us(c), i) == b : Bool}) -> T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)), i, Hs(c), Ss(c))):
  match b:
    case True{}:
      held.in(c, i, g, o, r, p, e, eb)
    case False{}:
      +ew = {Equal.trans(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Was(c)), Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)), Some{Wk.Seen{o, r, p}}, Equal.sym(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)), Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Was(c)), new.out(c, i, some.def(i, Hs(c), has.some(Ob.Obj, i, Hs(c), Wk.Seen{o, r, p}, e)), eb)), e) : {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Was(c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<Ob.Obj>>}}
      held.out(p, c, i, g, o, r, e, (%ew : T(En.Seen.is_held(_, i, Was(c), En.Last.start(Last(c)))); stays.held(i, o, Last(c), Old(c), was.stays(c, i, g, Wk.Seen{o, r, p}, o, ew, {==}))))

# FACT: each home of the new table is there for the start, or for a home that names it
def held(+c: Cx, +i: Nt.Home, +g: Given(c), +o: Ob.Obj, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<Ob.Obj>>}) -> T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)), i, Hs(c), Ss(c))):
  held.if(En.Homes.are_in(Us(c), i), c, i, g, o, r, p, e, {==})

# No home is missed
# -----------------

def missed.apart(start: Bool, +apart: Bool, h: T(Bool.not(Ct.Or.then(start, u => Bool.not(apart))))) -> T(apart):
  match start:
    case True{}:
      K.ff(T(apart), h)
    case False{}:
      %Bo.not.not(apart) : T(_)
      h

def none.of(-TO: Data, m: Maybe<&2, Wk.Seen<TO>>, e: F(Maybe.is_some(&2, Wk.Seen<TO>, m))) -> {m == None{} : Maybe<&2, Wk.Seen<TO>>}:
  match m:
    case Some{+s}:
      K.ft({Some{s} == None{} : Maybe<&2, Wk.Seen<TO>>}, e)
    case None{}:
      {==}

# the home j is gone, but i names it. f: j has no def
def missed.if(f: Bool, +c: Cx, +i: Nt.Home, +g: Given(c), +o: Ob.Obj, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<Ob.Obj>>}, +j: Nt.Home, +in: T(En.Homes.are_in(Ob.Obj.homes(o, Nil{}), j)), a: T(Bool.not(En.Home.is_missed(f, Co.Home.users(j, En.Engine.users(New(c))), j, Hs(c), Ss(c))))) -> T(f):
  match f:
    case True{}:
      {==}
    case False{}:
      +start = En.Homes.are_in(Ss(c), j)
      +us = Be.Names.homes(Co.Home.users(j, En.Engine.users(New(c))), Nil{})
      +m = En.Homes.are_apart(us, j, Hs(c))
      +ob = {object(c, i, g, Wk.Seen{o, r, p}, o, e, {==}) : {En.Engine.object(i, New(c)) == Some{o} : Maybe<&2, Ob.Obj>}}
      Pl.not.both(En.Obj.names(o, j), names.made(o, made(Op.Seed.fuel(Ob.Obj, Seed(c)), Ds(c), i, o, compiled(c, i, g, o, ob)), j, in),
        K.not.t(En.Obj.names(o, j), (%e : T(Bool.not(En.Seen.names(_, j))); Pl.apart.at(us, j, Hs(c), i, missed.apart(start, m, a), user(c, i, o, ob, j, in)))), T(False{}))

# b: j was looked at
def gone.if(b: Bool, +c: Cx, +i: Nt.Home, +g: Given(c), +o: Ob.Obj, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<Ob.Obj>>}, +j: Nt.Home, +in: T(En.Homes.are_in(Ob.Obj.homes(o, Nil{}), j)), +w: T(Wk.Homes.has(Wk.Seen<Ob.Obj>, j, Was(c))), +n: F(Wk.Homes.has(Wk.Seen<Ob.Obj>, j, Hs(c))), +eb: {En.Homes.are_in(Us(c), j) == b : Bool}) -> T(Be.Home.is_free(j, En.Engine.defs(New(c)))):
  match b:
    case True{}:
      missed.if(Be.Home.is_free(j, En.Engine.defs(New(c))), c, i, g, o, r, p, e, j, in, (%none.of(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, j, Hs(c)), n) : T(En.Seen.is_fine(_, j, Hs(c), Ss(c), New(c))); tested(c, j, g, eb)))
    case False{}:
      Pl.not.both(Wk.Homes.has(Wk.Seen<Ob.Obj>, j, Hs(c)), (%Equal.sym(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, j, Hs(c)), Hm.Homes.get(Wk.Seen<Ob.Obj>, j, Was(c)), new.out(c, j, some.def(j, Was(c), w), eb)) : T(Maybe.is_some(&2, Wk.Seen<Ob.Obj>, _)); w), n, T(Be.Home.is_free(j, En.Engine.defs(New(c)))))

# b: j is there now
def fits.if(b: Bool, +c: Cx, +i: Nt.Home, +g: Given(c), +o: Ob.Obj, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<Ob.Obj>>}, +j: Nt.Home, +in: T(En.Homes.are_in(Ob.Obj.homes(o, Nil{}), j)), +w: T(Wk.Homes.has(Wk.Seen<Ob.Obj>, j, Was(c))), +eb: {Wk.Homes.has(Wk.Seen<Ob.Obj>, j, Hs(c)) == b : Bool}) -> T(Pl.Fits(Ob.Obj, j, Hs(c), En.Engine.defs(New(c)))):
  match b:
    case True{}:
      Bo.or.l(Wk.Homes.has(Wk.Seen<Ob.Obj>, j, Hs(c)), Be.Home.is_free(j, En.Engine.defs(New(c))), eb)
    case False{}:
      Bo.or.r(Wk.Homes.has(Wk.Seen<Ob.Obj>, j, Hs(c)), Be.Home.is_free(j, En.Engine.defs(New(c))), gone.if(En.Homes.are_in(Us(c), j), c, i, g, o, r, p, e, j, in, w, eb, {==}))

# a home that i names, when i was not looked at
def fits(+c: Cx, +i: Nt.Home, +g: Given(c), +o: Ob.Obj, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<Ob.Obj>>}, +q: Quiet(i, o, Last(c), Old(c)), +j: Nt.Home, +in: T(En.Homes.are_in(Ob.Obj.homes(o, Nil{}), j))) -> T(Pl.Fits(Ob.Obj, j, Hs(c), En.Engine.defs(New(c)))):
  Bo.or.case(Wk.Homes.has(Wk.Seen<Ob.Obj>, j, Was(c)), Be.Home.is_free(j, En.Engine.defs(Old(c))), T(Pl.Fits(Ob.Obj, j, Hs(c), En.Engine.defs(New(c)))), Pl.there.at(Ob.Obj.homes(o, Nil{}), Was(c), En.Engine.defs(Old(c)), j, quiet.there(i, o, Last(c), Old(c), q), in),
    x => fits.if(Wk.Homes.has(Wk.Seen<Ob.Obj>, j, Hs(c)), c, i, g, o, r, p, e, j, in, x, {==}), x => Bo.or.r(Wk.Homes.has(Wk.Seen<Ob.Obj>, j, Hs(c)), Be.Home.is_free(j, En.Engine.defs(New(c))), free.now(c, j, g, x)))

# js are homes of ls
def Sub(js: List<&2, Nt.Home>, +ls: List<&2, Nt.Home>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      K.P2(T(En.Homes.are_in(ls, j)), Sub(rest, ls))

def sub.con(js: List<&2, Nt.Home>, +ls: List<&2, Nt.Home>, +h: Nt.Home, s: Sub(js, ls)) -> Sub(js, Con{h, ls}):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (a, b) = s
      (Po.homes.tail(h, ls, j, a), sub.con(rest, ls, h, b))

def sub.refl(js: List<&2, Nt.Home>) -> Sub(js, js):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (Po.homes.head(j, rest, j, Same.home.refl(j)), sub.con(rest, rest, j, sub.refl(rest)))

def there.out(js: List<&2, Nt.Home>, +c: Cx, +i: Nt.Home, +g: Given(c), +o: Ob.Obj, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<Ob.Obj>>}, +q: Quiet(i, o, Last(c), Old(c)), s: Sub(js, Ob.Obj.homes(o, Nil{}))) -> T(En.Homes.are_there(js, Hs(c), En.Engine.defs(New(c)))):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      (a, b) = s
      K.and.i(Pl.Fits(Ob.Obj, j, Hs(c), En.Engine.defs(New(c))), En.Homes.are_there(rest, Hs(c), En.Engine.defs(New(c))), fits(c, i, g, o, r, p, e, q, j, a), there.out(rest, c, i, g, o, r, p, e, q, b))

def there.if(b: Bool, +c: Cx, +i: Nt.Home, +g: Given(c), +o: Ob.Obj, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<Ob.Obj>>}, +eb: {En.Homes.are_in(Us(c), i) == b : Bool}) -> T(En.Homes.are_there(Ob.Obj.homes(o, Nil{}), Hs(c), En.Engine.defs(New(c)))):
  match b:
    case True{}:
      K.and.r(En.Seen.is_held(Some{Wk.Seen{o, r, p}}, i, Hs(c), Ss(c)), En.Homes.are_there(Ob.Obj.homes(o, Nil{}), Hs(c), En.Engine.defs(New(c))), (%e : T(En.Seen.is_fine(_, i, Hs(c), Ss(c), New(c))); tested(c, i, g, eb)))
    case False{}:
      there.out(Ob.Obj.homes(o, Nil{}), c, i, g, o, r, p, e, old.quiet(c, i, g, some.def(i, Hs(c), has.some(Ob.Obj, i, Hs(c), Wk.Seen{o, r, p}, e)), eb, Wk.Seen{o, r, p}, o, e, {==}), sub.refl(Ob.Obj.homes(o, Nil{})))

# FACT: each home that a home of the new table names is there, or has no def
def there(+c: Cx, +i: Nt.Home, +g: Given(c), +o: Ob.Obj, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Hs(c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<Ob.Obj>>}) -> T(En.Homes.are_there(Ob.Obj.homes(o, Nil{}), Hs(c), En.Engine.defs(New(c)))):
  there.if(En.Homes.are_in(Us(c), i), c, i, g, o, r, p, e, {==})
