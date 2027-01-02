# The engine: the homes of a tested program
# =========================================
#
# The engine tests only the homes that it looked at (Us). Of the other ones it knows that they
# were right in the last program (Kept). Here both give, for each home of the new table (Hs):
# its object is the one of the engine now (object), it is there for the start or for a home
# that names it (held), and each home that it names is there or has no def (there).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_order.bend as O
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ../spec.bend as Sp
import ./sets.bend as St
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./tab_laws.bend as Tl
import ./prog_one.bend as Po
import ./prog_names.bend as Pn
import ./prog_looked.bend as Pl
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Drive/proofs/terms.bend as Te



# What the law is about
# ---------------------

# n, h, ds, t, ts: the engine, its book and its turns; as: what it was asked for since then;
# js, ps: what the search proposes; ss: the homes that the start names now
type Cx is Data:
  Cx{n: Op.Seed, h: Op.Ops(), ds: List<&2, Bk.Def>, t: Tn.Turn, ts: Tn.Turns(), as: List<&2, Nt.Home>, js: List<&2, Nt.Home>, ps: Lk.Homes<Bui.Seen>, ss: List<&2, Nt.Home>}

def Seed(c: Cx) -> Op.Seed:
  match c:
    case Cx{n, _, _, _, _, _, _, _, _}:
      n

def Ops(c: Cx) -> Op.Ops():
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

def Ps(c: Cx) -> Lk.Homes<Bui.Seen>:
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
  Op.run(Op.asks(Asks(c), Ops(c)), Seed(c))

def Last(+c: Cx) -> En.Last:
  En.Engine.last(Old(c))

def Marks(+c: Cx) -> En.Picked:
  En.Last.changes(Last(c))

# the homes that were looked at, and the tables before and now
def Us(+c: Cx) -> List<&2, Nt.Home>:
  La.Looked(Last(c), Js(c))

def Was(+c: Cx) -> Lk.Homes<Bui.Seen>:
  En.Last.homes(Last(c))

def get.Was(i: Nt.Home, c: Cx) -> Maybe<&2, (Bui.Seen)>:
  Lk.Homes.get(Bui.Seen, i, Was(c))


def obj.get(i: Nt.Home, c: Cx) -> Maybe<&2, Ob.Obj>:
  Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, Was(c)))


def Hs(+c: Cx) -> Lk.Homes<Bui.Seen>:
  En.Homes.renew(Us(c), Ps(c), New(c), Was(c))

def get.Hs(i: Nt.Home, c: Cx) -> Maybe<&2, (Bui.Seen)>:
  Lk.Homes.get(Bui.Seen, i, Hs(c))


# the last program
def Reg(+c: Cx) -> G.Reg():
  Tn.Turns.homes(Con{One(c), Rest(c)})

def Obj(+c: Cx, +i: Nt.Home) -> G.Obj():
  La.Object(Op.Seed.fuel(Seed(c)), Ds(c), i)

def Given(+c: Cx) -> Data:
  K.P2(Op.Same(Ds(c), Ops(c)), K.P2(La.Kept(Seed(c), Ops(c), Con{One(c), Rest(c)}), K.Yes(En.Homes.are_program(Us(c), Hs(c), Was(c), En.Last.start(Last(c)), Ss(c), New(c)))))

# The parts of what is given
# --------------------------

def given.same(+c: Cx, g: Given(c)) -> Op.Same(Ds(c), Ops(c)):
  (a, _) = g
  a

def given.kept(+c: Cx, g: Given(c)) -> La.Kept(Seed(c), Ops(c), Con{One(c), Rest(c)}):
  (_, (a, _)) = g
  a

def given.fine(+c: Cx, g: Given(c)) -> K.Yes(En.Homes.are_program(Us(c), Hs(c), Was(c), En.Last.start(Last(c)), Ss(c), New(c))):
  (_, (_, a)) = g
  a

def kept.table(-t: Tn.Turn, -r: Tn.Turns(), -la: En.Last, -st: En.Engine, k: La.Kept.in(Con{t, r}, la, st)) -> La.Table(En.Last.homes(la), Tn.Turns.homes(Con{t, r})):
  (_, (_, (_, (_, (_, (a, _)))))) = k
  a

def kept.stay(-t: Tn.Turn, -r: Tn.Turns(), -la: En.Last, -st: En.Engine, k: La.Kept.in(Con{t, r}, la, st)) -> La.Stay(Tn.Turns.homes(Con{t, r}), la, st):
  (_, (_, (_, (_, (_, (_, a)))))) = k
  a

def stay(+c: Cx, g: Given(c)) -> La.Stay(Reg(c), Last(c), Old(c)):
  kept.stay(One(c), Rest(c), Last(c), Old(c), given.kept(c, g))

def looked.fine(+c: Cx, g: Given(c)) -> K.Yes(En.Homes.are_fine(Us(c), Hs(c), Was(c), Ss(c), New(c))):
  +a = En.Homes.are_held(En.Last.start(Last(c)), Hs(c), Ss(c))
  +b = En.Homes.are_there(Ss(c), Hs(c), En.Engine.defs(New(c)))
  K.and.r(Bool.and(a, b), En.Homes.are_fine(Us(c), Hs(c), Was(c), Ss(c), New(c)), given.fine(c, g))

def stay.at(gs: G.Reg(), +h: Nt.Home, +o: Ob.Obj, e: {G.Get(gs, h) == Some{o} : G.Obj()}, +la: En.Last, +st: En.Engine, s: La.Stay(gs, la, st)) -> La.Stays(h, o, la, st):
  match gs:
    case Nil{}:
      K.none.some(Ob.Obj, La.Stays(h, o, la, st), o, e)
    case Con{Nb.Part{+i, +q}, +rest}:
      (a, b) = s
      By.cmp.of(Lk.Home.cmp(h, i), c => @e2: {G.Its(Lk.Sorted.find.if(Nb.Part, c, Nb.Part{i, q}, u => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)))) == Some{o} : G.Obj()} -> La.Stays(h, o, la, st), ec => e2 => K.none.some(Ob.Obj, La.Stays(h, o, la, st), o, e2), ec => e2 => (%K.some.inj(Ob.Obj, q, o, e2) : La.Stays(h, _, la, st); %Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec)) : La.Stays(_, q, la, st); a), ec => e2 => stay.at(rest, h, o, e2, la, st, b))(e)

# what a home without a mark has
def Quiet(+i: Nt.Home, +o: Ob.Obj, +la: En.Last, +st: En.Engine) -> Data:
  K.P2({En.Engine.object(i, st) == Some{o} : G.Obj()}, K.Yes(En.Homes.are_there(Ob.Obj.homes(o, Nil{}), En.Last.homes(la), En.Engine.defs(st))))

def stays.quiet(+i: Nt.Home, +o: Ob.Obj, +la: En.Last, +st: En.Engine, q: K.No(En.Picked.has(En.Last.changes(la), En.Home.name(i))), s: La.Stays(i, o, la, st)) -> Quiet(i, o, la, st):
  (_, (_, a)) = s
  By.bool(En.Picked.has(En.Last.changes(la), En.Home.name(i)), b => @e: K.No(b) -> @h: La.Unless(b, Quiet(i, o, la, st)) -> Quiet(i, o, la, st), e => h => K.ft(Quiet(i, o, la, st), e), e => h => h)(q)(a)

def was.if(m: Maybe<&2, Bui.Seen>, x: G.Obj(), +c: Cx, +i: Nt.Home, +g: Given(c), +em: {get.Was(i, c) == m : Maybe<&2, Bui.Seen>}, +ex: {G.Get(Reg(c), i) == x : G.Obj()}) -> {Bui.Seen.obj(m) == x : G.Obj()}:
  match m x:
    case _ Some{+q}:
      %em : {Bui.Seen.obj(_) == x : G.Obj()}
      {\{Tuple: a => _ => a; \{}} : @s2: La.Stays(i, q, Last(c), Old(c)) -> {Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, En.Last.homes(Last(c)))) == Some{q} : G.Obj()}}(stay.at(Reg(c), i, q, ex, Last(c), Old(c), stay(c, g)))
    case None{} None{}:
      {==}
    case Some{+s} None{}:
      +has = {(%Equal.sym(Maybe<&2, Bui.Seen>, get.Was(i, c), m, em) : K.Yes(Maybe.is_some(&2, Bui.Seen, _)); {==}) : K.Yes(Bui.Homes.has(Bui.Seen, i, Was(c)))}
      K.ff({Bui.Seen.obj(m) == x : G.Obj()}, (%ex : K.Yes(Maybe.is_some(&2, Ob.Obj, _)); Po.table.at(i, Was(c), Reg(c), has, kept.table(One(c), Rest(c), Last(c), Old(c), given.kept(c, g)))))

# FACT: the old table has the objects of the last program
def was(+c: Cx, +i: Nt.Home, +g: Given(c)) -> {obj.get(i, c) == G.Get(Reg(c), i) : G.Obj()}:
  was.if(get.Was(i, c), G.Get(Reg(c), i), c, i, g, {==}, {==})

# what is known of a home of the old table
def was.stays(+c: Cx, +i: Nt.Home, +g: Given(c), +s: Bui.Seen, +o: Ob.Obj, +e: {get.Was(i, c) == Some{s} : Maybe<&2, Bui.Seen>}, eo: {Bui.Seen.obj(Some{s}) == Some{o} : G.Obj()}) -> La.Stays(i, o, Last(c), Old(c)):
  stay.at(Reg(c), i, o, (%was(c, i, g) : {_ == Some{o} : G.Obj()}; (%Equal.sym(Maybe<&2, Bui.Seen>, get.Was(i, c), Some{s}, e) : {Bui.Seen.obj(_) == Some{o} : G.Obj()}; eo)), Last(c), Old(c), stay(c, g))

# The new table
# -------------

def some.def(i: Nt.Home, -hs: Lk.Homes<Bui.Seen>, e: K.Yes(Bui.Homes.has(Bui.Seen, i, hs))) -> K.Yes(E.Def.is(i)):
  match i:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      e

def has.some(+i: Nt.Home, +hs: Lk.Homes<Bui.Seen>, -s: Bui.Seen, e: {Lk.Homes.get(Bui.Seen, i, hs) == Some{s} : Maybe<&2, Bui.Seen>}) -> K.Yes(Bui.Homes.has(Bui.Seen, i, hs)):
  %Equal.sym(Maybe<&2, Bui.Seen>, Lk.Homes.get(Bui.Seen, i, hs), Some{s}, e) : K.Yes(Maybe.is_some(&2, Bui.Seen, _))
  {==}

def new.out(+c: Cx, +i: Nt.Home, d: K.Yes(E.Def.is(i)), e: K.No(En.Homes.are_in(Us(c), i))) -> {get.Hs(i, c) == get.Was(i, c) : Maybe<&2, Bui.Seen>}:
  (%e : {get.Hs(i, c) == Bool.pick(Maybe<&2, Bui.Seen>, _, Pl.Now(i, Ps(c), New(c)), get.Was(i, c)) : Maybe<&2, Bui.Seen>}; Pl.renew.get(Us(c), Ps(c), New(c), Was(c), i, d))

def now.object(m: Maybe<&2, Bui.Seen>, x: G.Obj(), +s: Bui.Seen, +o: Ob.Obj, e: {En.Seen.with(m, x) == Some{s} : Maybe<&2, Bui.Seen>}, eo: {Bui.Seen.obj(Some{s}) == Some{o} : G.Obj()}) -> {x == Some{o} : G.Obj()}:
  match m x:
    case Some{Bui.Seen{_, +k, +q}} Some{+o0}:
      %eo : {x == _ : G.Obj()}
      %e : {Bui.Seen.obj(Some{Bui.Seen{o0, k, q}}) == Bui.Seen.obj(_) : G.Obj()}
      {==}
    case Some{Bui.Seen{_, _, _}} None{}:
      K.none.some(Bui.Seen, {x == Some{o} : G.Obj()}, s, e)
    case None{} Some{+o0}:
      K.none.some(Bui.Seen, {x == Some{o} : G.Obj()}, s, e)
    case None{} None{}:
      K.none.some(Bui.Seen, {m == Some{o} : G.Obj()}, s, e)

# an object is there after more questions
def object.asks(as: List<&2, Nt.Home>, +n: Op.Seed, +h: Op.Ops(), +i: Nt.Home, +o: Ob.Obj, has: {En.Engine.object(i, Op.run(h, n)) == Some{o} : G.Obj()}) -> {En.Engine.object(i, Op.run(Op.asks(as, h), n)) == Some{o} : G.Obj()}:
  match as:
    case Nil{}:
      has
    case Con{Nt.Home.def{+s, +k}, +rest}:
      La.an_object_stays(n, Op.asks(rest, h), s, k, i, o, object.asks(rest, n, h, i, o, has))
    case Con{Nt.Home.rt{}, +rest}:
      object.asks(rest, n, h, i, o, has)

# what is known of a home that was not looked at
def old.quiet(+c: Cx, +i: Nt.Home, +g: Given(c), +d: K.Yes(E.Def.is(i)), +n: K.No(En.Homes.are_in(Us(c), i)), +s: Bui.Seen, +o: Ob.Obj, +e: {get.Hs(i, c) == Some{s} : Maybe<&2, Bui.Seen>}, eo: {Bui.Seen.obj(Some{s}) == Some{o} : G.Obj()}) -> Quiet(i, o, Last(c), Old(c)):
  stays.quiet(i, o, Last(c), Old(c), By.bool(En.Picked.has(Marks(c), En.Home.name(i)), b => @f: (K.Yes(b) -> K.Yes(En.Homes.are_in(Us(c), i))) -> K.No(b), f => Pl.not.both(En.Homes.are_in(Us(c), i), f({==}), n, K.No(True{})), f => {==})(x => {\{Nt.Home.rt: d2 => e2 => K.ff(K.Yes(En.Homes.are_in(Us(c), Nt.Home.rt{})), d2); \{Nt.Home.def: +s2 => +k => d2 => e2 => (+ks = En.Picked.names(Marks(c)); Pl.once.has(En.Names.homes(ks, Js(c)), Nt.Home.def{s2, k}, {==}, Pl.names.homes(ks, Js(c), s2, k, Bo.or.l(Sd.Names.has(ks, k), En.Homes.are_in(Js(c), Nt.Home.def{s2, k}), (%St.picked.has(Marks(c), k, {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: a => _ => a; \{}}; \{}}; \{}}; \{}}; \{}} : @k2: La.Kept.in(Con{One(c), Rest(c)}, Last(c), Old(c)) -> St.Good(En.Last.changes(Last(c)))}(given.kept(c, g))) : K.Yes(_); e2))))); \{}}} : @i2: Nt.Home -> @d2: K.Yes(E.Def.is(i2)) -> @e2: K.Yes(En.Picked.has(Marks(c), En.Home.name(i2))) -> K.Yes(En.Homes.are_in(Us(c), i2))}(i, d, x)), was.stays(c, i, g, s, o, (%new.out(c, i, d, n) : {_ == Some{s} : Maybe<&2, Bui.Seen>}; e), eo))

def quiet.object(-i: Nt.Home, -o: Ob.Obj, -la: En.Last, -st: En.Engine, q: Quiet(i, o, la, st)) -> {En.Engine.object(i, st) == Some{o} : G.Obj()}:
  (a, _) = q
  a

# FACT: a home of the new table has the object that the engine has now
def object(+c: Cx, +i: Nt.Home, +g: Given(c), +s: Bui.Seen, +o: Ob.Obj, +e: {get.Hs(i, c) == Some{s} : Maybe<&2, Bui.Seen>}, +eo: {Bui.Seen.obj(Some{s}) == Some{o} : G.Obj()}) -> {En.Engine.object(i, New(c)) == Some{o} : G.Obj()}:
  +t2 = some.def(i, Hs(c), has.some(i, Hs(c), s, e))
  -t1 = Pl.Now(i, Ps(c), New(c))
  By.bool.of(En.Homes.are_in(Us(c), i), b => {En.Engine.object(i, New(c)) == Some{o} : G.Obj()}, +eb => now.object(Lk.Homes.get(Bui.Seen, i, Ps(c)), En.Engine.object(i, New(c)), s, o, (%e : {t1 == _ : Maybe<&2, Bui.Seen>}; Equal.sym(Maybe<&2, Bui.Seen>, get.Hs(i, c), t1, (%eb : {get.Hs(i, c) == Bool.pick(Maybe<&2, Bui.Seen>, _, t1, get.Was(i, c)) : Maybe<&2, Bui.Seen>}; Pl.renew.get(Us(c), Ps(c), New(c), Was(c), i, t2)))), eo), eb => object.asks(Asks(c), Seed(c), Ops(c), i, o, quiet.object(i, o, Last(c), Old(c), old.quiet(c, i, g, t2, eb, s, o, e, eo))))

# A compile of the book
# ---------------------

def same.now(+c: Cx, g: Given(c)) -> Op.Same(Ds(c), Op.asks(Asks(c), Ops(c))):
  %Equal.sym(List<&2, Bk.Def>, Op.book(Op.asks(Asks(c), Ops(c))), Op.book(Ops(c)), Op.asks.book(Asks(c), Ops(c))) : Sp.Books.same(Ds(c), _)
  given.same(c, g)

# FACT: this object is the one of a fresh compile
def compiled(+c: Cx, +i: Nt.Home, g: Given(c), +o: Ob.Obj, e: {En.Engine.object(i, New(c)) == Some{o} : G.Obj()}) -> {Obj(c, i) == Some{o} : G.Obj()}:
  %La.an_object(Seed(c), Op.asks(Asks(c), Ops(c)), Ds(c), same.now(c, g), i) : {_ == Some{o} : G.Obj()}
  {\{Nt.Home.rt: e3 => e3; \{Nt.Home.def: +s => +k => e3 => {\{Some: \{Bui.Out: _ => _ => _ => e2 => e2; \{}}; \{None: e2 => K.none.some(Ob.Obj, {La.Got.obj(En.Engine, En.Engine.look(None{}, s, k, New(c))) == Some{o} : G.Obj()}, o, e2); \{}}} : @m2: Maybe<&2, Bui.Out> -> @e2: {Maybe.map(&2, Bui.Out, Ob.Obj, x => Bui.Out.obj(x), m2) == Some{o} : G.Obj()} -> {La.Got.obj(En.Engine, En.Engine.look(m2, s, k, New(c))) == Some{o} : G.Obj()}}(En.Entry.out(Nm.Trie.get(En.Entry, k, En.Engine.entries(New(c))), s), e3); \{}}} : @i2: Nt.Home -> @e3: {En.Engine.object(i2, New(c)) == Some{o} : G.Obj()} -> {La.Got.obj(En.Engine, En.Engine.get(New(c), i2)) == Some{o} : G.Obj()}}(i, e)

# an object of some functions
def Made(+o: Ob.Obj) -> Data:
  Sigma<&2, &2, List<&2, Nt.Fun>, fs => {o == Ob.Obj.of(fs) : Ob.Obj}>

def made(+f: Nat, +ds: List<&2, Bk.Def>, i: Nt.Home, +ob: Ob.Obj, e: {La.Object(f, ds, i) == Some{ob} : G.Obj()}) -> Made(ob):
  match i:
    case Nt.Home.rt{}:
      K.none.some(Ob.Obj, Made(ob), ob, e)
    case Nt.Home.def{+s, +k}:
      By.maybe(Bk.Def, Te.get.of(k, ds), m => @e2: {La.Got.obj(Bd.Book, Bui.Got{Bui.Known.made(m, Op.Fresh(f, ds), s), Op.Fresh.book(f, ds)}) == Some{ob} : G.Obj()} -> Made(ob), e2 => K.none.some(Ob.Obj, Made(ob), ob, e2), +d => e2 => {\{Bd.Known: n => sg => +ifs => fd => e3 => (+r = Bd.Scope.of(Bd.Def.names(d), ifs); {\{Dr.Opt: +bs => _ => e22 => (Sl.Home.funs(bs), Equal.sym(Ob.Obj, Ob.Obj.of(Sl.Home.funs(bs)), ob, K.some.inj(Ob.Obj, Ob.Obj.of(Sl.Home.funs(bs)), ob, e22))); \{}} : @o2: Dr.Opt -> @e22: {La.Got.obj(Bd.Book, Bui.Got{Some{Bui.Out.of(o2, Bd.Scope.names(r))}, Op.Fresh.book(f, ds)}) == Some{ob} : G.Obj()} -> Made(ob)}(Bd.Def.opt(s, n, fd, sg, r, Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d), e3)); \{}} : @kn2: Bd.Known -> @e3: {La.Got.obj(Bd.Book, Bui.Got{Some{Bui.Known.out(kn2, s, d)}, Op.Fresh.book(f, ds)}) == Some{ob} : G.Obj()} -> Made(ob)}(Op.Fresh(f, ds), e2))(e)

# FACT: a compile makes nothing of a home without a def
def free.none(+c: Cx, j: Nt.Home, g: Given(c), e: K.Yes(En.Home.is_free(j, En.Engine.defs(New(c))))) -> {Obj(c, j) == None{} : G.Obj()}:
  match j:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k}:
      {\{Some: w2404 => e2 => K.ff({La.Got.obj(Bd.Book, Bui.Got{Bui.Known.made(Some{w2404}, Op.Fresh(Op.Seed.fuel(Seed(c)), Ds(c)), s), Op.Fresh.book(Op.Seed.fuel(Seed(c)), Ds(c))}) == None{} : G.Obj()}, e2); \{None: e2 => {==}; \{}}} : @m2: Maybe<&2, Bk.Def> -> @e2: K.Yes(Bool.not(Maybe.is_some(&2, Bk.Def, m2))) -> {La.Got.obj(Bd.Book, Bui.Got{Bui.Known.made(m2, Op.Fresh(Op.Seed.fuel(Seed(c)), Ds(c)), s), Op.Fresh.book(Op.Seed.fuel(Seed(c)), Ds(c))}) == None{} : G.Obj()}}(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Ds(c))), (%La.the_defs(Seed(c), Op.asks(Asks(c), Ops(c)), Ds(c), same.now(c, g), k) : K.Yes(Bool.not(Maybe.is_some(&2, Bk.Def, _))); e))

# The users of a home
# -------------------

def uses.at(js: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +us: Tn.Users(), +j: Nt.Home, u: Tn.Uses(js, k, us), e: K.Yes(En.Homes.are_in(js, j))) -> K.Yes(Sd.Names.has(En.Home.users(j, us), k)):
  match js:
    case Nil{}:
      K.ff(K.Yes(Sd.Names.has(En.Home.users(j, us), k)), e)
    case Con{+i, +rest}:
      (a, b) = u
      Pn.or.case(En.Home.is_eq(i, j), En.Homes.are_in(rest, j), K.Yes(Sd.Names.has(En.Home.users(j, us), k)), e, x => (%Po.home.eq(i, j, x) : K.Yes(Sd.Names.has(En.Home.users(_, us), k)); a), x => uses.at(rest, k, us, j, b, x))

# Each home is there for another one
# ----------------------------------

# the test of a home that was looked at, and of those that its old object names
def tested(+c: Cx, +i: Nt.Home, +g: Given(c), e: K.Yes(En.Homes.are_in(Us(c), i))) -> K.Yes(En.Seen.is_fine(get.Hs(i, c), i, Hs(c), Ss(c), New(c))):
  K.and.l(En.Seen.is_fine(get.Hs(i, c), i, Hs(c), Ss(c), New(c)), En.Homes.are_held(En.Seen.homes(get.Was(i, c)), Hs(c), Ss(c)), Pl.fine.at(Us(c), Hs(c), Was(c), Ss(c), New(c), i, looked.fine(c, g), e))

# js are homes of ls
def Sub(js: List<&2, Nt.Home>, +ls: List<&2, Nt.Home>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      K.P2(K.Yes(En.Homes.are_in(ls, j)), Sub(rest, ls))

def sub.con(js: List<&2, Nt.Home>, +ls: List<&2, Nt.Home>, +h: Nt.Home, s: Sub(js, ls)) -> Sub(js, Con{h, ls}):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (a, b) = s
      (Bo.or.r(En.Home.is_eq(h, j), En.Homes.are_in(ls, j), a), sub.con(rest, ls, h, b))

def sub.refl(js: List<&2, Nt.Home>) -> Sub(js, js):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (Bo.or.l(En.Home.is_eq(j, j), En.Homes.are_in(rest, j), Po.home.same(j)), sub.con(rest, rest, j, sub.refl(rest)))

def there.out(js: List<&2, Nt.Home>, +c: Cx, +i: Nt.Home, +g: Given(c), +o: Ob.Obj, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {get.Hs(i, c) == Some{Bui.Seen{o, r, p}} : Maybe<&2, Bui.Seen>}, +q: Quiet(i, o, Last(c), Old(c)), s: Sub(js, Ob.Obj.homes(o, Nil{}))) -> K.Yes(En.Homes.are_there(js, Hs(c), En.Engine.defs(New(c)))):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      (+a, b) = s
      +t5 = En.Engine.defs(Old(c))
      +t3 = Bui.Homes.has(Bui.Seen, j, Hs(c))
      +t2 = En.Home.users(j, En.Engine.users(New(c)))
      +t6 = En.Names.homes(t2, Nil{})
      +t1 = En.Engine.defs(New(c))
      -t7 = Pl.Fits(j, Hs(c), t1)
      +t4 = En.Home.is_free(j, t1)
      K.and.i(t7, En.Homes.are_there(rest, Hs(c), t1), Pn.or.case(Bui.Homes.has(Bui.Seen, j, Was(c)), En.Home.is_free(j, t5), K.Yes(t7), Pl.there.at(Ob.Obj.homes(o, Nil{}), Was(c), t5, j, {\{Tuple: _ => a3 => a3; \{}} : @q2: Quiet(i, o, Last(c), Old(c)) -> K.Yes(En.Homes.are_there(Ob.Obj.homes(o, Nil{}), En.Last.homes(Last(c)), t5))}(q), a), +x => By.bool.of(t3, b3 => K.Yes(t7), +eb => Bo.or.l(t3, t4, eb), +eb => Bo.or.r(t3, t4, By.bool.of(En.Homes.are_in(Us(c), j), b2 => K.Yes(t4), +eb2 => By.bool(t4, +f => @a4: K.Yes(Bool.not(En.Home.is_missed(f, t2, j, Hs(c), Ss(c)))) -> K.Yes(f), a4 => {==}, a4 => (+l = Bool.not(En.Homes.are_in(Ss(c), j)); +us = t6; +m = En.Homes.are_apart(us, j, Hs(c)); +ob = {object(c, i, g, Bui.Seen{o, r, p}, o, e, {==}) : {En.Engine.object(i, New(c)) == Some{o} : G.Obj()}}; Pl.not.both(En.Obj.names(o, j), {\{Tuple: +fs => +eo => (%Equal.sym(Ob.Obj, o, Ob.Obj.of(fs), eo) : K.Yes(En.Obj.names(_, j)); Pn.names.found(fs, j, (%eo : K.Yes(En.Homes.are_in(Ob.Obj.homes(_, Nil{}), j)); a))); \{}} : @m2: Made(o) -> K.Yes(En.Obj.names(o, j))}(made(Op.Seed.fuel(Seed(c)), Ds(c), i, o, compiled(c, i, g, o, ob))), K.not.t(En.Obj.names(o, j), (%e : K.Yes(Bool.not(En.Seen.names(_, j))); Pl.apart.at(us, j, Hs(c), i, K.and.r(l, m, By.bool(Bool.and(l, m), +a2 => @h: K.Yes(Bool.not(Bool.not(a2))) -> K.Yes(a2), h => {==}, h => h)(a4)), {\{Nt.Home.rt: e3 => K.none.some(Ob.Obj, K.Yes(En.Homes.are_in(t6, Nt.Home.rt{})), o, e3); \{Nt.Home.def: +s2 => +k2 => e3 => (+ks = t2; Pl.names.homes(ks, Nil{}, s2, k2, Bo.or.l(Sd.Names.has(ks, k2), False{}, uses.at(Ob.Obj.homes(o, Nil{}), k2, En.Engine.users(New(c)), j, La.the_users(Seed(c), Op.asks(Asks(c), Ops(c)), Nt.Home.def{s2, k2}, o, e3), a)))); \{}}} : @i2: Nt.Home -> @+e3: {En.Engine.object(i2, New(c)) == Some{o} : G.Obj()} -> K.Yes(En.Homes.are_in(t6, i2))}(i, ob)))), K.Yes(False{}))))((%{\{Some: w2405 => e4 => K.ft({Some{w2405} == None{} : Maybe<&2, Bui.Seen>}, e4); \{None: e4 => {==}; \{}}} : @m3: Maybe<&2, Bui.Seen> -> @e4: K.No(Maybe.is_some(&2, Bui.Seen, m3)) -> {m3 == None{} : Maybe<&2, Bui.Seen>}}(get.Hs(j, c), eb) : K.Yes(En.Seen.is_fine(_, j, Hs(c), Ss(c), New(c))); tested(c, j, g, eb2))), eb2 => Pl.not.both(t3, (%Equal.sym(Maybe<&2, Bui.Seen>, get.Hs(j, c), get.Was(j, c), new.out(c, j, some.def(j, Was(c), x), eb2)) : K.Yes(Maybe.is_some(&2, Bui.Seen, _)); x), eb, K.Yes(t4))))), x => Bo.or.r(t3, t4, {\{Nt.Home.rt: e2 => {==}; \{Nt.Home.def: _ => +k => e2 => (+old = Nm.Trie.get(Bk.Def, k, t5); +now = Nm.Trie.get(Bk.Def, k, t1); +all = Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Ds(c))); %Equal.sym(Maybe<&2, Bk.Def>, now, all, La.the_defs(Seed(c), Op.asks(Asks(c), Ops(c)), Ds(c), same.now(c, g), k)) : K.Yes(Bool.not(Maybe.is_some(&2, Bk.Def, _))); (%La.the_defs(Seed(c), Ops(c), Ds(c), given.same(c, g), k) : K.Yes(Bool.not(Maybe.is_some(&2, Bk.Def, _))); e2)); \{}}} : @j2: Nt.Home -> @e2: K.Yes(En.Home.is_free(j2, t5)) -> K.Yes(En.Home.is_free(j2, t1))}(j, x))), there.out(rest, c, i, g, o, r, p, e, q, b))

def kept.odd(-t: Tn.Turn, -r: Tn.Turns(), -la: En.Last, -st: En.Engine, k: La.Kept.in(Con{t, r}, la, st)) -> Tn.Odd(Tn.Turns.homes(Con{t, r}), En.Last.odd(la)):
  (_, (_, (a, _))) = k
  a

def odd(+c: Cx, g: Given(c)) -> Tn.Odd(Reg(c), En.Last.odd(Last(c))):
  kept.odd(One(c), Rest(c), Last(c), Old(c), given.kept(c, g))
