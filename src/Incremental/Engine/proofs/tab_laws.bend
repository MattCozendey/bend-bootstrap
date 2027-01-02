# The engine: the laws of its tables
# ==================================
#
# Part D of laws.bend.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg
import ./sets.bend as St
import ./users.bend as Us
import ./moves.bend as Mv
import ./entries.bend as En
import ./ifaces.bend as If
import ./again.bend as Ag
import ./picks.bend as Pk
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./tab_history.bend as Hi
import ./tab_objects.bend as Oj
import ./tab_fresh.bend as Fr
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By

# Defs and the start
# ------------------

def La.the_defs(n, h, ds, same, k):
  Fr.def.same(h, n, ds, same, k)

def start.of(+f: Nat, +h: Op.Ops(), +n: Op.Seed, +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h)) -> {Lk.Runtime.with(Eg.Engine.runtime(Op.run(h, n)), Bd.Start.funs(Fr.Held(f, Op.run(h, n)))) == La.Start(Op.Seed.runtime(n), f, ds) : Ob.Obj}:
  %Fr.start.same(f, h, n, ds, e) : {Lk.Runtime.with(Eg.Engine.runtime(Op.run(h, n)), Bd.Start.funs(Fr.Held(f, Op.run(h, n)))) == Lk.Runtime.with(Op.Seed.runtime(n), _) : Ob.Obj}
  %Fr.runtime.ok(h, n) : {Lk.Runtime.with(Eg.Engine.runtime(Op.run(h, n)), Bd.Start.funs(Fr.Held(f, Op.run(h, n)))) == Lk.Runtime.with(_, Bd.Start.funs(Fr.Held(f, Op.run(h, n)))) : Ob.Obj}
  {==}

def La.the_start(n, h, ds, same):
  %Equal.sym(Bd.Known, Eg.Engine.known(Op.run(h, n)), Fr.Held(Op.Seed.fuel(n), Op.run(h, n)), Fr.held.ok(h, n)) :
    {Lk.Runtime.with(Eg.Engine.runtime(Op.run(h, n)), Bd.Start.funs(_)) == La.Start(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Ob.Obj}
  start.of(Op.Seed.fuel(n), h, n, ds, same)

def La.the_plain_start(n, h, ds, same):
  %Equal.sym(Bd.Known, Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), Fr.Held(0n, Op.run(h, n)), Fr.plain.eta(Eg.Engine.known(Op.run(h, n)))) :
    {Lk.Runtime.with(Eg.Engine.runtime(Op.run(h, n)), Bd.Start.funs(_)) == La.Start(Op.Seed.runtime(n), 0n, ds) : Ob.Obj}
  start.of(0n, h, n, ds, same)

# Objects
# -------

# the object of what is made
def Of(m: Maybe<&2, Bui.Out>) -> G.Obj():
  Maybe.map(&2, Bui.Out, Ob.Obj, o => Bui.Out.obj(o), m)

def got.of(-S: Data, m: Maybe<&2, Bui.Out>, -st: S) -> {La.Got.obj(S, Bui.Got{m, st}) == Of(m) : G.Obj()}:
  match m:
    case Some{Bui.Out{_, _, _}}:
      {==}
    case None{}:
      {==}

def make.of(m: Maybe<&2, Bui.Out>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine) -> {La.Got.obj(Eg.Engine, Eg.Engine.make(m, s, k, st)) == Of(m) : G.Obj()}:
  match m:
    case Some{+o}:
      got.of(Eg.Engine, m, Eg.Engine.keep(o, s, k, st))
    case None{}:
      {==}

# an object that is there is the one that would be made
def look.of(x: Maybe<&2, Bui.Out>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine, -ks: List<&2, List<&2, Word(8n)>>, r: Oj.Right(x, Hi.Made(st, s, k), ks)) -> {La.Got.obj(Eg.Engine, Eg.Engine.look(x, s, k, st)) == Of(Hi.Made(st, s, k)) : G.Obj()}:
  match x:
    case Some{+o}:
      (e, _) = r
      %e : {La.Got.obj(Eg.Engine, Bui.Got{x, st}) == Of(_) : G.Obj()}
      got.of(Eg.Engine, x, st)
    case None{}:
      make.of(Hi.Made(st, s, k), s, k, st)

def made.fresh(+n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h), +s: Nt.Side, +k: List<&2, Word(8n)>) ->
  {Hi.Made(Op.run(h, n), s, k) == Bui.Known.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(Op.Seed.fuel(n), ds), s) : Maybe<&2, Bui.Out>}:
  %Equal.sym(Bd.Known, Eg.Engine.known(Op.run(h, n)), Fr.Held(Op.Seed.fuel(n), Op.run(h, n)), Fr.held.ok(h, n)) :
    {Bui.Known.made(Ag.Def.at(Op.run(h, n), k), _, s) == Bui.Known.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(Op.Seed.fuel(n), ds), s) : Maybe<&2, Bui.Out>}
  Fr.made.same(Op.Seed.fuel(n), s, k, h, n, ds, e)

def La.an_object(n, h, ds, same, i):
  match i:
    case Nt.Home.def{+s, +k}:
      Equal.trans(G.Obj(), La.Got.obj(Eg.Engine, Eg.Engine.made(Op.run(h, n), s, k)), Of(Hi.Made(Op.run(h, n), s, k)), La.Object(Op.Seed.fuel(n), ds, i),
        look.of(Eg.Entry.out(Ag.Entry.at(Op.run(h, n), k), s), s, k, Op.run(h, n), Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)), Oj.objects.ok(h, n, k, s)),
        (%made.fresh(n, h, ds, same, s, k) : {Of(Hi.Made(Op.run(h, n), s, k)) == La.Got.obj(Bd.Book, Bui.Got{_, Op.Fresh.book(Op.Seed.fuel(n), ds)}) : G.Obj()};
          Equal.sym(G.Obj(), La.Got.obj(Bd.Book, Bui.Got{Hi.Made(Op.run(h, n), s, k), Op.Fresh.book(Op.Seed.fuel(n), ds)}), Of(Hi.Made(Op.run(h, n), s, k)), got.of(Bd.Book, Hi.Made(Op.run(h, n), s, k), Op.Fresh.book(Op.Seed.fuel(n), ds))) :
            {Of(Hi.Made(Op.run(h, n), s, k)) == La.Object(Op.Seed.fuel(n), ds, i) : G.Obj()}))
    case Nt.Home.rt{}:
      {==}

def plain.fresh(+n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h), +s: Nt.Side, +k: List<&2, Word(8n)>) ->
  {Bui.Known.made(Ag.Def.at(Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s) == Bui.Known.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(0n, ds), s) : Maybe<&2, Bui.Out>}:
  %Equal.sym(Bd.Known, Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), Fr.Held(0n, Op.run(h, n)), Fr.plain.eta(Eg.Engine.known(Op.run(h, n)))) :
    {Bui.Known.made(Ag.Def.at(Op.run(h, n), k), _, s) == Bui.Known.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(0n, ds), s) : Maybe<&2, Bui.Out>}
  Fr.made.same(0n, s, k, h, n, ds, e)

def La.a_plain_object(n, h, ds, same, i):
  match i:
    case Nt.Home.def{+s, +k}:
      %plain.fresh(n, h, ds, same, s, k) : {La.Got.obj(Bd.Book, Bui.Got{Bui.Known.made(Ag.Def.at(Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s), La.Bare(Op.run(h, n))}) == La.Got.obj(Bd.Book, Bui.Got{_, Op.Fresh.book(0n, ds)}) : G.Obj()}
      Equal.trans(G.Obj(), La.Got.obj(Bd.Book, Bui.Got{Bui.Known.made(Ag.Def.at(Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s), La.Bare(Op.run(h, n))}), Of(Bui.Known.made(Ag.Def.at(Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s)),
        La.Got.obj(Bd.Book, Bui.Got{Bui.Known.made(Ag.Def.at(Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s), Op.Fresh.book(0n, ds)}),
        got.of(Bd.Book, Bui.Known.made(Ag.Def.at(Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s), La.Bare(Op.run(h, n))),
        Equal.sym(G.Obj(), La.Got.obj(Bd.Book, Bui.Got{Bui.Known.made(Ag.Def.at(Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s), Op.Fresh.book(0n, ds)}), Of(Bui.Known.made(Ag.Def.at(Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s)),
          got.of(Bd.Book, Bui.Known.made(Ag.Def.at(Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s), Op.Fresh.book(0n, ds))))
    case Nt.Home.rt{}:
      {==}

# Users
# -----

# each of the homes hs is one of a def
def All.defs(hs: List<&2, Nt.Home>) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{Nt.Home.def{_, _}, rest}:
      All.defs(rest)
    case Con{Nt.Home.rt{}, _}:
      {False{} == True{} : Bool}

def table.defs(t: Nm.Trie<Ob.Place>, +s: Nt.Side, +r: List<&2, Nt.Home>, d: All.defs(r)) -> All.defs(Ob.Table.homes(s, t, r)):
  match t:
    case Nm.Trie.empty{}:
      d
    case Nm.Trie.node{_, _, _, +lo, +hi}:
      table.defs(lo, s, Ob.Table.homes(s, hi, r), table.defs(hi, s, r, d))

def obj.defs(o: Ob.Obj) -> All.defs(Ob.Obj.homes(o, Nil{})):
  match o:
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}}:
      table.defs(cs, Nt.Side.call{}, Ob.Table.homes(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})),
        table.defs(vs, Nt.Side.value{}, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{}), table.defs(ts, Nt.Side.tree{}, Nil{}, Unit{})))

def uses.all(hs: List<&2, Nt.Home>, +h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>, +d: All.defs(hs), +u: Oj.Homed(hs, Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)))) -> Tn.Uses(hs, k, Eg.Engine.users(Op.run(h, n))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{_, +j}, +rest}:
      Tuple{Hi.users.ok(h, n, k, j, K.p2.fst(St.In(Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)), j), Oj.Homed(rest, Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k))), u)),
        uses.all(rest, h, n, k, d, K.p2.snd(St.In(Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)), j), Oj.Homed(rest, Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k))), u))}
    case Con{Nt.Home.rt{}, _}:
      K.ff(Tn.Uses(hs, k, Eg.Engine.users(Op.run(h, n))), d)

def no.obj(-T: Type, -o: Ob.Obj, e: {None{} == Some{o} : G.Obj()}) -> T:
  Empty.absurd(T, (%e : (m => Bool.pick(Type, Maybe.is_some(&2, Ob.Obj, m), Empty, Unit))(_); Unit{} : Empty))

# the homes that an object of k names have names that k uses
def homed.of(x: Maybe<&2, Bui.Out>, -m: Maybe<&2, Bui.Out>, +ks: List<&2, List<&2, Word(8n)>>, r: Oj.Right(x, m, ks), +o: Ob.Obj, e: {Of(x) == Some{o} : G.Obj()}) -> Oj.Homed(Ob.Obj.homes(o, Nil{}), ks):
  match x:
    case Some{+a}:
      (_, +u) = r
      %Equal.cong(G.Obj(), Ob.Obj, m2 => Maybe.default(&2, Ob.Obj, m2, Bui.Out.obj(a)), Some{Bui.Out.obj(a)}, Some{o}, e) : Oj.Homed(Ob.Obj.homes(_, Nil{}), ks)
      K.p2.snd(St.Sub(Bui.Out.names(a), ks), Oj.Homed(Ob.Obj.homes(Bui.Out.obj(a), Nil{}), ks), u)
    case None{}:
      no.obj(Oj.Homed(Ob.Obj.homes(o, Nil{}), ks), o, e)

def La.the_users(n, h, i, o, has):
  match i:
    case Nt.Home.def{+s, +k}:
      uses.all(Ob.Obj.homes(o, Nil{}), h, n, k, obj.defs(o), homed.of(Eg.Entry.out(Ag.Entry.at(Op.run(h, n), k), s), Hi.Made(Op.run(h, n), s, k), Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)), Oj.objects.ok(h, n, k, s), o, has))
    case Nt.Home.rt{}:
      no.obj(Tn.Uses(Ob.Obj.homes(o, Nil{}), Nil{}, Eg.Engine.users(Op.run(h, n))), o, has)

def kept.look(x: Maybe<&2, Bui.Out>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine, +e: {Eg.Entry.out(Ag.Entry.at(st, k), s) == x : Maybe<&2, Bui.Out>}) ->
  {Of(Eg.Entry.out(Ag.Entry.at(Op.Got.state(Eg.Engine.look(x, s, k, st)), k), s)) == La.Got.obj(Eg.Engine, Eg.Engine.look(x, s, k, st)) : G.Obj()}:
  match x:
    case Some{+o}:
      %Equal.sym(Maybe<&2, Bui.Out>, Eg.Entry.out(Ag.Entry.at(st, k), s), x, e) : {Of(_) == La.Got.obj(Eg.Engine, Bui.Got{x, st}) : G.Obj()}
      Equal.sym(G.Obj(), La.Got.obj(Eg.Engine, Bui.Got{x, st}), Of(x), got.of(Eg.Engine, x, st))
    case None{}:
      Equal.trans(G.Obj(), Of(Eg.Entry.out(Ag.Entry.at(Op.Got.state(Eg.Engine.make(Hi.Made(st, s, k), s, k, st)), k), s)), Of(Hi.Made(st, s, k)), La.Got.obj(Eg.Engine, Eg.Engine.make(Hi.Made(st, s, k), s, k, st)),
        By.maybe(Bui.Out, Hi.Made(st, s, k), m => {Of(Eg.Entry.out(Ag.Entry.at(Op.Got.state(Eg.Engine.make(m, s, k, st)), k), s)) == Of(m) : G.Obj()}, (%Equal.sym(Maybe<&2, Bui.Out>, Eg.Entry.out(Ag.Entry.at(st, k), s), None{}, e) : {Of(_) == None{} : G.Obj()}; {==}), +o2 => (%Equal.sym(Maybe<&2, Bui.Out>, Eg.Entry.out(Ag.Entry.at(Eg.Engine.keep(o2, s, k, st), k), s), Some{o2}, (%Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Eg.Engine.keep(o2, s, k, st), k), Some{Hi.Kept(o2, s, k, st)}, Hi.kept.here(o2, s, k, st)) : {Eg.Entry.out(_, s) == Some{o2} : Maybe<&2, Bui.Out>}; {\{Eg.Entry: _ => _ => _ => _ => \{Nt.Side.call: {==}; \{Nt.Side.value: {==}; \{Nt.Side.tree: {==}; \{}}}}; \{}} : @e2: Eg.Entry -> @s2: Nt.Side -> {Eg.Entry.out(Some{Eg.Entry.with(e2, s2, o2, Eg.Picked.names(Hi.New(o2, k, st)))}, s2) == Some{o2} : Maybe<&2, Bui.Out>}}(Maybe.default(&2, Eg.Entry, Ag.Entry.at(st, k), Eg.Entry.empty(Nil{})), s))) : {Of(_) == Of(Some{o2}) : G.Obj()}; {==})),
        Equal.sym(G.Obj(), La.Got.obj(Eg.Engine, Eg.Engine.make(Hi.Made(st, s, k), s, k, st)), Of(Hi.Made(st, s, k)), make.of(Hi.Made(st, s, k), s, k, st)))

def La.an_object_is_kept(n, h, s, k):
  kept.look(Eg.Entry.out(Ag.Entry.at(Op.run(h, n), k), s), s, k, Op.run(h, n), {==})

# a new object for one side leaves those of the others
def with.other(s: Nt.Side, r: Nt.Side, e: Maybe<&2, Eg.Entry>, -a: Bui.Out, -ks: List<&2, List<&2, Word(8n)>>, -o: Ob.Obj, f: {Eg.Entry.out(e, s) == None{} : Maybe<&2, Bui.Out>}, h: {Of(Eg.Entry.out(e, r)) == Some{o} : G.Obj()}) ->
  {Of(Eg.Entry.out(Some{Eg.Entry.with(Maybe.default(&2, Eg.Entry, e, Eg.Entry.empty(Nil{})), s, a, ks)}, r)) == Some{o} : G.Obj()}:
  match s r e:
    case _ _ None{}:
      no.obj({Of(Eg.Entry.out(Some{Eg.Entry.with(Eg.Entry.empty(Nil{}), s, a, ks)}, r)) == Some{o} : G.Obj()}, o, h)
    case Nt.Side.call{} Nt.Side.call{} Some{Eg.Entry{_, _, _, _}}:
      no.obj({Some{Bui.Out.obj(a)} == Some{o} : G.Obj()}, o, (%f : {Of(_) == Some{o} : G.Obj()}; h : {None{} == Some{o} : G.Obj()}))
    case Nt.Side.call{} Nt.Side.value{} Some{Eg.Entry{_, _, _, _}}:
      h
    case Nt.Side.call{} Nt.Side.tree{} Some{Eg.Entry{_, _, _, _}}:
      h
    case Nt.Side.value{} Nt.Side.call{} Some{Eg.Entry{_, _, _, _}}:
      h
    case Nt.Side.value{} Nt.Side.value{} Some{Eg.Entry{_, _, _, _}}:
      no.obj({Some{Bui.Out.obj(a)} == Some{o} : G.Obj()}, o, (%f : {Of(_) == Some{o} : G.Obj()}; h : {None{} == Some{o} : G.Obj()}))
    case Nt.Side.value{} Nt.Side.tree{} Some{Eg.Entry{_, _, _, _}}:
      h
    case Nt.Side.tree{} Nt.Side.call{} Some{Eg.Entry{_, _, _, _}}:
      h
    case Nt.Side.tree{} Nt.Side.value{} Some{Eg.Entry{_, _, _, _}}:
      h
    case Nt.Side.tree{} Nt.Side.tree{} Some{Eg.Entry{_, _, _, _}}:
      no.obj({Some{Bui.Out.obj(a)} == Some{o} : G.Obj()}, o, (%f : {Of(_) == Some{o} : G.Obj()}; h : {None{} == Some{o} : G.Obj()}))

def stays.keep(b: Bool, +a: Bui.Out, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine, +r: Nt.Side, +j: List<&2, Word(8n)>, -o: Ob.Obj, +q: {Sd.Name.is_eq(k, j) == b : Bool}, f: {Eg.Entry.out(Ag.Entry.at(st, k), s) == None{} : Maybe<&2, Bui.Out>}, h: {Of(Eg.Entry.out(Ag.Entry.at(st, j), r)) == Some{o} : G.Obj()}) ->
  {Of(Eg.Entry.out(Ag.Entry.at(Eg.Engine.keep(a, s, k, st), j), r)) == Some{o} : G.Obj()}:
  match b:
    case True{}:
      %Np.name.eq(k, j, q) : {Of(Eg.Entry.out(Ag.Entry.at(Eg.Engine.keep(a, s, k, st), _), r)) == Some{o} : G.Obj()}
      %Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Eg.Engine.keep(a, s, k, st), k), Some{Hi.Kept(a, s, k, st)}, Hi.kept.here(a, s, k, st)) : {Of(Eg.Entry.out(_, r)) == Some{o} : G.Obj()}
      with.other(s, r, Ag.Entry.at(st, k), a, Eg.Picked.names(Hi.New(a, k, st)), o, f, (%Equal.sym(List<&2, Word(8n)>, k, j, Np.name.eq(k, j, q)) : {Of(Eg.Entry.out(Ag.Entry.at(st, _), r)) == Some{o} : G.Obj()}; h : {Of(Eg.Entry.out(Ag.Entry.at(st, k), r)) == Some{o} : G.Obj()}))
    case False{}:
      %Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Eg.Engine.keep(a, s, k, st), j), Ag.Entry.at(st, j), Hi.kept.other(a, s, k, st, j, q)) : {Of(Eg.Entry.out(_, r)) == Some{o} : G.Obj()}
      h

def La.an_object_stays(n, h, s, k, i, o, has):
  match i:
    case Nt.Home.def{+r, +j}:
      +e = {has : {Of(Eg.Entry.out(Ag.Entry.at(Op.run(h, n), j), r)) == Some{o} : G.Obj()}}
      Hi.made.case(st => {Of(Eg.Entry.out(Ag.Entry.at(st, j), r)) == Some{o} : G.Obj()}, s, k, Op.run(h, n), e, +a => _ => f => stays.keep(Sd.Name.is_eq(k, j), a, s, k, Op.run(h, n), r, j, o, {==}, f, e))
    case Nt.Home.rt{}:
      has

def adds.no(js: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, q: {Eg.Picked.has(Eg.Picked.adds(js, s), k) == False{} : Bool}) -> K.P2(St.Out(js, k), {Eg.Picked.has(s, k) == False{} : Bool}):
  match js:
    case Nil{}:
      Tuple{{==}, q}
    case Con{+j, +rest}:
      +r = adds.no(rest, Eg.Picked.add(j, s), k, q)
      +t = {\{True: \{True: +s0 => +e2 => +f2 => q2 => (+r2 = {q2 : {Eg.Picked.has(s0, k) == False{} : Bool}}; Tuple{(%r2 : {True{} == _ : Bool}; (%Np.name.eq(j, k, f2) : {True{} == Eg.Picked.has(s0, _) : Bool}; Equal.sym(Bool, Eg.Picked.has(s0, j), True{}, e2) : {True{} == Eg.Picked.has(s0, k) : Bool}) : {True{} == False{} : Bool}), r2}); \{False: s0 => +e2 => +f2 => q2 => Tuple{{==}, q2}; \{}}}; \{False: \{True: \{Eg.Picked: +w2862 => +t2 => +e2 => +f2 => q2 => K.ft(K.P2({True{} == False{} : Bool}, {Eg.Picked.has(Eg.Picked{w2862, t2}, k) == False{} : Bool}), (%Np.get.same(Unit, j, Some{Unit{}}, t2) : {Maybe.is_some(&2, Unit, _) == False{} : Bool}; (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, f2)) : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, _, Nm.Trie.set(Unit, j, Some{Unit{}}, t2))) == False{} : Bool}; q2 : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, j, Nm.Trie.set(Unit, j, Some{Unit{}}, t2))) == False{} : Bool}) : {True{} == False{} : Bool})); \{}}; \{False: \{Eg.Picked: _ => +t2 => +e2 => +f2 => q2 => Tuple{{==}, (%Np.get.other(Unit, k, j, Some{Unit{}}, t2, Np.name.sym(j, k, f2)) : {Maybe.is_some(&2, Unit, _) == False{} : Bool}; q2 : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, t2)) == False{} : Bool})}; \{}}; \{}}}; \{}}} : @b2: Bool -> @c2: Bool -> @s2: Eg.Picked -> @+e2: {Eg.Picked.has(s2, j) == b2 : Bool} -> @+f2: {Sd.Name.is_eq(j, k) == c2 : Bool} -> @q2: {Eg.Picked.has(Eg.Picked.if(b2, j, s2), k) == False{} : Bool} -> K.P2({c2 == False{} : Bool}, {Eg.Picked.has(s2, k) == False{} : Bool})}(Eg.Picked.has(s, j), Sd.Name.is_eq(j, k), s, {==}, {==}, K.p2.snd(St.Out(rest, k), {Eg.Picked.has(Eg.Picked.add(j, s), k) == False{} : Bool}, r))
      Tuple{(%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, K.p2.fst({Sd.Name.is_eq(j, k) == False{} : Bool}, {Eg.Picked.has(s, k) == False{} : Bool}, t)) : {Bool.or(_, Eg.Names.has(rest, k)) == False{} : Bool};
          K.p2.fst(St.Out(rest, k), {Eg.Picked.has(Eg.Picked.add(j, s), k) == False{} : Bool}, r) : St.Out(js, k)),
        K.p2.snd({Sd.Name.is_eq(j, k) == False{} : Bool}, {Eg.Picked.has(s, k) == False{} : Bool}, t)}

def changed.no(js: List<&2, List<&2, Word(8n)>>, la: Eg.Last, +k: List<&2, Word(8n)>, q: {Eg.Picked.has(Eg.Last.changes(Eg.Last.changed(js, la)), k) == False{} : Bool}) -> K.P2(St.Out(js, k), {Eg.Picked.has(Eg.Last.changes(la), k) == False{} : Bool}):
  match la:
    case Eg.Last{_, _, _, _, _, +ch}:
      adds.no(js, ch, k, q)

# a def that is not marked is not done again, and its objects are not dropped
def quiet.of(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, q: {Eg.Picked.has(Eg.Last.changes(Eg.Engine.last(Mv.Move.run(m, st))), k) == False{} : Bool}) -> K.P2(St.Out(Ag.Marked(m, st), k), St.Out(Ag.Again(m, st), k)):
  +r = changed.no(Ag.Marked(m, st), Eg.Last.changed(Ag.Again(m, st), Eg.Engine.last(st)), k, q)
  Tuple{K.p2.fst(St.Out(Ag.Marked(m, st), k), {Eg.Picked.has(Eg.Last.changes(Eg.Last.changed(Ag.Again(m, st), Eg.Engine.last(st))), k) == False{} : Bool}, r),
    K.p2.fst(St.Out(Ag.Again(m, st), k), {Eg.Picked.has(Eg.Last.changes(Eg.Engine.last(st)), k) == False{} : Bool},
      changed.no(Ag.Again(m, st), Eg.Engine.last(st), k, K.p2.snd(St.Out(Ag.Marked(m, st), k), {Eg.Picked.has(Eg.Last.changes(Eg.Last.changed(Ag.Again(m, st), Eg.Engine.last(st))), k) == False{} : Bool}, r)))}

def none.iface(d: Maybe<&2, Bk.Def>, -fd: Bool, -f: Nm.Trie<Nv.Sig>, -t: Nm.Trie<Bk.Def>, e: {Bool.not(Maybe.is_some(&2, Bk.Def, d)) == True{} : Bool}) -> {Eg.Iface.of(d, fd, f, t) == None{} : Maybe<&2, Bd.Iface>}:
  match d:
    case Some{_}:
      K.ff({Eg.Iface.of(d, fd, f, t) == None{} : Maybe<&2, Bd.Iface>}, e)
    case None{}:
      {==}

def free.all(hs: List<&2, Nt.Home>, +h: Op.Ops(), +n: Op.Seed, +m: Mv.Move, +k: List<&2, Word(8n)>, +d: St.Out(Ag.Marked(m, Op.run(h, n)), k), +u: Oj.Homed(hs, Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)))) -> La.Free(hs, Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{+s, +j}, +rest}:
      Tuple{By.bool(Eg.Home.is_free(Nt.Home.def{s, j}, Eg.Engine.defs(Op.run(h, n))), b => @p: ({b == True{} : Bool} -> {Eg.Home.is_free(Nt.Home.def{s, j}, Mv.Move.defs(m, Op.run(h, n))) == True{} : Bool}) -> La.Unless(Bool.not(b), {Eg.Home.is_free(Nt.Home.def{s, j}, Mv.Move.defs(m, Op.run(h, n))) == True{} : Bool}), p => p({==}), p => Unit{})(e => By.maybe(Bk.Def, Nm.Trie.get(Bk.Def, j, Mv.Move.defs(m, Op.run(h, n))), d2 => @e2: {Eg.Iface.of(d2, Ag.Fd(m, Op.run(h, n)), Mv.Move.sigs(m, Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n))) == None{} : Maybe<&2, Bd.Iface>} -> {Bool.not(Maybe.is_some(&2, Bk.Def, d2)) == True{} : Bool}, e2 => {==}, +d0 => e2 => Empty.absurd({False{} == True{} : Bool}, (%Equal.sym(Maybe<&2, Bd.Iface>, Some{Bd.Def.iface(Ag.Fd(m, Op.run(h, n)), Mv.Move.sigs(m, Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n)), d0)}, None{}, e2) : (m2 => Bool.pick(Type, Maybe.is_some(&2, Bd.Iface, m2), Empty, Unit))(_); Unit{} : Empty)))((%Oj.ifs.ok(Con{Op.Op.move{m}, h}, n, j) : {_ == None{} : Maybe<&2, Bd.Iface>}; Equal.trans(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Ag.Redone(m, Op.run(h, n)))), Nm.Trie.get(Bd.Iface, j, Ag.Ifs(Op.run(h, n))), None{}, If.redo.changed(Ag.Again(m, Op.run(h, n)), Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n)), Ag.Fd(m, Op.run(h, n)), Ag.Same(m, Op.run(h, n)), Mv.Move.sigs(m, Op.run(h, n)), Eg.Diff.sigs(Ag.Found(m, Op.run(h, n))), Eg.Ifaces{Ag.Ifs(Op.run(h, n)), Nil{}}, j, Ag.not.in(Eg.Names.has(Eg.Ifaces.changed(Ag.Redone(m, Op.run(h, n))), j), Eg.Names.has(Ag.Marked(m, Op.run(h, n)), k), x => Us.all.here(Eg.Ifaces.changed(Ag.Redone(m, Op.run(h, n))), Eg.Engine.users(Op.run(h, n)), Eg.Picked.empty(), j, k, St.good.empty(), x, Hi.users.ok(h, n, k, j, K.p2.fst(St.In(Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)), j), Oj.Homed(rest, Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k))), u))), d)), Equal.trans(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, j, Ag.Ifs(Op.run(h, n))), Eg.Iface.of(Ag.Def.at(Op.run(h, n), j), Bd.Known.found(Eg.Engine.known(Op.run(h, n))), Ag.Sigs(Op.run(h, n)), Eg.Engine.defs(Op.run(h, n))), None{}, Oj.ifs.ok(h, n, j), none.iface(Ag.Def.at(Op.run(h, n), j), Bd.Known.found(Eg.Engine.known(Op.run(h, n))), Ag.Sigs(Op.run(h, n)), Eg.Engine.defs(Op.run(h, n)), e))) : {Eg.Iface.of(Nm.Trie.get(Bk.Def, j, Mv.Move.defs(m, Op.run(h, n))), Ag.Fd(m, Op.run(h, n)), Mv.Move.sigs(m, Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n))) == None{} : Maybe<&2, Bd.Iface>}))),
        free.all(rest, h, n, m, k, d, K.p2.snd(St.In(Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)), j), Oj.Homed(rest, Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k))), u))}
    case Con{Nt.Home.rt{}, +rest}:
      Tuple{{==}, free.all(rest, h, n, m, k, d, u)}

def quiet.stays(+n: Op.Seed, +h: Op.Ops(), +m: Mv.Move, +s: Nt.Side, +k: List<&2, Word(8n)>, +o: Ob.Obj, +has: {Of(Eg.Entry.out(Ag.Entry.at(Op.run(h, n), k), s)) == Some{o} : G.Obj()}, +d: St.Out(Ag.Marked(m, Op.run(h, n)), k), +a: St.Out(Ag.Again(m, Op.run(h, n)), k)) ->
  K.P2({Of(Eg.Entry.out(Ag.Entry.at(Mv.Move.run(m, Op.run(h, n)), k), s)) == Some{o} : G.Obj()}, La.Free(Ob.Obj.homes(o, Nil{}), Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n)))):
  Tuple{(%Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Mv.Move.run(m, Op.run(h, n)), k), Ag.Entry.at(Op.run(h, n), k), Equal.trans(Maybe<&2, Eg.Entry>, Ag.Entry.at(Mv.Move.run(m, Op.run(h, n)), k), Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n)))), Ag.Entry.at(Op.run(h, n), k), Hi.entry.stays(m, Op.run(h, n), k, a), En.drop.out(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n)), k, Pk.dropped.out(Eg.Engine.is_wide(Op.run(h, n)), Ag.Marked(m, Op.run(h, n)), Eg.Ifaces.changed(Ag.Redone(m, Op.run(h, n))), Eg.Engine.entries(Op.run(h, n)), k, d)))) : {Of(Eg.Entry.out(_, s)) == Some{o} : G.Obj()}; has : {Of(Eg.Entry.out(Ag.Entry.at(Mv.Move.run(m, Op.run(h, n)), k), s)) == Some{o} : G.Obj()}),
    free.all(Ob.Obj.homes(o, Nil{}), h, n, m, k, d, homed.of(Eg.Entry.out(Ag.Entry.at(Op.run(h, n), k), s), Hi.Made(Op.run(h, n), s, k), Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)), Oj.objects.ok(h, n, k, s), o, has))}

def La.a_quiet_def_stays(n, h, m, i, o, has, quiet):
  match i:
    case Nt.Home.def{+s, +k}:
      +r = quiet.of(m, Op.run(h, n), k, quiet)
      quiet.stays(n, h, m, s, k, o, has, K.p2.fst(St.Out(Ag.Marked(m, Op.run(h, n)), k), St.Out(Ag.Again(m, Op.run(h, n)), k), r), K.p2.snd(St.Out(Ag.Marked(m, Op.run(h, n)), k), St.Out(Ag.Again(m, Op.run(h, n)), k), r))
    case Nt.Home.rt{}:
      no.obj(K.P2({None{} == Some{o} : G.Obj()}, La.Free(Ob.Obj.homes(o, Nil{}), Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n)))), o, has)
