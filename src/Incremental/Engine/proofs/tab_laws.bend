# The engine: the laws of its tables
# ==================================
#
# Part D of laws.bend.

import Base
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg
import ../core.bend as Co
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
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ./told.bend as Tt

# Defs and the start
# ------------------

def La.the_defs(n, h, ds, same, k):
  Fr.def.same(h, n, ds, same, k)

def start.of(+f: Nat, +h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +ds: List<&2, Bk.Def>, +e: Op.Same(Ob.Obj, Lk.Linked, ds, h)) -> {Lk.Runtime.with(Eg.Engine.runtime(Op.run(h, n)), Bd.Start.funs(Fr.Held(Ob.Obj, Ob.Obj, Lk.Linked, f, Op.run(h, n)))) == La.Start(Op.Seed.runtime(Ob.Obj, n), f, ds) : Ob.Obj}:
  %Fr.start.same(f, h, n, ds, e) : {Lk.Runtime.with(Eg.Engine.runtime(Op.run(h, n)), Bd.Start.funs(Fr.Held(Ob.Obj, Ob.Obj, Lk.Linked, f, Op.run(h, n)))) == Lk.Runtime.with(Op.Seed.runtime(Ob.Obj, n), _) : Ob.Obj}
  %Fr.runtime.ok(h, n) : {Lk.Runtime.with(Eg.Engine.runtime(Op.run(h, n)), Bd.Start.funs(Fr.Held(Ob.Obj, Ob.Obj, Lk.Linked, f, Op.run(h, n)))) == Lk.Runtime.with(_, Bd.Start.funs(Fr.Held(Ob.Obj, Ob.Obj, Lk.Linked, f, Op.run(h, n)))) : Ob.Obj}
  {==}

def La.the_start(n, h, ds, same):
  %Equal.sym(Bd.Known, Eg.Engine.known(Op.run(h, n)), Fr.Held(Ob.Obj, Ob.Obj, Lk.Linked, Op.Seed.fuel(Ob.Obj, n), Op.run(h, n)), Fr.held.ok(h, n)) :
    {Lk.Runtime.with(Eg.Engine.runtime(Op.run(h, n)), Bd.Start.funs(_)) == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}
  start.of(Op.Seed.fuel(Ob.Obj, n), h, n, ds, same)

def La.the_plain_start(n, h, ds, same):
  %Equal.sym(Bd.Known, Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), Fr.Held(Ob.Obj, Ob.Obj, Lk.Linked, 0n, Op.run(h, n)), Fr.plain.eta(Eg.Engine.known(Op.run(h, n)))) :
    {Lk.Runtime.with(Eg.Engine.runtime(Op.run(h, n)), Bd.Start.funs(_)) == La.Start(Op.Seed.runtime(Ob.Obj, n), 0n, ds) : Ob.Obj}
  start.of(0n, h, n, ds, same)

# Objects
# -------

# the object of what is made
def Of(m: Maybe<&2, Wk.Out<Ob.Obj>>) -> Maybe<&2, Ob.Obj>:
  Maybe.map(&2, Wk.Out<Ob.Obj>, Ob.Obj, o => Wk.Out.obj(Ob.Obj, o), m)

def got.of(-S: Data, m: Maybe<&2, Wk.Out<Ob.Obj>>, -st: S) -> {La.Got.obj(S, Wk.Got{m, st}) == Of(m) : Maybe<&2, Ob.Obj>}:
  match m:
    case Some{Wk.Out{_, _, _}}:
      {==}
    case None{}:
      {==}

def make.of(m: Maybe<&2, Wk.Out<Ob.Obj>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine) -> {La.Got.obj(Eg.Engine, Eg.Engine.make(m, s, k, st)) == Of(m) : Maybe<&2, Ob.Obj>}:
  match m:
    case Some{+o}:
      got.of(Eg.Engine, Some{o}, Eg.Engine.keep(o, s, k, st))
    case None{}:
      {==}

# an object that is there is the one that would be made
def look.of(x: Maybe<&2, Wk.Out<Ob.Obj>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine, -ks: List<&2, List<&2, Word(8n)>>, r: Oj.Right(x, Hi.Made(st, s, k), ks)) -> {La.Got.obj(Eg.Engine, Eg.Engine.look(x, s, k, st)) == Of(Hi.Made(st, s, k)) : Maybe<&2, Ob.Obj>}:
  match x:
    case Some{+o}:
      (e, _) = r
      %e : {La.Got.obj(Eg.Engine, Wk.Got{Some{o}, st}) == Of(_) : Maybe<&2, Ob.Obj>}
      got.of(Eg.Engine, Some{o}, st)
    case None{}:
      make.of(Hi.Made(st, s, k), s, k, st)

def made.fresh(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +e: Op.Same(Ob.Obj, Lk.Linked, ds, h), +s: Nt.Side, +k: List<&2, Word(8n)>) ->
  {Hi.Made(Op.run(h, n), s, k) == Bui.Known.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(Op.Seed.fuel(Ob.Obj, n), ds), s) : Maybe<&2, Wk.Out<Ob.Obj>>}:
  %Equal.sym(Bd.Known, Eg.Engine.known(Op.run(h, n)), Fr.Held(Ob.Obj, Ob.Obj, Lk.Linked, Op.Seed.fuel(Ob.Obj, n), Op.run(h, n)), Fr.held.ok(h, n)) :
    {Bui.Known.made(Ag.Def.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), _, s) == Bui.Known.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(Op.Seed.fuel(Ob.Obj, n), ds), s) : Maybe<&2, Wk.Out<Ob.Obj>>}
  Fr.made.same(Op.Seed.fuel(Ob.Obj, n), s, k, h, n, ds, e)

def La.an_object(n, h, ds, same, i):
  match i:
    case Nt.Home.def{+s, +k}:
      Equal.trans(Maybe<&2, Ob.Obj>, La.Got.obj(Eg.Engine, Eg.Engine.made(Op.run(h, n), s, k)), Of(Hi.Made(Op.run(h, n), s, k)), La.Object(Op.Seed.fuel(Ob.Obj, n), ds, Nt.Home.def{s, k}),
        look.of(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), s), s, k, Op.run(h, n), Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k)), Oj.objects.ok(h, n, k, s)),
        (%made.fresh(n, h, ds, same, s, k) : {Of(Hi.Made(Op.run(h, n), s, k)) == La.Got.obj(Bd.Book, Wk.Got{_, Op.Fresh.book(Op.Seed.fuel(Ob.Obj, n), ds)}) : Maybe<&2, Ob.Obj>};
          Equal.sym(Maybe<&2, Ob.Obj>, La.Got.obj(Bd.Book, Wk.Got{Hi.Made(Op.run(h, n), s, k), Op.Fresh.book(Op.Seed.fuel(Ob.Obj, n), ds)}), Of(Hi.Made(Op.run(h, n), s, k)), got.of(Bd.Book, Hi.Made(Op.run(h, n), s, k), Op.Fresh.book(Op.Seed.fuel(Ob.Obj, n), ds))) :
            {Of(Hi.Made(Op.run(h, n), s, k)) == La.Object(Op.Seed.fuel(Ob.Obj, n), ds, Nt.Home.def{s, k}) : Maybe<&2, Ob.Obj>}))
    case Nt.Home.rt{}:
      {==}

def plain.fresh(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +e: Op.Same(Ob.Obj, Lk.Linked, ds, h), +s: Nt.Side, +k: List<&2, Word(8n)>) ->
  {Bui.Known.made(Ag.Def.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s) == Bui.Known.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(0n, ds), s) : Maybe<&2, Wk.Out<Ob.Obj>>}:
  %Equal.sym(Bd.Known, Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), Fr.Held(Ob.Obj, Ob.Obj, Lk.Linked, 0n, Op.run(h, n)), Fr.plain.eta(Eg.Engine.known(Op.run(h, n)))) :
    {Bui.Known.made(Ag.Def.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), _, s) == Bui.Known.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(0n, ds), s) : Maybe<&2, Wk.Out<Ob.Obj>>}
  Fr.made.same(0n, s, k, h, n, ds, e)

def La.a_plain_object(n, h, ds, same, i):
  match i:
    case Nt.Home.def{+s, +k}:
      %plain.fresh(n, h, ds, same, s, k) : {La.Got.obj(Bd.Book, Wk.Got{Bui.Known.made(Ag.Def.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s), La.Bare(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n))}) == La.Got.obj(Bd.Book, Wk.Got{_, Op.Fresh.book(0n, ds)}) : Maybe<&2, Ob.Obj>}
      Equal.trans(Maybe<&2, Ob.Obj>, La.Got.obj(Bd.Book, Wk.Got{Bui.Known.made(Ag.Def.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s), La.Bare(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n))}), Of(Bui.Known.made(Ag.Def.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s)),
        La.Got.obj(Bd.Book, Wk.Got{Bui.Known.made(Ag.Def.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s), Op.Fresh.book(0n, ds)}),
        got.of(Bd.Book, Bui.Known.made(Ag.Def.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s), La.Bare(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n))),
        Equal.sym(Maybe<&2, Ob.Obj>, La.Got.obj(Bd.Book, Wk.Got{Bui.Known.made(Ag.Def.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s), Op.Fresh.book(0n, ds)}), Of(Bui.Known.made(Ag.Def.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s)),
          got.of(Bd.Book, Bui.Known.made(Ag.Def.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s), Op.Fresh.book(0n, ds))))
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

def uses.all(hs: List<&2, Nt.Home>, +h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +k: List<&2, Word(8n)>, +d: All.defs(hs), +u: Oj.Homed(hs, Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k)))) -> Tt.Uses(hs, k, Eg.Engine.users(Op.run(h, n))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{+s, +j}, +rest}:
      Tuple{Hi.users.ok(h, n, k, j, K.p2.fst(St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k)), j), Oj.Homed(rest, Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k))), u)),
        uses.all(rest, h, n, k, d, K.p2.snd(St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k)), j), Oj.Homed(rest, Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k))), u))}
    case Con{Nt.Home.rt{}, +rest}:
      K.ff(Tt.Uses(Con{Nt.Home.rt{}, rest}, k, Eg.Engine.users(Op.run(h, n))), d)

def no.obj(-T: Type, -o: Ob.Obj, e: {None{} == Some{o} : Maybe<&2, Ob.Obj>}) -> T:
  Empty.absurd(T, (%e : (m => Bool.pick(Type, Maybe.is_some(&2, Ob.Obj, m), Empty, Unit))(_); Unit{} : Empty))

def the.obj(+a: Ob.Obj, +o: Ob.Obj, e: {Some{a} == Some{o} : Maybe<&2, Ob.Obj>}) -> {a == o : Ob.Obj}:
  Equal.cong(Maybe<&2, Ob.Obj>, Ob.Obj, m => Maybe.default(&2, Ob.Obj, m, a), Some{a}, Some{o}, e)

# the homes that an object of k names have names that k uses
def homed.of(x: Maybe<&2, Wk.Out<Ob.Obj>>, -m: Maybe<&2, Wk.Out<Ob.Obj>>, +ks: List<&2, List<&2, Word(8n)>>, r: Oj.Right(x, m, ks), +o: Ob.Obj, e: {Of(x) == Some{o} : Maybe<&2, Ob.Obj>}) -> Oj.Homed(Ob.Obj.homes(o, Nil{}), ks):
  match x:
    case Some{+a}:
      (_, +u) = r
      %the.obj(Wk.Out.obj(Ob.Obj, a), o, e) : Oj.Homed(Ob.Obj.homes(_, Nil{}), ks)
      K.p2.snd(St.Sub(Wk.Out.names(Ob.Obj, a), ks), Oj.Homed(Ob.Obj.homes(Wk.Out.obj(Ob.Obj, a), Nil{}), ks), u)
    case None{}:
      no.obj(Oj.Homed(Ob.Obj.homes(o, Nil{}), ks), o, e)

def La.the_users(n, h, i, o, has):
  match i:
    case Nt.Home.def{+s, +k}:
      uses.all(Ob.Obj.homes(o, Nil{}), h, n, k, obj.defs(o), homed.of(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), s), Hi.Made(Op.run(h, n), s, k), Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k)), Oj.objects.ok(h, n, k, s), o, has))
    case Nt.Home.rt{}:
      no.obj(Tt.Uses(Ob.Obj.homes(o, Nil{}), Nil{}, Eg.Engine.users(Op.run(h, n))), o, has)

# Requests
# --------

def with.here(-O: Data, e: Co.Entry<O>, s: Nt.Side, -o: Wk.Out<O>, -ks: List<&2, List<&2, Word(8n)>>) -> {Co.Entry.out(O, Some{Co.Entry.with(O, e, s, o, ks)}, s) == Some{o} : Maybe<&2, Wk.Out<O>>}:
  match e s:
    case Co.Entry{_, _, _, _} Nt.Side.call{}:
      {==}
    case Co.Entry{_, _, _, _} Nt.Side.value{}:
      {==}
    case Co.Entry{_, _, _, _} Nt.Side.tree{}:
      {==}

def kept.out(+o: Wk.Out<Ob.Obj>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine) -> {Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.keep(o, s, k, st), k), s) == Some{o} : Maybe<&2, Wk.Out<Ob.Obj>>}:
  %Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.keep(o, s, k, st), k), Some{Hi.Kept(o, s, k, st)}, Hi.kept.here(o, s, k, st)) : {Eg.Entry.out(_, s) == Some{o} : Maybe<&2, Wk.Out<Ob.Obj>>}
  with.here(Ob.Obj, Maybe.default(&2, Co.Entry<Ob.Obj>, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k), Co.Entry.empty(Ob.Obj, Nil{})), s, o, Co.Picked.names(Hi.New(o, k, st)))

def kept.make(m: Maybe<&2, Wk.Out<Ob.Obj>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine, e: {Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}) ->
  {Of(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.make(m, s, k, st)), k), s)) == Of(m) : Maybe<&2, Ob.Obj>}:
  match m:
    case Some{+o}:
      %Equal.sym(Maybe<&2, Wk.Out<Ob.Obj>>, Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.keep(o, s, k, st), k), s), Some{o}, kept.out(o, s, k, st)) : {Of(_) == Of(Some{o}) : Maybe<&2, Ob.Obj>}
      {==}
    case None{}:
      %Equal.sym(Maybe<&2, Wk.Out<Ob.Obj>>, Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k), s), None{}, e) : {Of(_) == None{} : Maybe<&2, Ob.Obj>}
      {==}

def kept.look(x: Maybe<&2, Wk.Out<Ob.Obj>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine, +e: {Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k), s) == x : Maybe<&2, Wk.Out<Ob.Obj>>}) ->
  {Of(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.look(x, s, k, st)), k), s)) == La.Got.obj(Eg.Engine, Eg.Engine.look(x, s, k, st)) : Maybe<&2, Ob.Obj>}:
  match x:
    case Some{+o}:
      %Equal.sym(Maybe<&2, Wk.Out<Ob.Obj>>, Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k), s), Some{o}, e) : {Of(_) == La.Got.obj(Eg.Engine, Wk.Got{Some{o}, st}) : Maybe<&2, Ob.Obj>}
      Equal.sym(Maybe<&2, Ob.Obj>, La.Got.obj(Eg.Engine, Wk.Got{Some{o}, st}), Of(Some{o}), got.of(Eg.Engine, Some{o}, st))
    case None{}:
      Equal.trans(Maybe<&2, Ob.Obj>, Of(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.make(Hi.Made(st, s, k), s, k, st)), k), s)), Of(Hi.Made(st, s, k)), La.Got.obj(Eg.Engine, Eg.Engine.make(Hi.Made(st, s, k), s, k, st)),
        kept.make(Hi.Made(st, s, k), s, k, st, e),
        Equal.sym(Maybe<&2, Ob.Obj>, La.Got.obj(Eg.Engine, Eg.Engine.make(Hi.Made(st, s, k), s, k, st)), Of(Hi.Made(st, s, k)), make.of(Hi.Made(st, s, k), s, k, st)))

def La.an_object_is_kept(n, h, s, k):
  kept.look(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), s), s, k, Op.run(h, n), {==})

# a new object for one side leaves those of the others
def with.other(s: Nt.Side, r: Nt.Side, e: Maybe<&2, Co.Entry<Ob.Obj>>, -a: Wk.Out<Ob.Obj>, -ks: List<&2, List<&2, Word(8n)>>, -o: Ob.Obj, f: {Eg.Entry.out(e, s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}, h: {Of(Eg.Entry.out(e, r)) == Some{o} : Maybe<&2, Ob.Obj>}) ->
  {Of(Eg.Entry.out(Some{Co.Entry.with(Ob.Obj, Maybe.default(&2, Co.Entry<Ob.Obj>, e, Co.Entry.empty(Ob.Obj, Nil{})), s, a, ks)}, r)) == Some{o} : Maybe<&2, Ob.Obj>}:
  match s r e:
    case _ _ None{}:
      no.obj({Of(Eg.Entry.out(Some{Co.Entry.with(Ob.Obj, Co.Entry.empty(Ob.Obj, Nil{}), s, a, ks)}, r)) == Some{o} : Maybe<&2, Ob.Obj>}, o, h)
    case Nt.Side.call{} Nt.Side.call{} Some{Co.Entry{_, _, _, _}}:
      no.obj({Some{Wk.Out.obj(Ob.Obj, a)} == Some{o} : Maybe<&2, Ob.Obj>}, o, (%f : {Of(_) == Some{o} : Maybe<&2, Ob.Obj>}; h : {None{} == Some{o} : Maybe<&2, Ob.Obj>}))
    case Nt.Side.call{} Nt.Side.value{} Some{Co.Entry{_, _, _, _}}:
      h
    case Nt.Side.call{} Nt.Side.tree{} Some{Co.Entry{_, _, _, _}}:
      h
    case Nt.Side.value{} Nt.Side.call{} Some{Co.Entry{_, _, _, _}}:
      h
    case Nt.Side.value{} Nt.Side.value{} Some{Co.Entry{_, _, _, _}}:
      no.obj({Some{Wk.Out.obj(Ob.Obj, a)} == Some{o} : Maybe<&2, Ob.Obj>}, o, (%f : {Of(_) == Some{o} : Maybe<&2, Ob.Obj>}; h : {None{} == Some{o} : Maybe<&2, Ob.Obj>}))
    case Nt.Side.value{} Nt.Side.tree{} Some{Co.Entry{_, _, _, _}}:
      h
    case Nt.Side.tree{} Nt.Side.call{} Some{Co.Entry{_, _, _, _}}:
      h
    case Nt.Side.tree{} Nt.Side.value{} Some{Co.Entry{_, _, _, _}}:
      h
    case Nt.Side.tree{} Nt.Side.tree{} Some{Co.Entry{_, _, _, _}}:
      no.obj({Some{Wk.Out.obj(Ob.Obj, a)} == Some{o} : Maybe<&2, Ob.Obj>}, o, (%f : {Of(_) == Some{o} : Maybe<&2, Ob.Obj>}; h : {None{} == Some{o} : Maybe<&2, Ob.Obj>}))

def stays.keep(b: Bool, +a: Wk.Out<Ob.Obj>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine, +r: Nt.Side, +j: List<&2, Word(8n)>, -o: Ob.Obj, +q: {Sd.Name.is_eq(k, j) == b : Bool}, f: {Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}, h: {Of(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, j), r)) == Some{o} : Maybe<&2, Ob.Obj>}) ->
  {Of(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.keep(a, s, k, st), j), r)) == Some{o} : Maybe<&2, Ob.Obj>}:
  match b:
    case True{}:
      %Np.name.eq(k, j, q) : {Of(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.keep(a, s, k, st), _), r)) == Some{o} : Maybe<&2, Ob.Obj>}
      %Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.keep(a, s, k, st), k), Some{Hi.Kept(a, s, k, st)}, Hi.kept.here(a, s, k, st)) : {Of(Eg.Entry.out(_, r)) == Some{o} : Maybe<&2, Ob.Obj>}
      with.other(s, r, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k), a, Co.Picked.names(Hi.New(a, k, st)), o, f, (%Equal.sym(List<&2, Word(8n)>, k, j, Np.name.eq(k, j, q)) : {Of(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, _), r)) == Some{o} : Maybe<&2, Ob.Obj>}; h : {Of(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k), r)) == Some{o} : Maybe<&2, Ob.Obj>}))
    case False{}:
      %Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.keep(a, s, k, st), j), Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, j), Hi.kept.other(a, s, k, st, j, q)) : {Of(Eg.Entry.out(_, r)) == Some{o} : Maybe<&2, Ob.Obj>}
      h

def La.an_object_stays(n, h, s, k, i, o, has):
  match i:
    case Nt.Home.def{+r, +j}:
      +e = {has : {Of(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), j), r)) == Some{o} : Maybe<&2, Ob.Obj>}}
      Hi.made.case(st => {Of(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, j), r)) == Some{o} : Maybe<&2, Ob.Obj>}, s, k, Op.run(h, n), e, +a => _ => f => stays.keep(Sd.Name.is_eq(k, j), a, s, k, Op.run(h, n), r, j, o, {==}, f, e))
    case Nt.Home.rt{}:
      has

# Loads and edits
# ---------------

# a name that a set misses is not among those that were put in. The set can be any one
def add.no.if(b: Bool, c: Bool, +j: List<&2, Word(8n)>, s: Co.Picked, +k: List<&2, Word(8n)>, +e: {Co.Picked.has(s, j) == b : Bool}, +f: {Sd.Name.is_eq(j, k) == c : Bool}, q: {Co.Picked.has(Co.Picked.if(b, j, s), k) == False{} : Bool}) ->
  K.P2({c == False{} : Bool}, {Co.Picked.has(s, k) == False{} : Bool}):
  match b c s:
    case True{} True{} +s0:
      +r = {q : {Co.Picked.has(s0, k) == False{} : Bool}}
      Tuple{(%r : {True{} == _ : Bool}; (%Np.name.eq(j, k, f) : {True{} == Co.Picked.has(s0, _) : Bool}; Equal.sym(Bool, Co.Picked.has(s0, j), True{}, e) : {True{} == Co.Picked.has(s0, k) : Bool}) : {True{} == False{} : Bool}), r}
    case True{} False{} s0:
      Tuple{{==}, q}
    case False{} True{} Co.Picked{+ks, +t}:
      K.ft(K.P2({True{} == False{} : Bool}, {Co.Picked.has(Co.Picked{ks, t}, k) == False{} : Bool}),
        (%Np.get.same(Unit, j, Some{Unit{}}, t) : {Maybe.is_some(&2, Unit, _) == False{} : Bool}; (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, f)) : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, _, Nm.Trie.set(Unit, j, Some{Unit{}}, t))) == False{} : Bool}; q : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, j, Nm.Trie.set(Unit, j, Some{Unit{}}, t))) == False{} : Bool}) : {True{} == False{} : Bool}))
    case False{} False{} Co.Picked{+ks, +t}:
      Tuple{{==}, (%Np.get.other(Unit, k, j, Some{Unit{}}, t, Np.name.sym(j, k, f)) : {Maybe.is_some(&2, Unit, _) == False{} : Bool}; q : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, t)) == False{} : Bool})}

def adds.no(js: List<&2, List<&2, Word(8n)>>, +s: Co.Picked, +k: List<&2, Word(8n)>, q: {Co.Picked.has(Co.Picked.adds(js, s), k) == False{} : Bool}) -> K.P2(St.Out(js, k), {Co.Picked.has(s, k) == False{} : Bool}):
  match js:
    case Nil{}:
      Tuple{{==}, q}
    case Con{+j, +rest}:
      +r = adds.no(rest, Co.Picked.add(j, s), k, q)
      +t = add.no.if(Co.Picked.has(s, j), Sd.Name.is_eq(j, k), j, s, k, {==}, {==}, K.p2.snd(St.Out(rest, k), {Co.Picked.has(Co.Picked.add(j, s), k) == False{} : Bool}, r))
      Tuple{(%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, K.p2.fst({Sd.Name.is_eq(j, k) == False{} : Bool}, {Co.Picked.has(s, k) == False{} : Bool}, t)) : {Bool.or(_, Co.Names.has(rest, k)) == False{} : Bool};
          K.p2.fst(St.Out(rest, k), {Co.Picked.has(Co.Picked.add(j, s), k) == False{} : Bool}, r) : St.Out(Con{j, rest}, k)),
        K.p2.snd({Sd.Name.is_eq(j, k) == False{} : Bool}, {Co.Picked.has(s, k) == False{} : Bool}, t)}

def changed.no(-O: Data, -L: Data, js: List<&2, List<&2, Word(8n)>>, la: Co.Last<O, L>, +k: List<&2, Word(8n)>, q: {Co.Picked.has(Co.Last.changes(O, L, Co.Last.changed(O, L, js, la)), k) == False{} : Bool}) -> K.P2(St.Out(js, k), {Co.Picked.has(Co.Last.changes(O, L, la), k) == False{} : Bool}):
  match la:
    case Co.Last{_, _, _, _, _, +ch}:
      adds.no(js, ch, k, q)

# a def that is not marked is not done again, and its objects are not dropped
def quiet.of(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, q: {Co.Picked.has(Eg.Last.changes(Eg.Engine.last(Mv.Move.run(m, st))), k) == False{} : Bool}) -> K.P2(St.Out(Ag.Marked(m, st), k), St.Out(Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, st), k)):
  +r = changed.no(Ob.Obj, Lk.Linked, Ag.Marked(m, st), Eg.Last.changed(Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, st), Eg.Engine.last(st)), k, q)
  Tuple{K.p2.fst(St.Out(Ag.Marked(m, st), k), {Co.Picked.has(Eg.Last.changes(Eg.Last.changed(Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, st), Eg.Engine.last(st))), k) == False{} : Bool}, r),
    K.p2.fst(St.Out(Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, st), k), {Co.Picked.has(Eg.Last.changes(Eg.Engine.last(st)), k) == False{} : Bool},
      changed.no(Ob.Obj, Lk.Linked, Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, st), Eg.Engine.last(st), k, K.p2.snd(St.Out(Ag.Marked(m, st), k), {Co.Picked.has(Eg.Last.changes(Eg.Last.changed(Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, st), Eg.Engine.last(st))), k) == False{} : Bool}, r)))}

# so its entry is the same
def entry.same(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, +d: St.Out(Ag.Marked(m, st), k), +a: St.Out(Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, st), k)) -> {Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Mv.Move.run(m, st), k) == Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k) : Maybe<&2, Co.Entry<Ob.Obj>>}:
  Equal.trans(Maybe<&2, Co.Entry<Ob.Obj>>, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Mv.Move.run(m, st), k), Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st))), Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k), Hi.entry.stays(m, st, k, a),
    En.drop.out(Ob.Obj, Ag.Dropped(m, st), Eg.Engine.entries(st), k, Pk.dropped.out(Ob.Obj, Eg.Engine.is_wide(st), Ag.Marked(m, st), Co.Ifaces.changed(Ag.Redone(m, st)), Eg.Engine.entries(st), k, d)))

# a name without a def has no Iface, and only such a one
def iface.none(d: Maybe<&2, Bk.Def>, +fd: Bool, +f: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>, e: {Co.Iface.of(~Tune.limits(), d, fd, f, t) == None{} : Maybe<&2, Bd.Iface>}) -> {Bool.not(Maybe.is_some(&2, Bk.Def, d)) == True{} : Bool}:
  match d:
    case Some{+d0}:
      Empty.absurd({False{} == True{} : Bool}, (%Equal.sym(Maybe<&2, Bd.Iface>, Some{Bd.Def.iface(~Tune.limits(), fd, f, t, d0)}, None{}, e) : (m => Bool.pick(Type, Maybe.is_some(&2, Bd.Iface, m), Empty, Unit))(_); Unit{} : Empty))
    case None{}:
      {==}

def none.iface(d: Maybe<&2, Bk.Def>, -fd: Bool, -f: Nm.Trie<Nv.Sig>, -t: Nm.Trie<Bk.Def>, e: {Bool.not(Maybe.is_some(&2, Bk.Def, d)) == True{} : Bool}) -> {Co.Iface.of(~Tune.limits(), d, fd, f, t) == None{} : Maybe<&2, Bd.Iface>}:
  match d:
    case Some{+d0}:
      K.ff({Co.Iface.of(~Tune.limits(), Some{d0}, fd, f, t) == None{} : Maybe<&2, Bd.Iface>}, e)
    case None{}:
      {==}

# a name that k uses, and that had no def, has none when the objects of k stay: a def that
# comes changes the Iface of its name
def free.stays(+h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +m: Mv.Move, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +d: St.Out(Ag.Marked(m, Op.run(h, n)), k), +u: St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k)), j),
  e: {Bool.not(Maybe.is_some(&2, Bk.Def, Ag.Def.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), j))) == True{} : Bool}) -> {Bool.not(Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, j, Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n))))) == True{} : Bool}:
  iface.none(Nm.Trie.get(Bk.Def, j, Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n))), Ag.Fd(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n)), Mv.Move.sigs(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n)),
    (%Oj.ifs.ok(Con{Op.Op.move{m}, h}, n, j) : {_ == None{} : Maybe<&2, Bd.Iface>};
      Equal.trans(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, j, Co.Ifaces.trie(Ag.Redone(m, Op.run(h, n)))), Nm.Trie.get(Bd.Iface, j, Ag.Ifs(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n))), None{},
        If.redo.changed(~Tune.limits(), Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n)), Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n)), Ag.Fd(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n)), Ag.Same(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n)), Mv.Move.sigs(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n)), Co.Diff.sigs(Ag.Found(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n))), Co.Ifaces{Ag.Ifs(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n)), Nil{}}, j,
          Ag.not.in(Co.Names.has(Co.Ifaces.changed(Ag.Redone(m, Op.run(h, n))), j), Co.Names.has(Ag.Marked(m, Op.run(h, n)), k),
            x => Us.all.here(Co.Ifaces.changed(Ag.Redone(m, Op.run(h, n))), Eg.Engine.users(Op.run(h, n)), Co.Picked.empty(), j, k, St.good.empty(), x, Hi.users.ok(h, n, k, j, u)), d)),
        Equal.trans(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, j, Ag.Ifs(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n))), Co.Iface.of(~Tune.limits(), Ag.Def.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), j), Bd.Known.found(Eg.Engine.known(Op.run(h, n))), Ag.Sigs(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n)), Eg.Engine.defs(Op.run(h, n))), None{}, Oj.ifs.ok(h, n, j),
          none.iface(Ag.Def.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), j), Bd.Known.found(Eg.Engine.known(Op.run(h, n))), Ag.Sigs(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n)), Eg.Engine.defs(Op.run(h, n)), e))) :
      {Co.Iface.of(~Tune.limits(), Nm.Trie.get(Bk.Def, j, Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n))), Ag.Fd(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n)), Mv.Move.sigs(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n))) == None{} : Maybe<&2, Bd.Iface>}))

def unless.not(b: Bool, -P: Data, p: {b == True{} : Bool} -> P) -> La.Unless(Bool.not(b), P):
  match b:
    case True{}:
      p({==})
    case False{}:
      Unit{}

def free.all(hs: List<&2, Nt.Home>, +h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +m: Mv.Move, +k: List<&2, Word(8n)>, +d: St.Out(Ag.Marked(m, Op.run(h, n)), k), +u: Oj.Homed(hs, Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k)))) -> La.Free(hs, Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{+s, +j}, +rest}:
      Tuple{unless.not(Be.Home.is_free(Nt.Home.def{s, j}, Eg.Engine.defs(Op.run(h, n))), {Be.Home.is_free(Nt.Home.def{s, j}, Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n))) == True{} : Bool},
          e => free.stays(h, n, m, k, j, d, K.p2.fst(St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k)), j), Oj.Homed(rest, Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k))), u), e)),
        free.all(rest, h, n, m, k, d, K.p2.snd(St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k)), j), Oj.Homed(rest, Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k))), u))}
    case Con{Nt.Home.rt{}, +rest}:
      Tuple{{==}, free.all(rest, h, n, m, k, d, u)}

def quiet.stays(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +m: Mv.Move, +s: Nt.Side, +k: List<&2, Word(8n)>, +o: Ob.Obj, +has: {Of(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), s)) == Some{o} : Maybe<&2, Ob.Obj>}, +d: St.Out(Ag.Marked(m, Op.run(h, n)), k), +a: St.Out(Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n)), k)) ->
  K.P2({Of(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Mv.Move.run(m, Op.run(h, n)), k), s)) == Some{o} : Maybe<&2, Ob.Obj>}, La.Free(Ob.Obj.homes(o, Nil{}), Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n)))):
  Tuple{(%Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Mv.Move.run(m, Op.run(h, n)), k), Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), entry.same(m, Op.run(h, n), k, d, a)) : {Of(Eg.Entry.out(_, s)) == Some{o} : Maybe<&2, Ob.Obj>}; has : {Of(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Mv.Move.run(m, Op.run(h, n)), k), s)) == Some{o} : Maybe<&2, Ob.Obj>}),
    free.all(Ob.Obj.homes(o, Nil{}), h, n, m, k, d, homed.of(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), s), Hi.Made(Op.run(h, n), s, k), Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k)), Oj.objects.ok(h, n, k, s), o, has))}

def La.a_quiet_def_stays(n, h, m, i, o, has, quiet):
  match i:
    case Nt.Home.def{+s, +k}:
      +r = quiet.of(m, Op.run(h, n), k, quiet)
      quiet.stays(n, h, m, s, k, o, has, K.p2.fst(St.Out(Ag.Marked(m, Op.run(h, n)), k), St.Out(Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n)), k), r), K.p2.snd(St.Out(Ag.Marked(m, Op.run(h, n)), k), St.Out(Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n)), k), r))
    case Nt.Home.rt{}:
      no.obj(K.P2({None{} == Some{o} : Maybe<&2, Ob.Obj>}, La.Free(Ob.Obj.homes(o, Nil{}), Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(h, n)))), o, has)
