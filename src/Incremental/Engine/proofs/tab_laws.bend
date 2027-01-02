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
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Compiler/Code/impl.bend as Imp
import ../../../Program/impl.bend as Imp2
import ../../../Compiler/Select/impl.bend as Imp3
import ../../../Compiler/Flat/impl.bend as Imp4
import ../../../Compiler/Runtime/impl.bend as Imp5
import ../../../Compiler/Drive/proofs/terms.bend as Te
import ../../../Compiler/Spirv/Build/proofs/terms.bend as Te2
import ../../../Demand/terms.bend as Te3

# Defs and the start
# ------------------

def La.the_defs(n, h, ds, same, k):
  Fr.def.same(h, n, ds, same, k)

def start.of(+f: Nat, +h: Op.Ops(), +n: Op.Seed, +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h)) -> {Lk.Runtime.with(Eg.Engine.runtime(Op.run(h, n)), Bd.Start.funs(Fr.Held(f, Op.run(h, n)))) == La.Start(Op.Seed.runtime(n), f, ds) : Ob.Obj}:
  +t3 = Imp2.Program.name.main()
  -t1 = Bd.Start.funs(Fr.Held(f, Op.run(h, n)))
  -t2 = Lk.Runtime.with(Eg.Engine.runtime(Op.run(h, n)), t1)
  %{(%Equal.cong(Maybe<&2, Nv.Sig>, Imp.Code, x0 => Te2.push.app(x0), Nm.Trie.get(Nv.Sig, t3, Ag.Sigs(Op.run(h, n))), Nm.Trie.get(Nv.Sig, t3, Nv.Sigs.of(ds)), Fr.sig.same(h, n, ds, e, t3)) : {Bd.Start.funs(Bd.Known{f, Ag.Sigs(Op.run(h, n)), Ag.Ifs(Op.run(h, n)), Op.found.known(h, n)}) == Imp3.Home.funs(Imp4.Start.flat(Imp5.Rt.start(), Nm.Trie.empty{}, _)) : List<&2, Nt.Fun>}; {==}) : {t1 == Bd.Start.funs(Op.Fresh(f, ds)) : List<&2, Nt.Fun>}} : {t2 == Lk.Runtime.with(Op.Seed.runtime(n), _) : Ob.Obj}
  %Fr.runtime.ok(h, n) : {t2 == Lk.Runtime.with(_, t1) : Ob.Obj}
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
  {Hi.Made(Op.run(h, n), s, k) == Bui.Known.made(Te.get.of(k, ds), Op.Fresh(Op.Seed.fuel(n), ds), s) : Maybe<&2, Bui.Out>}:
  %Equal.sym(Bd.Known, Eg.Engine.known(Op.run(h, n)), Fr.Held(Op.Seed.fuel(n), Op.run(h, n)), Fr.held.ok(h, n)) :
    {Bui.Known.made(Ag.Def.at(Op.run(h, n), k), _, s) == Bui.Known.made(Te.get.of(k, ds), Op.Fresh(Op.Seed.fuel(n), ds), s) : Maybe<&2, Bui.Out>}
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
  {Bui.Known.made(Ag.Def.at(Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s) == Bui.Known.made(Te.get.of(k, ds), Op.Fresh(0n, ds), s) : Maybe<&2, Bui.Out>}:
  %Equal.sym(Bd.Known, Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), Fr.Held(0n, Op.run(h, n)), Fr.plain.eta(Eg.Engine.known(Op.run(h, n)))) :
    {Bui.Known.made(Ag.Def.at(Op.run(h, n), k), _, s) == Bui.Known.made(Te.get.of(k, ds), Op.Fresh(0n, ds), s) : Maybe<&2, Bui.Out>}
  Fr.made.same(0n, s, k, h, n, ds, e)

def La.a_plain_object(n, h, ds, same, i):
  match i:
    case Nt.Home.def{+s, +k}:
      %plain.fresh(n, h, ds, same, s, k) : {La.Got.obj(Bd.Book, Bui.Got{Bui.Known.made(Ag.Def.at(Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s), La.Bare(Op.run(h, n))}) == La.Got.obj(Bd.Book, Bui.Got{_, Op.Fresh.book(0n, ds)}) : G.Obj()}
      %Equal.sym(G.Obj(), La.Got.obj(Bd.Book, Bui.Got{Bui.Known.made(Ag.Def.at(Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s), Op.Fresh.book(0n, ds)}), Of(Bui.Known.made(Ag.Def.at(Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s)),
          got.of(Bd.Book, Bui.Known.made(Ag.Def.at(Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s), Op.Fresh.book(0n, ds))) : {La.Got.obj(Bd.Book, Bui.Got{Bui.Known.made(Ag.Def.at(Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s), La.Bare(Op.run(h, n))}) == _ : G.Obj()}
      got.of(Bd.Book, Bui.Known.made(Ag.Def.at(Op.run(h, n), k), Bd.Known.plain(Eg.Engine.known(Op.run(h, n))), s), La.Bare(Op.run(h, n)))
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
      K1.Yes(False{})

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
      -t1 = Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k))
      Tuple{Hi.users.ok(h, n, k, j, K1.p2.fst(St.In(t1, j), Oj.Homed(rest, t1), u)),
        uses.all(rest, h, n, k, d, K1.p2.snd(St.In(t1, j), Oj.Homed(rest, t1), u))}
    case Con{Nt.Home.rt{}, _}:
      K1.ff(Tn.Uses(hs, k, Eg.Engine.users(Op.run(h, n))), d)

def no.obj(-T: Type, -o: Ob.Obj, e: {None{} == Some{o} : G.Obj()}) -> T:
  Empty.absurd(T, (%e : (m => Bool.pick(Type, Maybe.is_some(&2, Ob.Obj, m), Empty, Unit))(_); Unit{} : Empty))

# the homes that an object of k names have names that k uses
def homed.of(x: Maybe<&2, Bui.Out>, -m: Maybe<&2, Bui.Out>, +ks: List<&2, List<&2, Word(8n)>>, r: Oj.Right(x, m, ks), +o: Ob.Obj, e: {Of(x) == Some{o} : G.Obj()}) -> Oj.Homed(Ob.Obj.homes(o, Nil{}), ks):
  match x:
    case Some{+a}:
      (_, u) = r
      %e : Oj.Homed(Ob.Obj.homes(Maybe.default(&2, Ob.Obj, _, Bui.Out.obj(a)), Nil{}), ks)
      K1.p2.snd(St.Sub(Bui.Out.names(a), ks), Oj.Homed(Ob.Obj.homes(Bui.Out.obj(a), Nil{}), ks), u)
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
      +t1 = Hi.Made(st, s, k)
      %Equal.sym(G.Obj(), La.Got.obj(Eg.Engine, Eg.Engine.make(t1, s, k, st)), Of(t1), make.of(t1, s, k, st)) : {Of(Eg.Entry.out(Ag.Entry.at(Op.Got.state(Eg.Engine.make(t1, s, k, st)), k), s)) == _ : G.Obj()}
      By.maybe(Bui.Out, t1, m => {Of(Eg.Entry.out(Ag.Entry.at(Op.Got.state(Eg.Engine.make(m, s, k, st)), k), s)) == Of(m) : G.Obj()}, (%Equal.sym(Maybe<&2, Bui.Out>, Eg.Entry.out(Ag.Entry.at(st, k), s), None{}, e) : {Of(_) == None{} : G.Obj()}; {==}), +o2 => (-t2 = Ag.Entry.at(Eg.Engine.keep(o2, s, k, st), k); (%Equal.sym(Maybe<&2, Bui.Out>, Eg.Entry.out(t2, s), Some{o2}, (%Equal.sym(Maybe<&2, Eg.Entry>, t2, Some{Hi.Kept(o2, s, k, st)}, Hi.kept.here(o2, s, k, st)) : {Eg.Entry.out(_, s) == Some{o2} : Maybe<&2, Bui.Out>}; {\{Eg.Entry: _ => _ => _ => _ => \{Nt.Side.call: {==}; \{Nt.Side.value: {==}; \{Nt.Side.tree: {==}; \{}}}}; \{}} : @e2: Eg.Entry -> @s2: Nt.Side -> {Eg.Entry.out(Some{Eg.Entry.with(e2, s2, o2, Eg.Picked.names(Hi.New(o2, k, st)))}, s2) == Some{o2} : Maybe<&2, Bui.Out>}}(Maybe.default(&2, Eg.Entry, Ag.Entry.at(st, k), Eg.Entry.empty(Nil{})), s))) : {Of(_) == Of(Some{o2}) : G.Obj()}; {==})))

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
      Hi.made.case(st => {Of(Eg.Entry.out(Ag.Entry.at(st, j), r)) == Some{o} : G.Obj()}, s, k, Op.run(h, n), e, a => _ => f => stays.keep(Sd.Name.is_eq(k, j), a, s, k, Op.run(h, n), r, j, o, {==}, f, e))
    case Nt.Home.rt{}:
      has

def adds.no(js: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, q: K1.No(Eg.Picked.has(Eg.Picked.adds(js, s), k))) -> K1.P2(St.Out(js, k), K1.No(Eg.Picked.has(s, k))):
  match js:
    case Nil{}:
      Tuple{{==}, q}
    case Con{+j, +rest}:
      -t3 = K1.No(Eg.Picked.has(Eg.Picked.add(j, s), k))
      +t1 = Sd.Name.is_eq(j, k)
      +r = adds.no(rest, Eg.Picked.add(j, s), k, q)
      +t = {\{True: \{True: +s0 => e2 => f2 => q2 => (+r2 = {q2 : K1.No(Eg.Picked.has(s0, k))}; Tuple{(%r2 : {True{} == _ : Bool}; (%Np.name.eq(j, k, f2) : {True{} == Eg.Picked.has(s0, _) : Bool}; Equal.sym(Bool, Eg.Picked.has(s0, j), True{}, e2) : {True{} == Eg.Picked.has(s0, k) : Bool}) : K1.No(True{})), r2}); \{False: s0 => e2 => f2 => q2 => Tuple{{==}, q2}; \{}}}; \{False: \{True: \{Eg.Picked: w2862 => +t2 => e2 => f2 => q2 => K1.ft(K1.P2(K1.No(True{}), K1.No(Eg.Picked.has(Eg.Picked{w2862, t2}, k))), (%Np.get.same(Unit, j, Some{Unit{}}, t2) : K1.No(Maybe.is_some(&2, Unit, _)); (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, f2)) : K1.No(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, _, Te3.set.of2(j, t2)))); q2 : K1.No(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, j, Te3.set.of2(j, t2))))) : K1.No(True{}))); \{}}; \{False: \{Eg.Picked: _ => +t2 => e2 => f2 => q2 => Tuple{{==}, (%Np.get.other(Unit, k, j, Some{Unit{}}, t2, Np.name.sym(j, k, f2)) : K1.No(Maybe.is_some(&2, Unit, _)); q2 : K1.No(Te3.is_some.of2(k, t2)))}; \{}}; \{}}}; \{}}} : @b2: Bool -> @c2: Bool -> @s2: Eg.Picked -> @+e2: {Eg.Picked.has(s2, j) == b2 : Bool} -> @+f2: {t1 == c2 : Bool} -> @q2: K1.No(Eg.Picked.has(Eg.Picked.if(b2, j, s2), k)) -> K1.P2(K1.No(c2), K1.No(Eg.Picked.has(s2, k)))}(Eg.Picked.has(s, j), t1, s, {==}, {==}, K1.p2.snd(St.Out(rest, k), t3, r))
      Tuple{(%Equal.sym(Bool, t1, False{}, K1.p2.fst(K1.No(t1), K1.No(Eg.Picked.has(s, k)), t)) : K1.No(Bool.or(_, Sd.Names.has(rest, k)));
          K1.p2.fst(St.Out(rest, k), t3, r) : St.Out(js, k)),
        K1.p2.snd(K1.No(t1), K1.No(Eg.Picked.has(s, k)), t)}

def changed.no(js: List<&2, List<&2, Word(8n)>>, la: Eg.Last, +k: List<&2, Word(8n)>, q: K1.No(Eg.Picked.has(Eg.Last.changes(Eg.Last.changed(js, la)), k))) -> K1.P2(St.Out(js, k), K1.No(Eg.Picked.has(Eg.Last.changes(la), k))):
  match la:
    case Eg.Last{_, _, _, _, _, +ch}:
      adds.no(js, ch, k, q)

# a def that is not marked is not done again, and its objects are not dropped
def quiet.of(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, q: K1.No(Eg.Picked.has(Eg.Last.changes(Eg.Engine.last(Mv.Move.run(m, st))), k))) -> K1.P2(St.Out(Ag.Marked(m, st), k), St.Out(Ag.Again(m, st), k)):
  +t1 = Eg.Last.changed(Ag.Again(m, st), Eg.Engine.last(st))
  -t2 = K1.No(Eg.Picked.has(Eg.Last.changes(t1), k))
  +r = changed.no(Ag.Marked(m, st), t1, k, q)
  Tuple{K1.p2.fst(St.Out(Ag.Marked(m, st), k), t2, r),
    K1.p2.fst(St.Out(Ag.Again(m, st), k), K1.No(Eg.Picked.has(Eg.Last.changes(Eg.Engine.last(st)), k)), changed.no(Ag.Again(m, st), Eg.Engine.last(st), k, K1.p2.snd(St.Out(Ag.Marked(m, st), k), t2, r)))}

def none.iface(d: Maybe<&2, Bk.Def>, -fd: Bool, -f: Nm.Trie<Nv.Sig>, -t: Nm.Trie<Bk.Def>, e: K1.Yes(Bool.not(Maybe.is_some(&2, Bk.Def, d)))) -> {Eg.Iface.of(d, fd, f, t) == None{} : Maybe<&2, Bd.Iface>}:
  match d:
    case Some{_}:
      K1.ff({Eg.Iface.of(d, fd, f, t) == None{} : Maybe<&2, Bd.Iface>}, e)
    case None{}:
      {==}

def free.all(hs: List<&2, Nt.Home>, +h: Op.Ops(), +n: Op.Seed, +m: Mv.Move, +k: List<&2, Word(8n)>, +d: St.Out(Ag.Marked(m, Op.run(h, n)), k), +u: Oj.Homed(hs, Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)))) -> La.Free(hs, Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{+s, +j}, +rest}:
      +t6 = Eg.Engine.defs(Op.run(h, n))
      +t5 = Ag.Fd(m, Op.run(h, n))
      +t4 = Ag.Redone(m, Op.run(h, n))
      -t8 = Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(t4))
      +t3 = Mv.Move.sigs(m, Op.run(h, n))
      -t2 = Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k))
      +t1 = Mv.Move.defs(m, Op.run(h, n))
      -t7 = K1.Yes(Eg.Home.is_free(Nt.Home.def{s, j}, t1))
      Tuple{By.bool(Eg.Home.is_free(Nt.Home.def{s, j}, t6), b => @p: (K1.Yes(b) -> t7) -> La.Unless(Bool.not(b), t7), p => p({==}), p => Unit{})(e => By.maybe(Bk.Def, Nm.Trie.get(Bk.Def, j, t1), d2 => @e2: {Eg.Iface.of(d2, t5, t3, t1) == None{} : Maybe<&2, Bd.Iface>} -> K1.Yes(Bool.not(Maybe.is_some(&2, Bk.Def, d2))), e2 => {==}, d0 => e2 => Empty.absurd(K1.Yes(False{}), (%Equal.sym(Maybe<&2, Bd.Iface>, Some{Bd.Def.iface(t5, t3, t1, d0)}, None{}, e2) : (m2 => Bool.pick(Type, Maybe.is_some(&2, Bd.Iface, m2), Empty, Unit))(_); Unit{} : Empty)))((%Oj.ifs.ok(Con{Op.Op.move{m}, h}, n, j) : {_ == None{} : Maybe<&2, Bd.Iface>}; (%none.iface(Ag.Def.at(Op.run(h, n), j), Op.found.known(h, n), Ag.Sigs(Op.run(h, n)), t6, e) : {t8 == _ : Maybe<&2, Bd.Iface>}; %Oj.ifs.ok(h, n, j) : {t8 == _ : Maybe<&2, Bd.Iface>}; If.redo.changed(Ag.Again(m, Op.run(h, n)), t6, t1, t5, Ag.Same(m, Op.run(h, n)), t3, Eg.Diff.sigs(Ag.Found(m, Op.run(h, n))), Eg.Ifaces{Ag.Ifs(Op.run(h, n)), Nil{}}, j, Bo.not.in(Sd.Names.has(Eg.Ifaces.changed(t4), j), Sd.Names.has(Ag.Marked(m, Op.run(h, n)), k), x => Us.all.here(Eg.Ifaces.changed(t4), Eg.Engine.users(Op.run(h, n)), Eg.Picked.empty(), j, k, St.good.empty(), x, Hi.users.ok(h, n, k, j, K1.p2.fst(St.In(t2, j), Oj.Homed(rest, t2), u))), d))) : {Eg.Iface.of(Nm.Trie.get(Bk.Def, j, t1), t5, t3, t1) == None{} : Maybe<&2, Bd.Iface>}))),
        free.all(rest, h, n, m, k, d, K1.p2.snd(St.In(t2, j), Oj.Homed(rest, t2), u))}
    case Con{Nt.Home.rt{}, +rest}:
      Tuple{{==}, free.all(rest, h, n, m, k, d, u)}

def quiet.stays(+n: Op.Seed, +h: Op.Ops(), +m: Mv.Move, +s: Nt.Side, +k: List<&2, Word(8n)>, +o: Ob.Obj, +has: {Of(Eg.Entry.out(Ag.Entry.at(Op.run(h, n), k), s)) == Some{o} : G.Obj()}, +d: St.Out(Ag.Marked(m, Op.run(h, n)), k), +a: St.Out(Ag.Again(m, Op.run(h, n)), k)) ->
  K1.P2({Of(Eg.Entry.out(Ag.Entry.at(Mv.Move.run(m, Op.run(h, n)), k), s)) == Some{o} : G.Obj()}, La.Free(Ob.Obj.homes(o, Nil{}), Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n)))):
  +t2 = Ag.Entry.at(Op.run(h, n), k)
  -t1 = Ag.Entry.at(Mv.Move.run(m, Op.run(h, n)), k)
  Tuple{(%Equal.sym(Maybe<&2, Eg.Entry>, t1, t2, (%En.drop.out(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n)), k, Pk.dropped.out(Eg.Engine.is_wide(Op.run(h, n)), Ag.Marked(m, Op.run(h, n)), Eg.Ifaces.changed(Ag.Redone(m, Op.run(h, n))), Eg.Engine.entries(Op.run(h, n)), k, d)) : {t1 == _ : Maybe<&2, Eg.Entry>}; Hi.entry.stays(m, Op.run(h, n), k, a))) : {Of(Eg.Entry.out(_, s)) == Some{o} : G.Obj()}; has : {Of(Eg.Entry.out(t1, s)) == Some{o} : G.Obj()}),
    free.all(Ob.Obj.homes(o, Nil{}), h, n, m, k, d, homed.of(Eg.Entry.out(t2, s), Hi.Made(Op.run(h, n), s, k), Eg.Entry.names(t2), Oj.objects.ok(h, n, k, s), o, has))}

def La.a_quiet_def_stays(n, h, m, i, o, has, quiet):
  match i:
    case Nt.Home.def{+s, +k}:
      +r = quiet.of(m, Op.run(h, n), k, quiet)
      quiet.stays(n, h, m, s, k, o, has, K1.p2.fst(St.Out(Ag.Marked(m, Op.run(h, n)), k), St.Out(Ag.Again(m, Op.run(h, n)), k), r), K1.p2.snd(St.Out(Ag.Marked(m, Op.run(h, n)), k), St.Out(Ag.Again(m, Op.run(h, n)), k), r))
    case Nt.Home.rt{}:
      no.obj(K1.P2({None{} == Some{o} : G.Obj()}, La.Free(Ob.Obj.homes(o, Nil{}), Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n)))), o, has)
