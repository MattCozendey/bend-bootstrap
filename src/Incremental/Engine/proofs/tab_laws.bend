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
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../core.bend as Co
import ./sets.bend as St
import ./users.bend as Us
import ./moves.bend as Mv
import ./entries.bend as En
import ./ifaces.bend as If
import ./again.bend as Ag
import ./picks.bend as Pk
import ./ops.bend as Op
import ./laws.bend as La
import ./tab_history.bend as Hi
import ./tab_objects.bend as Oj
import ./tab_fresh.bend as Fr
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ./told.bend as Tt
import ./owed.bend as Ow
import ../../../Compiler/shared.bend as Cfg

# Defs and the start
# ------------------

def La.the_defs(lim, R, TO, TL, mk, hom, emp, n, h, ds, same, k):
  Fr.def.same(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, ds, same, k)

def start.of(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> TL, +f: Nat, +h: Op.Ops(TO, TL), +n: Op.Seed<R>, +ds: List<&2, Bk.Def>, +e: Op.Same(TO, TL, ds, h)) -> {str(Co.Engine.runtime(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Bd.Start.funs(Fr.Held(R, TO, TL, f, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))) == La.Start(~lim, ~R, ~TO, ~str, Op.Seed.runtime(R, n), f, ds) : R}:
  %Fr.start.same(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, f, h, n, ds, e) : {str(Co.Engine.runtime(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Bd.Start.funs(Fr.Held(R, TO, TL, f, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))) == str(Op.Seed.runtime(R, n), _) : R}
  %Fr.runtime.ok(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n) : {str(Co.Engine.runtime(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Bd.Start.funs(Fr.Held(R, TO, TL, f, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))) == str(_, Bd.Start.funs(Fr.Held(R, TO, TL, f, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))) : R}
  {==}

def La.the_start(lim, R, TO, TL, mk, hom, str, emp, n, h, ds, same):
  %Equal.sym(Bd.Known, Co.Engine.known(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Fr.Held(R, TO, TL, Op.Seed.fuel(R, n), Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Fr.held.ok(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)) :
    {str(Co.Engine.runtime(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Bd.Start.funs(_)) == La.Start(~lim, ~R, ~TO, ~str, Op.Seed.runtime(R, n), Op.Seed.fuel(R, n), ds) : R}
  start.of(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~str, ~emp, Op.Seed.fuel(R, n), h, n, ds, same)

def La.the_plain_start(lim, R, TO, TL, mk, hom, str, emp, n, h, ds, same):
  %Equal.sym(Bd.Known, Bd.Known.plain(Co.Engine.known(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Fr.Held(R, TO, TL, 0n, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Fr.plain.eta(Co.Engine.known(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))) :
    {str(Co.Engine.runtime(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Bd.Start.funs(_)) == La.Start(~lim, ~R, ~TO, ~str, Op.Seed.runtime(R, n), 0n, ds) : R}
  start.of(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~str, ~emp, 0n, h, n, ds, same)

# Objects
# -------

# the object of what is made
def Of(-TO: Data, m: Maybe<&2, Wk.Out<TO>>) -> Maybe<&2, TO>:
  Maybe.map(&2, Wk.Out<TO>, TO, o => Wk.Out.obj(TO, o), m)

def got.of(-TO: Data, -S: Data, m: Maybe<&2, Wk.Out<TO>>, -st: S) -> {La.Got.obj(TO, S, Wk.Got{m, st}) == Of(TO, m) : Maybe<&2, TO>}:
  match m:
    case Some{Wk.Out{_, _, _}}:
      {==}
    case None{}:
      {==}

def make.of(~R: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, m: Maybe<&2, Wk.Out<TO>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Co.Engine<R, TO, TL>) -> {La.Got.obj(TO, Co.Engine<R, TO, TL>, Co.Engine.make(~R, ~TO, ~TL, ~hom, m, s, k, st)) == Of(TO, m) : Maybe<&2, TO>}:
  match m:
    case Some{+o}:
      got.of(TO, Co.Engine<R, TO, TL>, Some{o}, Co.Engine.keep(~R, ~TO, ~TL, ~hom, o, s, k, st))
    case None{}:
      {==}

# an object that is there is the one that would be made
def look.of(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, x: Maybe<&2, Wk.Out<TO>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Co.Engine<R, TO, TL>, -ks: List<&2, List<&2, Word(8n)>>, r: Oj.Right(~TO, ~hom, x, Hi.Made(~lim, ~R, ~TO, ~TL, ~mk, st, s, k), ks)) -> {La.Got.obj(TO, Co.Engine<R, TO, TL>, Co.Engine.look(~lim, ~R, ~TO, ~TL, ~mk, ~hom, x, s, k, st)) == Of(TO, Hi.Made(~lim, ~R, ~TO, ~TL, ~mk, st, s, k)) : Maybe<&2, TO>}:
  match x:
    case Some{+o}:
      (e, _) = r
      %e : {La.Got.obj(TO, Co.Engine<R, TO, TL>, Wk.Got{Some{o}, st}) == Of(TO, _) : Maybe<&2, TO>}
      got.of(TO, Co.Engine<R, TO, TL>, Some{o}, st)
    case None{}:
      make.of(~R, ~TO, ~TL, ~hom, Hi.Made(~lim, ~R, ~TO, ~TL, ~mk, st, s, k), s, k, st)

def made.fresh(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> TL, +n: Op.Seed<R>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, +e: Op.Same(TO, TL, ds, h), +s: Nt.Side, +k: List<&2, Word(8n)>) ->
  {Hi.Made(~lim, ~R, ~TO, ~TL, ~mk, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), s, k) == Wk.Known.made(~lim, ~TO, ~mk, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(~lim, Op.Seed.fuel(R, n), ds), s) : Maybe<&2, Wk.Out<TO>>}:
  %Equal.sym(Bd.Known, Co.Engine.known(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Fr.Held(R, TO, TL, Op.Seed.fuel(R, n), Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Fr.held.ok(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)) :
    {Wk.Known.made(~lim, ~TO, ~mk, Ag.Def.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), _, s) == Wk.Known.made(~lim, ~TO, ~mk, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(~lim, Op.Seed.fuel(R, n), ds), s) : Maybe<&2, Wk.Out<TO>>}
  Fr.made.same(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, Op.Seed.fuel(R, n), s, k, h, n, ds, e)

def La.an_object(lim, R, TO, TL, mk, hom, emp, n, h, ds, same, i):
  match i:
    case Nt.Home.def{+s, +k}:
      Equal.trans(Maybe<&2, TO>, La.Got.obj(TO, Co.Engine<R, TO, TL>, Co.Engine.made(~lim, ~R, ~TO, ~TL, ~mk, ~hom, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), s, k)), Of(TO, Hi.Made(~lim, ~R, ~TO, ~TL, ~mk, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), s, k)), La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(R, n), ds, Nt.Home.def{s, k}),
        look.of(~lim, ~R, ~TO, ~TL, ~mk, ~hom, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s), s, k, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), Co.Entry.names(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), Oj.objects.ok(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k, s)),
        (%made.fresh(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, ds, same, s, k) : {Of(TO, Hi.Made(~lim, ~R, ~TO, ~TL, ~mk, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), s, k)) == La.Got.obj(TO, Bd.Book, Wk.Got{_, Op.Fresh.book(~lim, Op.Seed.fuel(R, n), ds)}) : Maybe<&2, TO>};
          Equal.sym(Maybe<&2, TO>, La.Got.obj(TO, Bd.Book, Wk.Got{Hi.Made(~lim, ~R, ~TO, ~TL, ~mk, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), s, k), Op.Fresh.book(~lim, Op.Seed.fuel(R, n), ds)}), Of(TO, Hi.Made(~lim, ~R, ~TO, ~TL, ~mk, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), s, k)), got.of(TO, Bd.Book, Hi.Made(~lim, ~R, ~TO, ~TL, ~mk, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), s, k), Op.Fresh.book(~lim, Op.Seed.fuel(R, n), ds))) :
            {Of(TO, Hi.Made(~lim, ~R, ~TO, ~TL, ~mk, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), s, k)) == La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(R, n), ds, Nt.Home.def{s, k}) : Maybe<&2, TO>}))
    case Nt.Home.rt{}:
      {==}

def plain.fresh(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> TL, +n: Op.Seed<R>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, +e: Op.Same(TO, TL, ds, h), +s: Nt.Side, +k: List<&2, Word(8n)>) ->
  {Wk.Known.made(~lim, ~TO, ~mk, Ag.Def.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Bd.Known.plain(Co.Engine.known(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), s) == Wk.Known.made(~lim, ~TO, ~mk, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(~lim, 0n, ds), s) : Maybe<&2, Wk.Out<TO>>}:
  %Equal.sym(Bd.Known, Bd.Known.plain(Co.Engine.known(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Fr.Held(R, TO, TL, 0n, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Fr.plain.eta(Co.Engine.known(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))) :
    {Wk.Known.made(~lim, ~TO, ~mk, Ag.Def.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), _, s) == Wk.Known.made(~lim, ~TO, ~mk, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(~lim, 0n, ds), s) : Maybe<&2, Wk.Out<TO>>}
  Fr.made.same(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, 0n, s, k, h, n, ds, e)

def La.a_plain_object(lim, R, TO, TL, mk, hom, emp, n, h, ds, same, i):
  match i:
    case Nt.Home.def{+s, +k}:
      %plain.fresh(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, ds, same, s, k) : {La.Got.obj(TO, Bd.Book, Wk.Got{Wk.Known.made(~lim, ~TO, ~mk, Ag.Def.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Bd.Known.plain(Co.Engine.known(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), s), La.Bare(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))}) == La.Got.obj(TO, Bd.Book, Wk.Got{_, Op.Fresh.book(~lim, 0n, ds)}) : Maybe<&2, TO>}
      Equal.trans(Maybe<&2, TO>, La.Got.obj(TO, Bd.Book, Wk.Got{Wk.Known.made(~lim, ~TO, ~mk, Ag.Def.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Bd.Known.plain(Co.Engine.known(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), s), La.Bare(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))}), Of(TO, Wk.Known.made(~lim, ~TO, ~mk, Ag.Def.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Bd.Known.plain(Co.Engine.known(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), s)),
        La.Got.obj(TO, Bd.Book, Wk.Got{Wk.Known.made(~lim, ~TO, ~mk, Ag.Def.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Bd.Known.plain(Co.Engine.known(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), s), Op.Fresh.book(~lim, 0n, ds)}),
        got.of(TO, Bd.Book, Wk.Known.made(~lim, ~TO, ~mk, Ag.Def.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Bd.Known.plain(Co.Engine.known(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), s), La.Bare(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))),
        Equal.sym(Maybe<&2, TO>, La.Got.obj(TO, Bd.Book, Wk.Got{Wk.Known.made(~lim, ~TO, ~mk, Ag.Def.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Bd.Known.plain(Co.Engine.known(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), s), Op.Fresh.book(~lim, 0n, ds)}), Of(TO, Wk.Known.made(~lim, ~TO, ~mk, Ag.Def.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Bd.Known.plain(Co.Engine.known(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), s)),
          got.of(TO, Bd.Book, Wk.Known.made(~lim, ~TO, ~mk, Ag.Def.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Bd.Known.plain(Co.Engine.known(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), s), Op.Fresh.book(~lim, 0n, ds))))
    case Nt.Home.rt{}:
      {==}

# Users
# -----

def uses.all(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> TL, hs: List<&2, Nt.Home>, +h: Op.Ops(TO, TL), +n: Op.Seed<R>, +k: List<&2, Word(8n)>, +d: Ow.All.defs(hs), +u: Oj.Homed(hs, Co.Entry.names(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)))) -> Tt.Uses(hs, k, Co.Engine.users(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{+s, +j}, +rest}:
      Tuple{Hi.users.ok(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k, j, K.p2.fst(St.In(Co.Entry.names(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), j), Oj.Homed(rest, Co.Entry.names(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k))), u)),
        uses.all(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, rest, h, n, k, d, K.p2.snd(St.In(Co.Entry.names(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), j), Oj.Homed(rest, Co.Entry.names(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k))), u))}
    case Con{Nt.Home.rt{}, +rest}:
      K.ff(Tt.Uses(Con{Nt.Home.rt{}, rest}, k, Co.Engine.users(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), d)

def no.obj(-TO: Data, -T: Type, -o: TO, e: {None{} == Some{o} : Maybe<&2, TO>}) -> T:
  Empty.absurd(T, (%e : (m => Bool.pick(Type, Maybe.is_some(&2, TO, m), Empty, Unit))(_); Unit{} : Empty))

def the.obj(-TO: Data, +a: TO, +o: TO, e: {Some{a} == Some{o} : Maybe<&2, TO>}) -> {a == o : TO}:
  Equal.cong(Maybe<&2, TO>, TO, m => Maybe.default(&2, TO, m, a), Some{a}, Some{o}, e)

# the homes that an object of k names have names that k uses
def homed.of(~TO: Data, ~hom: TO -> List<&2, Nt.Home>, x: Maybe<&2, Wk.Out<TO>>, -m: Maybe<&2, Wk.Out<TO>>, +ks: List<&2, List<&2, Word(8n)>>, r: Oj.Right(~TO, ~hom, x, m, ks), +o: TO, e: {Of(TO, x) == Some{o} : Maybe<&2, TO>}) -> Oj.Homed(hom(o), ks):
  match x:
    case Some{+a}:
      (_, +u) = r
      %the.obj(TO, Wk.Out.obj(TO, a), o, e) : Oj.Homed(hom(_), ks)
      K.p2.snd(St.Sub(Wk.Out.names(TO, a), ks), Oj.Homed(hom(Wk.Out.obj(TO, a)), ks), u)
    case None{}:
      no.obj(TO, Oj.Homed(hom(o), ks), o, e)

def La.the_users(lim, R, TO, TL, mk, hom, emp, hdefs, n, h, i, o, has):
  match i:
    case Nt.Home.def{+s, +k}:
      uses.all(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, hom(o), h, n, k, hdefs(o), homed.of(~TO, ~hom, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s), Hi.Made(~lim, ~R, ~TO, ~TL, ~mk, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), s, k), Co.Entry.names(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), Oj.objects.ok(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k, s), o, has))
    case Nt.Home.rt{}:
      no.obj(TO, Tt.Uses(hom(o), Nil{}, Co.Engine.users(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), o, has)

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

def kept.out(~R: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Co.Engine<R, TO, TL>) -> {Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, Co.Engine.keep(~R, ~TO, ~TL, ~hom, o, s, k, st), k), s) == Some{o} : Maybe<&2, Wk.Out<TO>>}:
  %Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(R, TO, TL, Co.Engine.keep(~R, ~TO, ~TL, ~hom, o, s, k, st), k), Some{Hi.Kept(~R, ~TO, ~TL, ~hom, o, s, k, st)}, Hi.kept.here(~R, ~TO, ~TL, ~hom, o, s, k, st)) : {Co.Entry.out(TO, _, s) == Some{o} : Maybe<&2, Wk.Out<TO>>}
  with.here(TO, Maybe.default(&2, Co.Entry<TO>, Ag.Entry.at(R, TO, TL, st, k), Co.Entry.empty(TO, Nil{})), s, o, Co.Picked.names(Hi.New(~R, ~TO, ~TL, ~hom, o, k, st)))

def kept.make(~R: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, m: Maybe<&2, Wk.Out<TO>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Co.Engine<R, TO, TL>, e: {Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, st, k), s) == None{} : Maybe<&2, Wk.Out<TO>>}) ->
  {Of(TO, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, Op.Got.state(R, TO, TL, Co.Engine.make(~R, ~TO, ~TL, ~hom, m, s, k, st)), k), s)) == Of(TO, m) : Maybe<&2, TO>}:
  match m:
    case Some{+o}:
      %Equal.sym(Maybe<&2, Wk.Out<TO>>, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, Co.Engine.keep(~R, ~TO, ~TL, ~hom, o, s, k, st), k), s), Some{o}, kept.out(~R, ~TO, ~TL, ~hom, o, s, k, st)) : {Of(TO, _) == Of(TO, Some{o}) : Maybe<&2, TO>}
      {==}
    case None{}:
      %Equal.sym(Maybe<&2, Wk.Out<TO>>, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, st, k), s), None{}, e) : {Of(TO, _) == None{} : Maybe<&2, TO>}
      {==}

def kept.look(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, x: Maybe<&2, Wk.Out<TO>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Co.Engine<R, TO, TL>, +e: {Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, st, k), s) == x : Maybe<&2, Wk.Out<TO>>}) ->
  {Of(TO, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, Op.Got.state(R, TO, TL, Co.Engine.look(~lim, ~R, ~TO, ~TL, ~mk, ~hom, x, s, k, st)), k), s)) == La.Got.obj(TO, Co.Engine<R, TO, TL>, Co.Engine.look(~lim, ~R, ~TO, ~TL, ~mk, ~hom, x, s, k, st)) : Maybe<&2, TO>}:
  match x:
    case Some{+o}:
      %Equal.sym(Maybe<&2, Wk.Out<TO>>, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, st, k), s), Some{o}, e) : {Of(TO, _) == La.Got.obj(TO, Co.Engine<R, TO, TL>, Wk.Got{Some{o}, st}) : Maybe<&2, TO>}
      Equal.sym(Maybe<&2, TO>, La.Got.obj(TO, Co.Engine<R, TO, TL>, Wk.Got{Some{o}, st}), Of(TO, Some{o}), got.of(TO, Co.Engine<R, TO, TL>, Some{o}, st))
    case None{}:
      Equal.trans(Maybe<&2, TO>, Of(TO, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, Op.Got.state(R, TO, TL, Co.Engine.make(~R, ~TO, ~TL, ~hom, Hi.Made(~lim, ~R, ~TO, ~TL, ~mk, st, s, k), s, k, st)), k), s)), Of(TO, Hi.Made(~lim, ~R, ~TO, ~TL, ~mk, st, s, k)), La.Got.obj(TO, Co.Engine<R, TO, TL>, Co.Engine.make(~R, ~TO, ~TL, ~hom, Hi.Made(~lim, ~R, ~TO, ~TL, ~mk, st, s, k), s, k, st)),
        kept.make(~R, ~TO, ~TL, ~hom, Hi.Made(~lim, ~R, ~TO, ~TL, ~mk, st, s, k), s, k, st, e),
        Equal.sym(Maybe<&2, TO>, La.Got.obj(TO, Co.Engine<R, TO, TL>, Co.Engine.make(~R, ~TO, ~TL, ~hom, Hi.Made(~lim, ~R, ~TO, ~TL, ~mk, st, s, k), s, k, st)), Of(TO, Hi.Made(~lim, ~R, ~TO, ~TL, ~mk, st, s, k)), make.of(~R, ~TO, ~TL, ~hom, Hi.Made(~lim, ~R, ~TO, ~TL, ~mk, st, s, k), s, k, st)))

def La.an_object_is_kept(lim, R, TO, TL, mk, hom, emp, n, h, s, k):
  kept.look(~lim, ~R, ~TO, ~TL, ~mk, ~hom, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s), s, k, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), {==})

# a new object for one side leaves those of the others
def with.other(-TO: Data, s: Nt.Side, r: Nt.Side, e: Maybe<&2, Co.Entry<TO>>, -a: Wk.Out<TO>, -ks: List<&2, List<&2, Word(8n)>>, -o: TO, f: {Co.Entry.out(TO, e, s) == None{} : Maybe<&2, Wk.Out<TO>>}, h: {Of(TO, Co.Entry.out(TO, e, r)) == Some{o} : Maybe<&2, TO>}) ->
  {Of(TO, Co.Entry.out(TO, Some{Co.Entry.with(TO, Maybe.default(&2, Co.Entry<TO>, e, Co.Entry.empty(TO, Nil{})), s, a, ks)}, r)) == Some{o} : Maybe<&2, TO>}:
  match s r e:
    case _ _ None{}:
      no.obj(TO, {Of(TO, Co.Entry.out(TO, Some{Co.Entry.with(TO, Co.Entry.empty(TO, Nil{}), s, a, ks)}, r)) == Some{o} : Maybe<&2, TO>}, o, h)
    case Nt.Side.call{} Nt.Side.call{} Some{Co.Entry{_, _, _, _}}:
      no.obj(TO, {Some{Wk.Out.obj(TO, a)} == Some{o} : Maybe<&2, TO>}, o, (%f : {Of(TO, _) == Some{o} : Maybe<&2, TO>}; h : {None{} == Some{o} : Maybe<&2, TO>}))
    case Nt.Side.call{} Nt.Side.value{} Some{Co.Entry{_, _, _, _}}:
      h
    case Nt.Side.call{} Nt.Side.tree{} Some{Co.Entry{_, _, _, _}}:
      h
    case Nt.Side.value{} Nt.Side.call{} Some{Co.Entry{_, _, _, _}}:
      h
    case Nt.Side.value{} Nt.Side.value{} Some{Co.Entry{_, _, _, _}}:
      no.obj(TO, {Some{Wk.Out.obj(TO, a)} == Some{o} : Maybe<&2, TO>}, o, (%f : {Of(TO, _) == Some{o} : Maybe<&2, TO>}; h : {None{} == Some{o} : Maybe<&2, TO>}))
    case Nt.Side.value{} Nt.Side.tree{} Some{Co.Entry{_, _, _, _}}:
      h
    case Nt.Side.tree{} Nt.Side.call{} Some{Co.Entry{_, _, _, _}}:
      h
    case Nt.Side.tree{} Nt.Side.value{} Some{Co.Entry{_, _, _, _}}:
      h
    case Nt.Side.tree{} Nt.Side.tree{} Some{Co.Entry{_, _, _, _}}:
      no.obj(TO, {Some{Wk.Out.obj(TO, a)} == Some{o} : Maybe<&2, TO>}, o, (%f : {Of(TO, _) == Some{o} : Maybe<&2, TO>}; h : {None{} == Some{o} : Maybe<&2, TO>}))

def stays.keep(~R: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, b: Bool, +a: Wk.Out<TO>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Co.Engine<R, TO, TL>, +r: Nt.Side, +j: List<&2, Word(8n)>, -o: TO, +q: {Sd.Name.is_eq(k, j) == b : Bool}, f: {Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, st, k), s) == None{} : Maybe<&2, Wk.Out<TO>>}, h: {Of(TO, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, st, j), r)) == Some{o} : Maybe<&2, TO>}) ->
  {Of(TO, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, Co.Engine.keep(~R, ~TO, ~TL, ~hom, a, s, k, st), j), r)) == Some{o} : Maybe<&2, TO>}:
  match b:
    case True{}:
      %Np.name.eq(k, j, q) : {Of(TO, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, Co.Engine.keep(~R, ~TO, ~TL, ~hom, a, s, k, st), _), r)) == Some{o} : Maybe<&2, TO>}
      %Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(R, TO, TL, Co.Engine.keep(~R, ~TO, ~TL, ~hom, a, s, k, st), k), Some{Hi.Kept(~R, ~TO, ~TL, ~hom, a, s, k, st)}, Hi.kept.here(~R, ~TO, ~TL, ~hom, a, s, k, st)) : {Of(TO, Co.Entry.out(TO, _, r)) == Some{o} : Maybe<&2, TO>}
      with.other(TO, s, r, Ag.Entry.at(R, TO, TL, st, k), a, Co.Picked.names(Hi.New(~R, ~TO, ~TL, ~hom, a, k, st)), o, f, (%Equal.sym(List<&2, Word(8n)>, k, j, Np.name.eq(k, j, q)) : {Of(TO, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, st, _), r)) == Some{o} : Maybe<&2, TO>}; h : {Of(TO, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, st, k), r)) == Some{o} : Maybe<&2, TO>}))
    case False{}:
      %Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(R, TO, TL, Co.Engine.keep(~R, ~TO, ~TL, ~hom, a, s, k, st), j), Ag.Entry.at(R, TO, TL, st, j), Hi.kept.other(~R, ~TO, ~TL, ~hom, a, s, k, st, j, q)) : {Of(TO, Co.Entry.out(TO, _, r)) == Some{o} : Maybe<&2, TO>}
      h

def La.an_object_stays(lim, R, TO, TL, mk, hom, emp, n, h, s, k, i, o, has):
  match i:
    case Nt.Home.def{+r, +j}:
      +e = {has : {Of(TO, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), j), r)) == Some{o} : Maybe<&2, TO>}}
      Hi.made.case(~lim, ~R, ~TO, ~TL, ~mk, ~hom, st => {Of(TO, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, st, j), r)) == Some{o} : Maybe<&2, TO>}, s, k, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), e, +a => _ => f => stays.keep(~R, ~TO, ~TL, ~hom, Sd.Name.is_eq(k, j), a, s, k, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), r, j, o, {==}, f, e))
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
      K.ft(K.P2({True{} == False{} : Bool}, {Co.Picked.has(Co.Picked{ks, t}, k) == False{} : Bool}), (%Np.get.same(Unit, j, Some{Unit{}}, t) : {Maybe.is_some(&2, Unit, _) == False{} : Bool}; (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, f)) : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, _, Nm.Trie.set(Unit, j, Some{Unit{}}, t))) == False{} : Bool}; q : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, j, Nm.Trie.set(Unit, j, Some{Unit{}}, t))) == False{} : Bool}) : {True{} == False{} : Bool}))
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
def quiet.of(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~TL: Data, +m: Mv.Move, +st: Co.Engine<R, TO, TL>, +k: List<&2, Word(8n)>, q: {Co.Picked.has(Co.Last.changes(TO, TL, Co.Engine.last(R, TO, TL, Mv.Move.run(~lim, ~R, ~TO, ~TL, m, st))), k) == False{} : Bool}) -> K.P2(St.Out(Ag.Marked(~lim, ~R, ~TO, ~TL, m, st), k), St.Out(Ag.Again(R, TO, TL, m, st), k)):
  +r = changed.no(TO, TL, Ag.Marked(~lim, ~R, ~TO, ~TL, m, st), Co.Last.changed(TO, TL, Ag.Again(R, TO, TL, m, st), Co.Engine.last(R, TO, TL, st)), k, q)
  Tuple{K.p2.fst(St.Out(Ag.Marked(~lim, ~R, ~TO, ~TL, m, st), k), {Co.Picked.has(Co.Last.changes(TO, TL, Co.Last.changed(TO, TL, Ag.Again(R, TO, TL, m, st), Co.Engine.last(R, TO, TL, st))), k) == False{} : Bool}, r),
    K.p2.fst(St.Out(Ag.Again(R, TO, TL, m, st), k), {Co.Picked.has(Co.Last.changes(TO, TL, Co.Engine.last(R, TO, TL, st)), k) == False{} : Bool}, changed.no(TO, TL, Ag.Again(R, TO, TL, m, st), Co.Engine.last(R, TO, TL, st), k, K.p2.snd(St.Out(Ag.Marked(~lim, ~R, ~TO, ~TL, m, st), k), {Co.Picked.has(Co.Last.changes(TO, TL, Co.Last.changed(TO, TL, Ag.Again(R, TO, TL, m, st), Co.Engine.last(R, TO, TL, st))), k) == False{} : Bool}, r)))}

# so its entry is the same
def entry.same(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~TL: Data, +m: Mv.Move, +st: Co.Engine<R, TO, TL>, +k: List<&2, Word(8n)>, +d: St.Out(Ag.Marked(~lim, ~R, ~TO, ~TL, m, st), k), +a: St.Out(Ag.Again(R, TO, TL, m, st), k)) -> {Ag.Entry.at(R, TO, TL, Mv.Move.run(~lim, ~R, ~TO, ~TL, m, st), k) == Ag.Entry.at(R, TO, TL, st, k) : Maybe<&2, Co.Entry<TO>>}:
  Equal.trans(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(R, TO, TL, Mv.Move.run(~lim, ~R, ~TO, ~TL, m, st), k), Nm.Trie.get(Co.Entry<TO>, k, Co.Entries.drop(TO, Ag.Dropped(~lim, ~R, ~TO, ~TL, m, st), Co.Engine.entries(R, TO, TL, st))), Ag.Entry.at(R, TO, TL, st, k), Hi.entry.stays(~lim, ~R, ~TO, ~TL, m, st, k, a),
    En.drop.out(TO, Ag.Dropped(~lim, ~R, ~TO, ~TL, m, st), Co.Engine.entries(R, TO, TL, st), k, Pk.dropped.out(TO, Co.Engine.is_wide(R, TO, TL, st), Ag.Marked(~lim, ~R, ~TO, ~TL, m, st), Co.Ifaces.changed(Ag.Redone(~lim, ~R, ~TO, ~TL, m, st)), Co.Engine.entries(R, TO, TL, st), k, d)))

# a name without a def has no Iface, and only such a one
def iface.none(~lim: Cfg.Limits, d: Maybe<&2, Bk.Def>, +fd: Bool, +f: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>, e: {Co.Iface.of(~lim, d, fd, f, t) == None{} : Maybe<&2, Bd.Iface>}) -> {Bool.not(Maybe.is_some(&2, Bk.Def, d)) == True{} : Bool}:
  match d:
    case Some{+d0}:
      Empty.absurd({False{} == True{} : Bool}, (%Equal.sym(Maybe<&2, Bd.Iface>, Some{Bd.Def.iface(~lim, fd, f, t, d0)}, None{}, e) : (m => Bool.pick(Type, Maybe.is_some(&2, Bd.Iface, m), Empty, Unit))(_); Unit{} : Empty))
    case None{}:
      {==}

def none.iface(~lim: Cfg.Limits, d: Maybe<&2, Bk.Def>, -fd: Bool, -f: Nm.Trie<Nv.Sig>, -t: Nm.Trie<Bk.Def>, e: {Bool.not(Maybe.is_some(&2, Bk.Def, d)) == True{} : Bool}) -> {Co.Iface.of(~lim, d, fd, f, t) == None{} : Maybe<&2, Bd.Iface>}:
  match d:
    case Some{+d0}:
      K.ff({Co.Iface.of(~lim, Some{d0}, fd, f, t) == None{} : Maybe<&2, Bd.Iface>}, e)
    case None{}:
      {==}

# a name that k uses, and that had no def, has none when the objects of k stay: a def that
# comes changes the Iface of its name
def free.stays(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> TL, +h: Op.Ops(TO, TL), +n: Op.Seed<R>, +m: Mv.Move, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +d: St.Out(Ag.Marked(~lim, ~R, ~TO, ~TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), +u: St.In(Co.Entry.names(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), j),
  e: {Bool.not(Maybe.is_some(&2, Bk.Def, Ag.Def.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), j))) == True{} : Bool}) -> {Bool.not(Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, j, Mv.Move.defs(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))))) == True{} : Bool}:
  iface.none(~lim, Nm.Trie.get(Bk.Def, j, Mv.Move.defs(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Ag.Fd(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.sigs(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.defs(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), (%Oj.ifs.ok(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, Con{Op.Op.move{m}, h}, n, j) : {_ == None{} : Maybe<&2, Bd.Iface>};
      Equal.trans(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, j, Co.Ifaces.trie(Ag.Redone(~lim, ~R, ~TO, ~TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), Nm.Trie.get(Bd.Iface, j, Ag.Ifs(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), None{},
        If.redo.changed(~lim, Ag.Again(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.defs(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.defs(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Ag.Fd(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Ag.Same(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.sigs(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Diff.sigs(Ag.Found(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Co.Ifaces{Ag.Ifs(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Nil{}}, j, Ag.not.in(Co.Names.has(Co.Ifaces.changed(Ag.Redone(~lim, ~R, ~TO, ~TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), j), Co.Names.has(Ag.Marked(~lim, ~R, ~TO, ~TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), x => Us.all.here(Co.Ifaces.changed(Ag.Redone(~lim, ~R, ~TO, ~TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Co.Engine.users(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Picked.empty(), j, k, St.good.empty(), x, Hi.users.ok(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k, j, u)), d)),
        Equal.trans(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, j, Ag.Ifs(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Co.Iface.of(~lim, Ag.Def.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), j), Bd.Known.found(Co.Engine.known(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Ag.Sigs(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.defs(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), None{}, Oj.ifs.ok(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, j),
          none.iface(~lim, Ag.Def.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), j), Bd.Known.found(Co.Engine.known(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Ag.Sigs(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.defs(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), e))) :
      {Co.Iface.of(~lim, Nm.Trie.get(Bk.Def, j, Mv.Move.defs(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Ag.Fd(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.sigs(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.defs(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == None{} : Maybe<&2, Bd.Iface>}))

def unless.not(b: Bool, -P: Data, p: {b == True{} : Bool} -> P) -> La.Unless(Bool.not(b), P):
  match b:
    case True{}:
      p({==})
    case False{}:
      Unit{}

def free.all(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> TL, hs: List<&2, Nt.Home>, +h: Op.Ops(TO, TL), +n: Op.Seed<R>, +m: Mv.Move, +k: List<&2, Word(8n)>, +d: St.Out(Ag.Marked(~lim, ~R, ~TO, ~TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), +u: Oj.Homed(hs, Co.Entry.names(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)))) -> La.Free(hs, Co.Engine.defs(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.defs(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{+s, +j}, +rest}:
      Tuple{unless.not(Be.Home.is_free(Nt.Home.def{s, j}, Co.Engine.defs(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), {Be.Home.is_free(Nt.Home.def{s, j}, Mv.Move.defs(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == True{} : Bool}, e => free.stays(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, m, k, j, d, K.p2.fst(St.In(Co.Entry.names(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), j), Oj.Homed(rest, Co.Entry.names(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k))), u), e)),
        free.all(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, rest, h, n, m, k, d, K.p2.snd(St.In(Co.Entry.names(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), j), Oj.Homed(rest, Co.Entry.names(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k))), u))}
    case Con{Nt.Home.rt{}, +rest}:
      Tuple{{==}, free.all(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, rest, h, n, m, k, d, u)}

def quiet.stays(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> TL, +n: Op.Seed<R>, +h: Op.Ops(TO, TL), +m: Mv.Move, +s: Nt.Side, +k: List<&2, Word(8n)>, +o: TO, +has: {Of(TO, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s)) == Some{o} : Maybe<&2, TO>}, +d: St.Out(Ag.Marked(~lim, ~R, ~TO, ~TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), +a: St.Out(Ag.Again(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k)) ->
  K.P2({Of(TO, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, Mv.Move.run(~lim, ~R, ~TO, ~TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), s)) == Some{o} : Maybe<&2, TO>}, La.Free(hom(o), Co.Engine.defs(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.defs(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))):
  Tuple{(%Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(R, TO, TL, Mv.Move.run(~lim, ~R, ~TO, ~TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), entry.same(~lim, ~R, ~TO, ~TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k, d, a)) : {Of(TO, Co.Entry.out(TO, _, s)) == Some{o} : Maybe<&2, TO>}; has : {Of(TO, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, Mv.Move.run(~lim, ~R, ~TO, ~TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), s)) == Some{o} : Maybe<&2, TO>}),
    free.all(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, hom(o), h, n, m, k, d, homed.of(~TO, ~hom, Co.Entry.out(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s), Hi.Made(~lim, ~R, ~TO, ~TL, ~mk, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), s, k), Co.Entry.names(TO, Ag.Entry.at(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), Oj.objects.ok(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k, s), o, has))}

def La.a_quiet_def_stays(lim, R, TO, TL, mk, hom, emp, n, h, m, i, o, has, quiet):
  match i:
    case Nt.Home.def{+s, +k}:
      +r = quiet.of(~lim, ~R, ~TO, ~TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k, quiet)
      quiet.stays(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, m, s, k, o, has, K.p2.fst(St.Out(Ag.Marked(~lim, ~R, ~TO, ~TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), St.Out(Ag.Again(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), r), K.p2.snd(St.Out(Ag.Marked(~lim, ~R, ~TO, ~TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), St.Out(Ag.Again(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), r))
    case Nt.Home.rt{}:
      no.obj(TO, K.P2({None{} == Some{o} : Maybe<&2, TO>}, La.Free(hom(o), Co.Engine.defs(R, TO, TL, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.defs(R, TO, TL, m, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), o, has)
