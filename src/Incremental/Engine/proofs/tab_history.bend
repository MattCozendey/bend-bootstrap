# The engine: signatures, names and users after any operations
# ============================================================
#
# Each fact is a def by recursion on the operations that led to a state (ops.bend).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Build/impl.bend as Bd
import ../../impl.bend as Inc
import ../impl.bend as Eg
import ./sets.bend as St
import ./users.bend as Us
import ./moves.bend as Mv
import ./ops.bend as Op
import ./entries.bend as En
import ./again.bend as Ag
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By

# what the engine st makes for the side s of the def k
def Made(+st: Eg.Engine, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Maybe<&2, Bui.Out>:
  Bui.Known.made(Ag.Def.at(st, k), Eg.Engine.known(st), s)

def made.case(-P: Eg.Engine -> Type, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine, p: P(st),
  q: @+o: Bui.Out -> {Made(st, s, k) == Some{o} : Maybe<&2, Bui.Out>} -> {Eg.Entry.out(Ag.Entry.at(st, k), s) == None{} : Maybe<&2, Bui.Out>} -> P(Eg.Engine.keep(o, s, k, st))) -> P(Op.Got.state(Eg.Engine.made(st, s, k))):
  {\{Some: _ => e2 => p; \{None: e2 => By.maybe.of(Bui.Out, Made(st, s, k), y => P(Op.Got.state(Eg.Engine.make(y, s, k, st))), f2 => p, +o2 => f2 => q(o2, f2, e2)); \{}}} : @x2: Maybe<&2, Bui.Out> -> @e2: {Eg.Entry.out(Ag.Entry.at(st, k), s) == x2 : Maybe<&2, Bui.Out>} -> P(Op.Got.state(Eg.Engine.look(x2, s, k, st)))}(Eg.Entry.out(Ag.Entry.at(st, k), s), {==})

# the names that the object o of the def j comes from, and the old ones when j has an object
# already
def From(+o: Bui.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> Eg.Picked:
  Eg.Picked.adds(Bui.Out.names(o), Eg.Picked.of(Eg.Entry.used(Ag.Entry.at(st, j))))

def Homes(+o: Bui.Out) -> List<&2, Nt.Home>:
  Ob.Obj.homes(Bui.Out.obj(o), Nil{})

# f: whether these are the names of the homes that o names
def New.if(f: Eg.Fit, +o: Bui.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> Eg.Picked:
  match f:
    case Eg.Fit.all{}:
      From(o, j, st)
    case Eg.Fit.own{}:
      Eg.Picked.add(j, From(o, j, st))
    case Eg.Fit.no{}:
      Eg.Homes.names(Homes(o), From(o, j, st))

def Fits(+o: Bui.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> Eg.Fit:
  Eg.Homes.fit(Homes(o), j, From(o, j, st), Eg.Fit.all{})

# the names that the def j uses once it has the object o
def New(+o: Bui.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> Eg.Picked:
  New.if(Fits(o, j, st), o, j, st)

def homes.good(hs: List<&2, Nt.Home>, +r: Eg.Picked, +g: St.Good(r)) -> St.Good(Eg.Homes.names(hs, r)):
  match hs:
    case Nil{}:
      g
    case Con{Nt.Home.def{_, +k}, +rest}:
      homes.good(rest, Eg.Picked.add(k, r), St.add.good(k, r, g))
    case Con{Nt.Home.rt{}, +rest}:
      homes.good(rest, r, g)

def from.good(+o: Bui.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> St.Good(From(o, j, st)):
  St.adds.good(Bui.Out.names(o), Eg.Picked.of(Eg.Entry.used(Ag.Entry.at(st, j))), St.of.good(Eg.Entry.used(Ag.Entry.at(st, j))))

def new.good(+o: Bui.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> St.Good(New(o, j, st)):
  {\{Eg.Fit.all: from.good(o, j, st); \{Eg.Fit.own: St.add.good(j, From(o, j, st), from.good(o, j, st)); \{Eg.Fit.no: homes.good(Homes(o), From(o, j, st), from.good(o, j, st)); \{}}}} : @f2: Eg.Fit -> St.Good(New.if(f2, o, j, st))}(Fits(o, j, st))

# the engine once it has the object o of the side s of j
def Wide(f: Eg.Fit) -> Bool:
  match f:
    case Eg.Fit.no{}:
      True{}
    case _:
      False{}

def keep.is(+o: Bui.Out, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> {Eg.Engine.keep(o, s, j, st) == Eg.Engine.keep.of(New(o, j, st), Wide(Fits(o, j, st)), o, s, j, st) : Eg.Engine}:
  {\{Eg.Fit.all: {==}; \{Eg.Fit.own: {==}; \{Eg.Fit.no: {==}; \{}}}} : @f2: Eg.Fit -> {Eg.Engine.keep.if(f2, From(o, j, st), Homes(o), o, s, j, st) == Eg.Engine.keep.of(New.if(f2, o, j, st), Wide(f2), o, s, j, st) : Eg.Engine}}(Fits(o, j, st))

# A request for an object changes the entries and the users alone, and what the engine tells of
# its work
def keep.rest(-P: Ob.Obj -> Nm.Trie<Bk.Def> -> Bd.Known -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> Data, +o: Bui.Out, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine, p: P(Eg.Engine.runtime(st), Eg.Engine.defs(st), Eg.Engine.known(st), Eg.Engine.lookers(st))) ->
  P(Eg.Engine.runtime(Eg.Engine.keep(o, s, j, st)), Eg.Engine.defs(Eg.Engine.keep(o, s, j, st)), Eg.Engine.known(Eg.Engine.keep(o, s, j, st)), Eg.Engine.lookers(Eg.Engine.keep(o, s, j, st))):
  %Equal.sym(Eg.Engine, Eg.Engine.keep(o, s, j, st), Eg.Engine.keep.of(New(o, j, st), Wide(Fits(o, j, st)), o, s, j, st), keep.is(o, s, j, st)) : P(Eg.Engine.runtime(_), Eg.Engine.defs(_), Eg.Engine.known(_), Eg.Engine.lookers(_))
  p

def keep.defs(+o: Bui.Out, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> {Eg.Engine.defs(Eg.Engine.keep(o, s, j, st)) == Eg.Engine.defs(st) : Nm.Trie<Bk.Def>}:
  keep.rest(rt => ds => kn => ws => {ds == Eg.Engine.defs(st) : Nm.Trie<Bk.Def>}, o, s, j, st, {==})

def made.rest(-P: Ob.Obj -> Nm.Trie<Bk.Def> -> Bd.Known -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> Data, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine, +p: P(Eg.Engine.runtime(st), Eg.Engine.defs(st), Eg.Engine.known(st), Eg.Engine.lookers(st))) ->
  P(Eg.Engine.runtime(Op.Got.state(Eg.Engine.made(st, s, k))), Eg.Engine.defs(Op.Got.state(Eg.Engine.made(st, s, k))), Eg.Engine.known(Op.Got.state(Eg.Engine.made(st, s, k))), Eg.Engine.lookers(Op.Got.state(Eg.Engine.made(st, s, k)))):
  made.case(x => P(Eg.Engine.runtime(x), Eg.Engine.defs(x), Eg.Engine.known(x), Eg.Engine.lookers(x)), s, k, st, p, +o => f => e => keep.rest(P, o, s, k, st, p))

# The end of a compile changes only the last program
def last.case(-P: Ob.Obj -> Nm.Trie<Bk.Def> -> Bd.Known -> Nm.Trie<Eg.Entry> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> Type, st: Eg.Engine, -pl: Bool, -la: Eg.Last,
  p: P(Eg.Engine.runtime(st), Eg.Engine.defs(st), Eg.Engine.known(st), Eg.Engine.entries(st), Eg.Engine.users(st), Eg.Engine.lookers(st))) ->
  P(Eg.Engine.runtime(Eg.Engine.linked(Eg.Engine.with(st, la), pl)), Eg.Engine.defs(Eg.Engine.linked(Eg.Engine.with(st, la), pl)), Eg.Engine.known(Eg.Engine.linked(Eg.Engine.with(st, la), pl)),
    Eg.Engine.entries(Eg.Engine.linked(Eg.Engine.with(st, la), pl)), Eg.Engine.users(Eg.Engine.linked(Eg.Engine.with(st, la), pl)), Eg.Engine.lookers(Eg.Engine.linked(Eg.Engine.with(st, la), pl))):
  match st:
    case Eg.Engine{_, _, _, _, _, _, _, _, _}:
      p

# Signatures
# ----------

# FACT: each signature is the one of its def
def sigs.ok(h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>) -> Ag.Sig.right(Op.run(h, n), k):
  match h:
    case Nil{}:
      {==}
    case Con{Op.Op.move{+m}, +rest}:
      Mv.move.sigs(m, Op.run(rest, n), k, sigs.ok(rest, n, k))
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = sigs.ok(rest, n, k)
      made.rest(rt => ds => kn => ws => {Nm.Trie.get(Nv.Sig, k, Bd.Known.sigs(kn)) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, ds)) : Maybe<&2, Nv.Sig>}, s, j, Op.run(rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      last.case(rt => ds => kn => es => us => ws => {Nm.Trie.get(Nv.Sig, k, Bd.Known.sigs(kn)) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, ds)) : Maybe<&2, Nv.Sig>}, Op.run(rest, n), pl, la, sigs.ok(rest, n, k))

# Names of defs
# -------------

def Named(d: Maybe<&2, Bk.Def>, -k: List<&2, Word(8n)>) -> Data:
  match d:
    case Some{d0}:
      {Bd.Def.name(d0) == k : List<&2, Word(8n)>}
    case None{}:
      Unit

def core.named(d: Bk.Def) -> Named(Some{Bd.Def.core(d)}, Bd.Def.name(d)):
  match d:
    case Bk.Def{_, _, _, _}:
      {==}

# a map stays right when a def gets in by its name
def set.named.if(b: Bool, +j: List<&2, Word(8n)>, +d: Maybe<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, x: Named(d, j), y: Named(Nm.Trie.get(Bk.Def, k, t), k)) -> Named(Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, d, t)), k):
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : Named(Nm.Trie.get(Bk.Def, _, Nm.Trie.set(Bk.Def, j, d, t)), _)
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Nm.Trie.set(Bk.Def, j, d, t)), d, Np.get.same(Bk.Def, j, d, t)) : Named(_, j)
      x
    case False{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, d, t)), Nm.Trie.get(Bk.Def, k, t), Np.get.other(Bk.Def, k, j, d, t, Np.name.sym(j, k, e))) : Named(_, k)
      y

def of.named(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Named(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), k):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      set.named.if(Sd.Name.is_eq(Bd.Def.name(d), k), Bd.Def.name(d), Some{Bd.Def.core(d)}, Bd.Defs.of(rest), k, {==}, core.named(d), of.named(rest, k))

def edit.named(es: List<&2, Inc.DefDelta>, +t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, y: Named(Nm.Trie.get(Bk.Def, k, t), k)) -> Named(Nm.Trie.get(Bk.Def, k, Eg.Defs.edit(es, t)), k):
  match es:
    case Nil{}:
      y
    case Con{Inc.DefDelta.upsert{+d}, +rest}:
      edit.named(rest, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t), k, set.named.if(Sd.Name.is_eq(Bd.Def.name(d), k), Bd.Def.name(d), Some{Bd.Def.core(d)}, t, k, {==}, core.named(d), y))
    case Con{Inc.DefDelta.remove{+j}, +rest}:
      edit.named(rest, Nm.Trie.set(Bk.Def, j, None{}, t), k, set.named.if(Sd.Name.is_eq(j, k), j, None{}, t, k, {==}, Unit{}, y))

# FACT: the def k has the name k
def named.ok(h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>) -> Named(Ag.Def.at(Op.run(h, n), k), k):
  match h:
    case Nil{}:
      Unit{}
    case Con{Op.Op.move{+m}, +rest}:
      match m:
        case Mv.Move.load{+ds2}:
          of.named(ds2, k)
        case Mv.Move.edit{+es2}:
          edit.named(es2, Eg.Engine.defs(Op.run(rest, n)), k, named.ok(rest, n, k))
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = named.ok(rest, n, k)
      made.rest(rt => ds => kn => ws => Named(Nm.Trie.get(Bk.Def, k, ds), k), s, j, Op.run(rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      last.case(rt => ds => kn => es => us => ws => Named(Nm.Trie.get(Bk.Def, k, ds), k), Op.run(rest, n), pl, la, named.ok(rest, n, k))

# Users
# -----

# the entries that a move leaves: a def that is done again uses its old names and
# those in its term now, any other one the same names as before
def Renewed(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  Eg.Picked.names(En.Renewed(Mv.Move.defs(m, st), k, Ag.Entry.at(st, k)))

def names.again(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, i: St.In(Ag.Again(m, st), k)) -> {Eg.Entry.names(Ag.Entry.at(Mv.Move.run(m, st), k)) == Renewed(m, st, k) : List<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Mv.Move.run(m, st), k), Eg.Entry.bare(Eg.Picked.names(En.Renewed(Mv.Move.defs(m, st), k, Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st)))))),
    En.renew.in(Ag.Again(m, st), Mv.Move.defs(m, st), Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st)), k, i, Ag.again.once(m, st))) : {Eg.Entry.names(_) == Renewed(m, st, k) : List<&2, List<&2, Word(8n)>>}
  %En.drop.names(Ag.Dropped(m, st), Eg.Engine.entries(st), k) :
    {Eg.Entry.names(Eg.Entry.bare(Eg.Picked.names(En.Renewed(Mv.Move.defs(m, st), k, Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st))))))) == Eg.Picked.names(Eg.Names.renewed(Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, st)), _)) : List<&2, List<&2, Word(8n)>>}
  En.bare.names(Eg.Picked.names(En.Renewed(Mv.Move.defs(m, st), k, Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st))))))

def entry.stays(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, o: St.Out(Ag.Again(m, st), k)) -> {Ag.Entry.at(Mv.Move.run(m, st), k) == Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st))) : Maybe<&2, Eg.Entry>}:
  En.renew.out(Ag.Again(m, st), Mv.Move.defs(m, st), Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st)), k, o)

def names.stay(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, o: St.Out(Ag.Again(m, st), k)) -> {Eg.Entry.names(Ag.Entry.at(Mv.Move.run(m, st), k)) == Eg.Entry.names(Ag.Entry.at(st, k)) : List<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Mv.Move.run(m, st), k), Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st))), entry.stays(m, st, k, o)) : {Eg.Entry.names(_) == Eg.Entry.names(Ag.Entry.at(st, k)) : List<&2, List<&2, Word(8n)>>}
  En.drop.names(Ag.Dropped(m, st), Eg.Engine.entries(st), k)

# the entry of j once it has the object o
def Kept(+o: Bui.Out, s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> Eg.Entry:
  Eg.Entry.with(Maybe.default(&2, Eg.Entry, Ag.Entry.at(st, j), Eg.Entry.empty(Nil{})), s, o, Eg.Picked.names(New(o, j, st)))

def kept.here(+o: Bui.Out, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> {Ag.Entry.at(Eg.Engine.keep(o, s, j, st), j) == Some{Kept(o, s, j, st)} : Maybe<&2, Eg.Entry>}:
  %Equal.sym(Eg.Engine, Eg.Engine.keep(o, s, j, st), Eg.Engine.keep.of(New(o, j, st), Wide(Fits(o, j, st)), o, s, j, st), keep.is(o, s, j, st)) : {Ag.Entry.at(_, j) == Some{Kept(o, s, j, st)} : Maybe<&2, Eg.Entry>}
  Np.get.same(Eg.Entry, j, Some{Kept(o, s, j, st)}, Eg.Engine.entries(st))

def kept.other(+o: Bui.Out, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine, +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {Ag.Entry.at(Eg.Engine.keep(o, s, j, st), k) == Ag.Entry.at(st, k) : Maybe<&2, Eg.Entry>}:
  %Equal.sym(Eg.Engine, Eg.Engine.keep(o, s, j, st), Eg.Engine.keep.of(New(o, j, st), Wide(Fits(o, j, st)), o, s, j, st), keep.is(o, s, j, st)) : {Ag.Entry.at(_, k) == Ag.Entry.at(st, k) : Maybe<&2, Eg.Entry>}
  Np.get.other(Eg.Entry, k, j, Some{Kept(o, s, j, st)}, Eg.Engine.entries(st), Np.name.sym(j, k, n))

def kept.names(+o: Bui.Out, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> {Eg.Entry.names(Ag.Entry.at(Eg.Engine.keep(o, s, j, st), j)) == Eg.Picked.names(New(o, j, st)) : List<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Eg.Engine.keep(o, s, j, st), j), Some{Kept(o, s, j, st)}, kept.here(o, s, j, st)) : {Eg.Entry.names(_) == Eg.Picked.names(New(o, j, st)) : List<&2, List<&2, Word(8n)>>}
  {\{Eg.Entry: _ => _ => _ => _ => \{Nt.Side.call: {==}; \{Nt.Side.value: {==}; \{Nt.Side.tree: {==}; \{}}}}; \{}} : @e2: Eg.Entry -> @s2: Nt.Side -> {Eg.Entry.names(Some{Eg.Entry.with(e2, s2, o, Eg.Picked.names(New(o, j, st)))}) == Eg.Picked.names(New(o, j, st)) : List<&2, List<&2, Word(8n)>>}}(Maybe.default(&2, Eg.Entry, Ag.Entry.at(st, j), Eg.Entry.empty(Nil{})), s)

def kept.users(+o: Bui.Out, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> {Eg.Engine.users(Eg.Engine.keep(o, s, j, st)) == Eg.Users.move(Eg.Picked.of(Eg.Entry.names(Ag.Entry.at(st, j))), New(o, j, st), j, Eg.Engine.users(st)) : Nm.Trie<List<&2, List<&2, Word(8n)>>>}:
  %Equal.sym(Eg.Engine, Eg.Engine.keep(o, s, j, st), Eg.Engine.keep.of(New(o, j, st), Wide(Fits(o, j, st)), o, s, j, st), keep.is(o, s, j, st)) : {Eg.Engine.users(_) == Eg.Users.move(Eg.Picked.of(Eg.Entry.names(Ag.Entry.at(st, j))), New(o, j, st), j, Eg.Engine.users(st)) : Nm.Trie<List<&2, List<&2, Word(8n)>>>}
  {==}

# FACT: a def is among the users of each name that it uses
def users.ok(h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +u: St.In(Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)), i)) -> {Us.Reg(Eg.Engine.users(Op.run(h, n)), i, k) == True{} : Bool}:
  match h:
    case Nil{}:
      u
    case Con{Op.Op.move{+m}, +rest}:
      By.bool.of(Eg.Names.has(Ag.Again(m, Op.run(rest, n)), k), b => {Us.Reg(Eg.Engine.users(Mv.Move.run(m, Op.run(rest, n))), i, k) == True{} : Bool}, +e2 => En.uses.in(Ag.Again(m, Op.run(rest, n)), Mv.Move.defs(m, Op.run(rest, n)), Eg.Engine.entries(Op.run(rest, n)), Eg.Engine.users(Op.run(rest, n)), i, k, e2, Ag.again.once(m, Op.run(rest, n)), (%names.again(m, Op.run(rest, n), k, e2) : St.In(_, i); u : St.In(Renewed(m, Op.run(rest, n), k), i)), x => users.ok(rest, n, k, i, x)), +e2 => En.uses.out(Ag.Again(m, Op.run(rest, n)), Mv.Move.defs(m, Op.run(rest, n)), Eg.Engine.entries(Op.run(rest, n)), Eg.Engine.users(Op.run(rest, n)), i, k, e2, users.ok(rest, n, k, i, (%names.stay(m, Op.run(rest, n), k, e2) : St.In(_, i); u : St.In(Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), k)), i)))))
    case Con{Op.Op.made{+s, +j}, +rest}:
      made.case(+st => St.In(Eg.Entry.names(Ag.Entry.at(st, k)), i) -> {Us.Reg(Eg.Engine.users(st), i, k) == True{} : Bool}, s, j, Op.run(rest, n), x => users.ok(rest, n, k, i, x),
        +o => f => e => +x => By.bool.of(Sd.Name.is_eq(j, k), b2 => {Us.Reg(Eg.Engine.users(Eg.Engine.keep(o, s, j, Op.run(rest, n))), i, k) == True{} : Bool}, +e3 => (+q = Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e3)); %Np.name.eq(j, k, e3) : {Us.Reg(Eg.Engine.users(Eg.Engine.keep(o, s, j, Op.run(rest, n))), i, _) == True{} : Bool}; %Equal.sym(Nm.Trie<List<&2, List<&2, Word(8n)>>>, Eg.Engine.users(Eg.Engine.keep(o, s, j, Op.run(rest, n))), Eg.Users.move(Eg.Picked.of(Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), j))), New(o, j, Op.run(rest, n)), j, Eg.Engine.users(Op.run(rest, n))), kept.users(o, s, j, Op.run(rest, n))) : {Us.Reg(_, i, j) == True{} : Bool}; Us.move.here(Eg.Picked.of(Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), j))), New(o, j, Op.run(rest, n)), j, Eg.Engine.users(Op.run(rest, n)), i, St.of.good(Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), j))), new.good(o, j, Op.run(rest, n)), (%kept.names(o, s, j, Op.run(rest, n)) : St.In(_, i); (%q : St.In(Eg.Entry.names(Ag.Entry.at(Eg.Engine.keep(o, s, j, Op.run(rest, n)), _)), i); x : St.In(Eg.Entry.names(Ag.Entry.at(Eg.Engine.keep(o, s, j, Op.run(rest, n)), j)), i)) : St.In(Eg.Picked.names(New(o, j, Op.run(rest, n))), i)), x2 => (%q : {Us.Reg(Eg.Engine.users(Op.run(rest, n)), i, _) == True{} : Bool}; users.ok(rest, n, k, i, (%Np.name.eq(j, k, e3) : St.In(Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), _)), i); St.of.inv(Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), j)), i, x2) : St.In(Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), k)), i))) : {Us.Reg(Eg.Engine.users(Op.run(rest, n)), i, j) == True{} : Bool}))), +e3 => (%Equal.sym(Nm.Trie<List<&2, List<&2, Word(8n)>>>, Eg.Engine.users(Eg.Engine.keep(o, s, j, Op.run(rest, n))), Eg.Users.move(Eg.Picked.of(Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), j))), New(o, j, Op.run(rest, n)), j, Eg.Engine.users(Op.run(rest, n))), kept.users(o, s, j, Op.run(rest, n))) : {Us.Reg(_, i, k) == True{} : Bool}; Us.move.other(Eg.Picked.of(Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), j))), New(o, j, Op.run(rest, n)), j, Eg.Engine.users(Op.run(rest, n)), i, k, e3, users.ok(rest, n, k, i, (%kept.other(o, s, j, Op.run(rest, n), k, e3) : St.In(Eg.Entry.names(_), i); x : St.In(Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), k)), i)))))))(u)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      last.case(rt => ds => kn => es => us => ws => St.In(Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, es)), i) -> {Us.Reg(us, i, k) == True{} : Bool}, Op.run(rest, n), pl, la, x => users.ok(rest, n, k, i, x))(u)
