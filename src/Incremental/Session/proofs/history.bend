# The engine: what holds after any operations
# ===========================================
#
# A function can be used only once in a proof, so "this holds for all names" cannot
# be handed on from one state to the next. Instead a state is given by the list of
# the operations that led to it, and each fact is a def by recursion on this list.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Object/impl.bend as Ob
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../impl.bend as Inc
import ../impl.bend as Eg
import ./sets.bend as St
import ./users.bend as Us
import ./moves.bend as Mv
import ./entries.bend as En
import ./diff.bend as Df
import ./direct.bend as Di
import ./again.bend as Ag

# Operations
# ----------

type Op is Data:
  Op.move{m: Mv.Move}
  # the engine was asked for the side s of the def k
  Op.made{s: Nt.Side, k: List<&2, Word(8n)>}
  # a compile ended
  Op.linked{pl: Bool}

# what an engine is opened with: the fuel, and the object of the runtime
type Seed is Data:
  Seed{f: Nat, rt: Ob.Obj}

def Seed.fuel(n: Seed) -> Nat:
  match n:
    case Seed{f, _}:
      f

def Seed.runtime(n: Seed) -> Ob.Obj:
  match n:
    case Seed{_, rt}:
      rt

def Got.state(g: Bd.Got<Eg.Engine>) -> Eg.Engine:
  match g:
    case Bd.Got{_, st}:
      st

# the engine after the operations h, the last one first
def run(h: List<&2, Op>, +n: Seed) -> Eg.Engine:
  match h:
    case Nil{}:
      Eg.Engine.open(Seed.runtime(n), Seed.fuel(n))
    case Con{Op.move{m}, rest}:
      Mv.Move.run(m, run(rest, n))
    case Con{Op.made{s, k}, rest}:
      Got.state(Eg.Engine.made(run(rest, n), s, k))
    case Con{Op.linked{pl}, rest}:
      Eg.Engine.linked(run(rest, n), pl)

# what the engine st makes for the side s of the def k
def Made(+st: Eg.Engine, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Maybe<&2, Bd.Out>:
  Bd.Known.made(Ag.Def.at(st, k), Eg.Engine.known(st), s)

# A request leaves the engine as it is, or adds an object that it did not have
def make.case(-P: Eg.Engine -> Type, y: Maybe<&2, Bd.Out>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine, f: {Made(st, s, k) == y : Maybe<&2, Bd.Out>}, p: P(st),
  q: @+o: Bd.Out -> {Made(st, s, k) == Some{o} : Maybe<&2, Bd.Out>} -> P(Eg.Engine.keep(o, s, k, st))) -> P(Got.state(Eg.Engine.make(y, s, k, st))):
  match y:
    case Some{+o}:
      q(o, f)
    case None{}:
      p

def look.case(-P: Eg.Engine -> Type, x: Maybe<&2, Bd.Out>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine, e: {Eg.Entry.out(Ag.Entry.at(st, k), s) == x : Maybe<&2, Bd.Out>}, p: P(st),
  q: @+o: Bd.Out -> {Made(st, s, k) == Some{o} : Maybe<&2, Bd.Out>} -> {Eg.Entry.out(Ag.Entry.at(st, k), s) == None{} : Maybe<&2, Bd.Out>} -> P(Eg.Engine.keep(o, s, k, st))) -> P(Got.state(Eg.Engine.look(x, s, k, st))):
  match x:
    case Some{o}:
      p
    case None{}:
      make.case(P, Made(st, s, k), s, k, st, {==}, p, +o => f => q(o, f, e))

def made.case(-P: Eg.Engine -> Type, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine, p: P(st),
  q: @+o: Bd.Out -> {Made(st, s, k) == Some{o} : Maybe<&2, Bd.Out>} -> {Eg.Entry.out(Ag.Entry.at(st, k), s) == None{} : Maybe<&2, Bd.Out>} -> P(Eg.Engine.keep(o, s, k, st))) -> P(Got.state(Eg.Engine.made(st, s, k))):
  look.case(P, Eg.Entry.out(Ag.Entry.at(st, k), s), s, k, st, {==}, p, q)

# Signatures
# ----------

# FACT: each signature is the one of its def
def sigs.ok(h: List<&2, Op>, +n: Seed, +k: List<&2, Word(8n)>) -> Ag.Sig.right(run(h, n), k):
  match h:
    case Nil{}:
      {==}
    case Con{Op.move{+m}, +rest}:
      Mv.move.sigs(m, run(rest, n), k, sigs.ok(rest, n, k))
    case Con{Op.made{+s, +j}, +rest}:
      +ih = sigs.ok(rest, n, k)
      made.case(st => Ag.Sig.right(st, k), s, j, run(rest, n), ih, +o => f => e => ih)
    case Con{Op.linked{_}, +rest}:
      sigs.ok(rest, n, k)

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

def move.named(m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, y: Named(Ag.Def.at(st, k), k)) -> Named(Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, st)), k):
  match m:
    case Mv.Move.load{+ds}:
      of.named(ds, k)
    case Mv.Move.edit{+es}:
      edit.named(es, Eg.Engine.defs(st), k, y)

# FACT: the def k has the name k
def named.ok(h: List<&2, Op>, +n: Seed, +k: List<&2, Word(8n)>) -> Named(Ag.Def.at(run(h, n), k), k):
  match h:
    case Nil{}:
      Unit{}
    case Con{Op.move{+m}, +rest}:
      move.named(m, run(rest, n), k, named.ok(rest, n, k))
    case Con{Op.made{+s, +j}, +rest}:
      +ih = named.ok(rest, n, k)
      made.case(st => Named(Ag.Def.at(st, k), k), s, j, run(rest, n), ih, +o => f => e => ih)
    case Con{Op.linked{_}, +rest}:
      named.ok(rest, n, k)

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

def users.move(b: Bool, +m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: {Eg.Names.has(Ag.Again(m, st), k) == b : Bool}, h: St.In(Eg.Entry.names(Ag.Entry.at(Mv.Move.run(m, st), k)), i),
  ih: St.In(Eg.Entry.names(Ag.Entry.at(st, k)), i) -> {Us.Reg(Eg.Engine.users(st), i, k) == True{} : Bool}) -> {Us.Reg(Eg.Engine.users(Mv.Move.run(m, st)), i, k) == True{} : Bool}:
  match b:
    case True{}:
      En.uses.in(Ag.Again(m, st), Mv.Move.defs(m, st), Eg.Engine.entries(st), Eg.Engine.users(st), i, k, e, Ag.again.once(m, st), (%names.again(m, st, k, e) : St.In(_, i); h : St.In(Renewed(m, st, k), i)), ih)
    case False{}:
      En.uses.out(Ag.Again(m, st), Mv.Move.defs(m, st), Eg.Engine.entries(st), Eg.Engine.users(st), i, k, e, ih((%names.stay(m, st, k, e) : St.In(_, i); h : St.In(Eg.Entry.names(Ag.Entry.at(st, k)), i))))

# an entry with a new object
def with.names(e: Eg.Entry, s: Nt.Side, -o: Bd.Out, +ks: List<&2, List<&2, Word(8n)>>) -> {Eg.Entry.names(Some{Eg.Entry.with(e, s, o, ks)}) == ks : List<&2, List<&2, Word(8n)>>}:
  match e s:
    case Eg.Entry{_, _, _, _} Nt.Side.call{}:
      {==}
    case Eg.Entry{_, _, _, _} Nt.Side.value{}:
      {==}
    case Eg.Entry{_, _, _, _} Nt.Side.tree{}:
      {==}

# the entry of j once it has the object o
def Kept(+o: Bd.Out, s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> Eg.Entry:
  Eg.Entry.with(Maybe.default(&2, Eg.Entry, Ag.Entry.at(st, j), Eg.Entry.empty(Nil{})), s, o, Eg.Picked.names(Eg.Picked.of(Bd.Out.names(o))))

def kept.here(+o: Bd.Out, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> {Ag.Entry.at(Eg.Engine.keep(o, s, j, st), j) == Some{Kept(o, s, j, st)} : Maybe<&2, Eg.Entry>}:
  Np.get.same(Eg.Entry, j, Some{Kept(o, s, j, st)}, Eg.Engine.entries(st))

def kept.other(+o: Bd.Out, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine, +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {Ag.Entry.at(Eg.Engine.keep(o, s, j, st), k) == Ag.Entry.at(st, k) : Maybe<&2, Eg.Entry>}:
  Np.get.other(Eg.Entry, k, j, Some{Kept(o, s, j, st)}, Eg.Engine.entries(st), Np.name.sym(j, k, n))

def kept.names(+o: Bd.Out, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> {Eg.Entry.names(Ag.Entry.at(Eg.Engine.keep(o, s, j, st), j)) == Eg.Picked.names(Eg.Picked.of(Bd.Out.names(o))) : List<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Eg.Engine.keep(o, s, j, st), j), Some{Kept(o, s, j, st)}, kept.here(o, s, j, st)) : {Eg.Entry.names(_) == Eg.Picked.names(Eg.Picked.of(Bd.Out.names(o))) : List<&2, List<&2, Word(8n)>>}
  with.names(Maybe.default(&2, Eg.Entry, Ag.Entry.at(st, j), Eg.Entry.empty(Nil{})), s, o, Eg.Picked.names(Eg.Picked.of(Bd.Out.names(o))))

def users.keep(b: Bool, +o: Bd.Out, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, h: St.In(Eg.Entry.names(Ag.Entry.at(Eg.Engine.keep(o, s, j, st), k)), i),
  ih: St.In(Eg.Entry.names(Ag.Entry.at(st, k)), i) -> {Us.Reg(Eg.Engine.users(st), i, k) == True{} : Bool}) -> {Us.Reg(Eg.Engine.users(Eg.Engine.keep(o, s, j, st)), i, k) == True{} : Bool}:
  match b:
    case True{}:
      +q = Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e))
      %Np.name.eq(j, k, e) : {Us.Reg(Eg.Engine.users(Eg.Engine.keep(o, s, j, st)), i, _) == True{} : Bool}
      Us.move.here(Eg.Picked.of(Eg.Entry.names(Ag.Entry.at(st, j))), Eg.Picked.of(Bd.Out.names(o)), j, Eg.Engine.users(st), i, St.of.good(Eg.Entry.names(Ag.Entry.at(st, j))), St.of.good(Bd.Out.names(o)),
        (%kept.names(o, s, j, st) : St.In(_, i); (%q : St.In(Eg.Entry.names(Ag.Entry.at(Eg.Engine.keep(o, s, j, st), _)), i); h : St.In(Eg.Entry.names(Ag.Entry.at(Eg.Engine.keep(o, s, j, st), j)), i)) : St.In(Eg.Picked.names(Eg.Picked.of(Bd.Out.names(o))), i)),
        x => (%q : {Us.Reg(Eg.Engine.users(st), i, _) == True{} : Bool}; ih((%Np.name.eq(j, k, e) : St.In(Eg.Entry.names(Ag.Entry.at(st, _)), i); St.of.inv(Eg.Entry.names(Ag.Entry.at(st, j)), i, x) : St.In(Eg.Entry.names(Ag.Entry.at(st, k)), i))) : {Us.Reg(Eg.Engine.users(st), i, j) == True{} : Bool}))
    case False{}:
      Us.move.other(Eg.Picked.of(Eg.Entry.names(Ag.Entry.at(st, j))), Eg.Picked.of(Bd.Out.names(o)), j, Eg.Engine.users(st), i, k, e,
        ih((%kept.other(o, s, j, st, k, e) : St.In(Eg.Entry.names(_), i); h : St.In(Eg.Entry.names(Ag.Entry.at(st, k)), i))))

# FACT: a def is among the users of each name that it uses
def users.ok(h: List<&2, Op>, +n: Seed, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, u: St.In(Eg.Entry.names(Ag.Entry.at(run(h, n), k)), i)) -> {Us.Reg(Eg.Engine.users(run(h, n)), i, k) == True{} : Bool}:
  match h:
    case Nil{}:
      u
    case Con{Op.move{+m}, +rest}:
      users.move(Eg.Names.has(Ag.Again(m, run(rest, n)), k), m, run(rest, n), k, i, {==}, u, x => users.ok(rest, n, k, i, x))
    case Con{Op.made{+s, +j}, +rest}:
      made.case(st => St.In(Eg.Entry.names(Ag.Entry.at(st, k)), i) -> {Us.Reg(Eg.Engine.users(st), i, k) == True{} : Bool}, s, j, run(rest, n), x => users.ok(rest, n, k, i, x),
        +o => f => e => x => users.keep(Sd.Name.is_eq(j, k), o, s, j, run(rest, n), k, i, {==}, x, y => users.ok(rest, n, k, i, y)))(u)
    case Con{Op.linked{_}, +rest}:
      users.ok(rest, n, k, i, u)
