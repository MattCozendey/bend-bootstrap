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
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Build/impl.bend as Bd
import ../../impl.bend as Inc
import ../impl.bend as Eg
import ../core.bend as Co
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ./sets.bend as St
import ./users.bend as Us
import ./moves.bend as Mv
import ./ops.bend as Op
import ./entries.bend as En
import ./again.bend as Ag
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk

# what the engine st makes for the side s of the def k
def Made(+st: Eg.Engine, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Maybe<&2, Wk.Out<Ob.Obj>>:
  Bui.Known.made(Ag.Def.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k), Eg.Engine.known(st), s)

# A request leaves the engine as it is, or adds an object that it did not have
def make.case(-P: Eg.Engine -> Type, y: Maybe<&2, Wk.Out<Ob.Obj>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine, f: {Made(st, s, k) == y : Maybe<&2, Wk.Out<Ob.Obj>>}, p: P(st),
  q: @+o: Wk.Out<Ob.Obj> -> {Made(st, s, k) == Some{o} : Maybe<&2, Wk.Out<Ob.Obj>>} -> P(Eg.Engine.keep(o, s, k, st))) -> P(Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.make(y, s, k, st))):
  match y:
    case Some{+o}:
      q(o, f)
    case None{}:
      p

def look.case(-P: Eg.Engine -> Type, x: Maybe<&2, Wk.Out<Ob.Obj>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine, e: {Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k), s) == x : Maybe<&2, Wk.Out<Ob.Obj>>}, p: P(st),
  q: @+o: Wk.Out<Ob.Obj> -> {Made(st, s, k) == Some{o} : Maybe<&2, Wk.Out<Ob.Obj>>} -> {Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>} -> P(Eg.Engine.keep(o, s, k, st))) -> P(Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.look(x, s, k, st))):
  match x:
    case Some{o}:
      p
    case None{}:
      make.case(P, Made(st, s, k), s, k, st, {==}, p, +o => f => q(o, f, e))

def made.case(-P: Eg.Engine -> Type, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine, p: P(st),
  q: @+o: Wk.Out<Ob.Obj> -> {Made(st, s, k) == Some{o} : Maybe<&2, Wk.Out<Ob.Obj>>} -> {Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>} -> P(Eg.Engine.keep(o, s, k, st))) -> P(Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.made(st, s, k))):
  look.case(P, Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k), s), s, k, st, {==}, p, q)

# the names that the object o of the def j comes from, and the old ones when j has an object
# already
def From(-R: Data, -O: Data, -L: Data, +o: Wk.Out<O>, +j: List<&2, Word(8n)>, +st: Co.Engine<R, O, L>) -> Co.Picked:
  Co.Picked.adds(Wk.Out.names(O, o), Co.Picked.of(Co.Entry.used(O, Ag.Entry.at(R, O, L, st, j))))

def Homes(+o: Wk.Out<Ob.Obj>) -> List<&2, Nt.Home>:
  Ob.Obj.homes(Wk.Out.obj(Ob.Obj, o), Nil{})

# f: whether these are the names of the homes that o names
def New.if(f: Co.Fit, +o: Wk.Out<Ob.Obj>, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> Co.Picked:
  match f:
    case Co.Fit.all{}:
      From(Ob.Obj, Ob.Obj, Lk.Linked, o, j, st)
    case Co.Fit.own{}:
      Co.Picked.add(j, From(Ob.Obj, Ob.Obj, Lk.Linked, o, j, st))
    case Co.Fit.no{}:
      Co.Homes.names(Homes(o), From(Ob.Obj, Ob.Obj, Lk.Linked, o, j, st))

def Fits(+o: Wk.Out<Ob.Obj>, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> Co.Fit:
  Co.Homes.fit(Homes(o), j, From(Ob.Obj, Ob.Obj, Lk.Linked, o, j, st), Co.Fit.all{})

# the names that the def j uses once it has the object o
def New(+o: Wk.Out<Ob.Obj>, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> Co.Picked:
  New.if(Fits(o, j, st), o, j, st)

def homes.good(hs: List<&2, Nt.Home>, +r: Co.Picked, +g: St.Good(r)) -> St.Good(Co.Homes.names(hs, r)):
  match hs:
    case Nil{}:
      g
    case Con{Nt.Home.def{_, +k}, +rest}:
      homes.good(rest, Co.Picked.add(k, r), St.add.good(k, r, g))
    case Con{Nt.Home.rt{}, +rest}:
      homes.good(rest, r, g)

def from.good(-R: Data, -O: Data, -L: Data, +o: Wk.Out<O>, +j: List<&2, Word(8n)>, +st: Co.Engine<R, O, L>) -> St.Good(From(R, O, L, o, j, st)):
  St.adds.good(Wk.Out.names(O, o), Co.Picked.of(Co.Entry.used(O, Ag.Entry.at(R, O, L, st, j))), St.of.good(Co.Entry.used(O, Ag.Entry.at(R, O, L, st, j))))

def new.good.if(f: Co.Fit, +o: Wk.Out<Ob.Obj>, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> St.Good(New.if(f, o, j, st)):
  match f:
    case Co.Fit.all{}:
      from.good(Ob.Obj, Ob.Obj, Lk.Linked, o, j, st)
    case Co.Fit.own{}:
      St.add.good(j, From(Ob.Obj, Ob.Obj, Lk.Linked, o, j, st), from.good(Ob.Obj, Ob.Obj, Lk.Linked, o, j, st))
    case Co.Fit.no{}:
      homes.good(Homes(o), From(Ob.Obj, Ob.Obj, Lk.Linked, o, j, st), from.good(Ob.Obj, Ob.Obj, Lk.Linked, o, j, st))

def new.good(+o: Wk.Out<Ob.Obj>, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> St.Good(New(o, j, st)):
  new.good.if(Fits(o, j, st), o, j, st)

# the engine once it has the object o of the side s of j
def Wide(f: Co.Fit) -> Bool:
  match f:
    case Co.Fit.no{}:
      True{}
    case _:
      False{}

def keep.if(f: Co.Fit, +o: Wk.Out<Ob.Obj>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> {Eg.Engine.keep.if(f, From(Ob.Obj, Ob.Obj, Lk.Linked, o, j, st), Homes(o), o, s, j, st) == Eg.Engine.keep.of(New.if(f, o, j, st), Wide(f), o, s, j, st) : Eg.Engine}:
  match f:
    case Co.Fit.all{}:
      {==}
    case Co.Fit.own{}:
      {==}
    case Co.Fit.no{}:
      {==}

def keep.is(+o: Wk.Out<Ob.Obj>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> {Eg.Engine.keep(o, s, j, st) == Eg.Engine.keep.of(New(o, j, st), Wide(Fits(o, j, st)), o, s, j, st) : Eg.Engine}:
  keep.if(Fits(o, j, st), o, s, j, st)

# A request for an object changes the entries and the users alone, and what the engine tells of
# its work
def keep.rest(-P: Ob.Obj -> Nm.Trie<Bk.Def> -> Bd.Known -> Nm.Trie<Co.Picked> -> Data, +o: Wk.Out<Ob.Obj>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine, p: P(Eg.Engine.runtime(st), Eg.Engine.defs(st), Eg.Engine.known(st), Eg.Engine.lookers(st))) ->
  P(Eg.Engine.runtime(Eg.Engine.keep(o, s, j, st)), Eg.Engine.defs(Eg.Engine.keep(o, s, j, st)), Eg.Engine.known(Eg.Engine.keep(o, s, j, st)), Eg.Engine.lookers(Eg.Engine.keep(o, s, j, st))):
  %Equal.sym(Eg.Engine, Eg.Engine.keep(o, s, j, st), Eg.Engine.keep.of(New(o, j, st), Wide(Fits(o, j, st)), o, s, j, st), keep.is(o, s, j, st)) : P(Eg.Engine.runtime(_), Eg.Engine.defs(_), Eg.Engine.known(_), Eg.Engine.lookers(_))
  p

def keep.defs(+o: Wk.Out<Ob.Obj>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> {Eg.Engine.defs(Eg.Engine.keep(o, s, j, st)) == Eg.Engine.defs(st) : Nm.Trie<Bk.Def>}:
  keep.rest(rt => ds => kn => ws => {ds == Eg.Engine.defs(st) : Nm.Trie<Bk.Def>}, o, s, j, st, {==})

def made.rest(-P: Ob.Obj -> Nm.Trie<Bk.Def> -> Bd.Known -> Nm.Trie<Co.Picked> -> Data, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine, +p: P(Eg.Engine.runtime(st), Eg.Engine.defs(st), Eg.Engine.known(st), Eg.Engine.lookers(st))) ->
  P(Eg.Engine.runtime(Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.made(st, s, k))), Eg.Engine.defs(Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.made(st, s, k))), Eg.Engine.known(Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.made(st, s, k))), Eg.Engine.lookers(Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.made(st, s, k)))):
  made.case(x => P(Eg.Engine.runtime(x), Eg.Engine.defs(x), Eg.Engine.known(x), Eg.Engine.lookers(x)), s, k, st, p, +o => f => e => keep.rest(P, o, s, k, st, p))

# The end of a compile changes only the last program
def last.case(-R: Data, -O: Data, -L: Data, -P: R -> Nm.Trie<Bk.Def> -> Bd.Known -> Nm.Trie<Co.Entry<O>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> Nm.Trie<Co.Picked> -> Type, st: Co.Engine<R, O, L>, -pl: Bool, -la: Co.Last<O, L>,
  p: P(Co.Engine.runtime(R, O, L, st), Co.Engine.defs(R, O, L, st), Co.Engine.known(R, O, L, st), Co.Engine.entries(R, O, L, st), Co.Engine.users(R, O, L, st), Co.Engine.lookers(R, O, L, st))) ->
  P(Co.Engine.runtime(R, O, L, Co.Engine.linked(R, O, L, Co.Engine.with(R, O, L, st, la), pl)), Co.Engine.defs(R, O, L, Co.Engine.linked(R, O, L, Co.Engine.with(R, O, L, st, la), pl)), Co.Engine.known(R, O, L, Co.Engine.linked(R, O, L, Co.Engine.with(R, O, L, st, la), pl)),
    Co.Engine.entries(R, O, L, Co.Engine.linked(R, O, L, Co.Engine.with(R, O, L, st, la), pl)), Co.Engine.users(R, O, L, Co.Engine.linked(R, O, L, Co.Engine.with(R, O, L, st, la), pl)), Co.Engine.lookers(R, O, L, Co.Engine.linked(R, O, L, Co.Engine.with(R, O, L, st, la), pl))):
  match st:
    case Co.Engine{_, _, _, _, _, _, _, _, _}:
      p

# Signatures
# ----------

# FACT: each signature is the one of its def
def sigs.ok(h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +k: List<&2, Word(8n)>) -> Ag.Sig.right(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k):
  match h:
    case Nil{}:
      {==}
    case Con{Op.Op.move{+m}, +rest}:
      Mv.move.sigs(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(rest, n), k, sigs.ok(rest, n, k))
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = sigs.ok(rest, n, k)
      made.rest(rt => ds => kn => ws => {Nm.Trie.get(Nv.Sig, k, Bd.Known.sigs(kn)) == Co.Sig.of(Nm.Trie.get(Bk.Def, k, ds)) : Maybe<&2, Nv.Sig>}, s, j, Op.run(rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      last.case(Ob.Obj, Ob.Obj, Lk.Linked, rt => ds => kn => es => us => ws => {Nm.Trie.get(Nv.Sig, k, Bd.Known.sigs(kn)) == Co.Sig.of(Nm.Trie.get(Bk.Def, k, ds)) : Maybe<&2, Nv.Sig>}, Op.run(rest, n), pl, la, sigs.ok(rest, n, k))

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

def edit.named(es: List<&2, Inc.DefDelta>, +t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, y: Named(Nm.Trie.get(Bk.Def, k, t), k)) -> Named(Nm.Trie.get(Bk.Def, k, Co.Defs.edit(es, t)), k):
  match es:
    case Nil{}:
      y
    case Con{Inc.DefDelta.upsert{+d}, +rest}:
      edit.named(rest, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t), k, set.named.if(Sd.Name.is_eq(Bd.Def.name(d), k), Bd.Def.name(d), Some{Bd.Def.core(d)}, t, k, {==}, core.named(d), y))
    case Con{Inc.DefDelta.remove{+j}, +rest}:
      edit.named(rest, Nm.Trie.set(Bk.Def, j, None{}, t), k, set.named.if(Sd.Name.is_eq(j, k), j, None{}, t, k, {==}, Unit{}, y))

def move.named(-R: Data, -O: Data, -L: Data, m: Mv.Move, +st: Co.Engine<R, O, L>, +k: List<&2, Word(8n)>, y: Named(Ag.Def.at(R, O, L, st, k), k)) -> Named(Nm.Trie.get(Bk.Def, k, Mv.Move.defs(R, O, L, m, st)), k):
  match m:
    case Mv.Move.load{+ds}:
      of.named(ds, k)
    case Mv.Move.edit{+es}:
      edit.named(es, Co.Engine.defs(R, O, L, st), k, y)

# FACT: the def k has the name k
def named.ok(h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +k: List<&2, Word(8n)>) -> Named(Ag.Def.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k), k):
  match h:
    case Nil{}:
      Unit{}
    case Con{Op.Op.move{+m}, +rest}:
      move.named(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(rest, n), k, named.ok(rest, n, k))
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = named.ok(rest, n, k)
      made.rest(rt => ds => kn => ws => Named(Nm.Trie.get(Bk.Def, k, ds), k), s, j, Op.run(rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      last.case(Ob.Obj, Ob.Obj, Lk.Linked, rt => ds => kn => es => us => ws => Named(Nm.Trie.get(Bk.Def, k, ds), k), Op.run(rest, n), pl, la, named.ok(rest, n, k))

# Users
# -----

# the entries that a move leaves: a def that is done again uses its old names and
# those in its term now, any other one the same names as before
def Renewed(-R: Data, -O: Data, -L: Data, +m: Mv.Move, +st: Co.Engine<R, O, L>, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  Co.Picked.names(En.Renewed(O, Mv.Move.defs(R, O, L, m, st), k, Ag.Entry.at(R, O, L, st, k)))

def names.again(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, i: St.In(Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, st), k)) -> {Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Mv.Move.run(m, st), k)) == Renewed(Ob.Obj, Ob.Obj, Lk.Linked, m, st, k) : List<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Mv.Move.run(m, st), k), Eg.Entry.bare(Co.Picked.names(En.Renewed(Ob.Obj, Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, st), k, Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st)))))),
    En.renew.in(Ob.Obj, Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, st), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, st), Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st)), k, i, Ag.again.once(Ob.Obj, Ob.Obj, Lk.Linked, m, st))) : {Eg.Entry.names(_) == Renewed(Ob.Obj, Ob.Obj, Lk.Linked, m, st, k) : List<&2, List<&2, Word(8n)>>}
  %En.drop.names(Ob.Obj, Ag.Dropped(m, st), Eg.Engine.entries(st), k) :
    {Eg.Entry.names(Eg.Entry.bare(Co.Picked.names(En.Renewed(Ob.Obj, Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, st), k, Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st))))))) == Co.Picked.names(Co.Names.renewed(Nm.Trie.get(Bk.Def, k, Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, st)), _)) : List<&2, List<&2, Word(8n)>>}
  En.bare.names(Ob.Obj, Co.Picked.names(En.Renewed(Ob.Obj, Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, st), k, Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st))))))

def entry.stays(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, o: St.Out(Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, st), k)) -> {Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Mv.Move.run(m, st), k) == Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st))) : Maybe<&2, Co.Entry<Ob.Obj>>}:
  En.renew.out(Ob.Obj, Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, st), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, st), Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st)), k, o)

def names.stay(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, o: St.Out(Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, st), k)) -> {Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Mv.Move.run(m, st), k)) == Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k)) : List<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Mv.Move.run(m, st), k), Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st))), entry.stays(m, st, k, o)) : {Eg.Entry.names(_) == Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k)) : List<&2, List<&2, Word(8n)>>}
  En.drop.names(Ob.Obj, Ag.Dropped(m, st), Eg.Engine.entries(st), k)

def users.move(b: Bool, +m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: {Co.Names.has(Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, st), k) == b : Bool}, h: St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Mv.Move.run(m, st), k)), i),
  ih: St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k)), i) -> {Us.Reg(Eg.Engine.users(st), i, k) == True{} : Bool}) -> {Us.Reg(Eg.Engine.users(Mv.Move.run(m, st)), i, k) == True{} : Bool}:
  match b:
    case True{}:
      En.uses.in(Ob.Obj, Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, st), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, st), Eg.Engine.entries(st), Eg.Engine.users(st), i, k, e, Ag.again.once(Ob.Obj, Ob.Obj, Lk.Linked, m, st), (%names.again(m, st, k, e) : St.In(_, i); h : St.In(Renewed(Ob.Obj, Ob.Obj, Lk.Linked, m, st, k), i)), ih)
    case False{}:
      En.uses.out(Ob.Obj, Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, st), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk.Linked, m, st), Eg.Engine.entries(st), Eg.Engine.users(st), i, k, e, ih((%names.stay(m, st, k, e) : St.In(_, i); h : St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k)), i))))

# an entry with a new object
def with.names(-O: Data, e: Co.Entry<O>, s: Nt.Side, -o: Wk.Out<O>, +ks: List<&2, List<&2, Word(8n)>>) -> {Co.Entry.names(O, Some{Co.Entry.with(O, e, s, o, ks)}) == ks : List<&2, List<&2, Word(8n)>>}:
  match e s:
    case Co.Entry{_, _, _, _} Nt.Side.call{}:
      {==}
    case Co.Entry{_, _, _, _} Nt.Side.value{}:
      {==}
    case Co.Entry{_, _, _, _} Nt.Side.tree{}:
      {==}

# the entry of j once it has the object o
def Kept(+o: Wk.Out<Ob.Obj>, s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> Co.Entry<Ob.Obj>:
  Co.Entry.with(Ob.Obj, Maybe.default(&2, Co.Entry<Ob.Obj>, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, j), Co.Entry.empty(Ob.Obj, Nil{})), s, o, Co.Picked.names(New(o, j, st)))

def kept.here(+o: Wk.Out<Ob.Obj>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> {Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.keep(o, s, j, st), j) == Some{Kept(o, s, j, st)} : Maybe<&2, Co.Entry<Ob.Obj>>}:
  %Equal.sym(Eg.Engine, Eg.Engine.keep(o, s, j, st), Eg.Engine.keep.of(New(o, j, st), Wide(Fits(o, j, st)), o, s, j, st), keep.is(o, s, j, st)) : {Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, _, j) == Some{Kept(o, s, j, st)} : Maybe<&2, Co.Entry<Ob.Obj>>}
  Np.get.same(Co.Entry<Ob.Obj>, j, Some{Kept(o, s, j, st)}, Eg.Engine.entries(st))

def kept.other(+o: Wk.Out<Ob.Obj>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine, +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.keep(o, s, j, st), k) == Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k) : Maybe<&2, Co.Entry<Ob.Obj>>}:
  %Equal.sym(Eg.Engine, Eg.Engine.keep(o, s, j, st), Eg.Engine.keep.of(New(o, j, st), Wide(Fits(o, j, st)), o, s, j, st), keep.is(o, s, j, st)) : {Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, _, k) == Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k) : Maybe<&2, Co.Entry<Ob.Obj>>}
  Np.get.other(Co.Entry<Ob.Obj>, k, j, Some{Kept(o, s, j, st)}, Eg.Engine.entries(st), Np.name.sym(j, k, n))

def kept.names(+o: Wk.Out<Ob.Obj>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> {Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.keep(o, s, j, st), j)) == Co.Picked.names(New(o, j, st)) : List<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.keep(o, s, j, st), j), Some{Kept(o, s, j, st)}, kept.here(o, s, j, st)) : {Eg.Entry.names(_) == Co.Picked.names(New(o, j, st)) : List<&2, List<&2, Word(8n)>>}
  with.names(Ob.Obj, Maybe.default(&2, Co.Entry<Ob.Obj>, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, j), Co.Entry.empty(Ob.Obj, Nil{})), s, o, Co.Picked.names(New(o, j, st)))

def kept.users(+o: Wk.Out<Ob.Obj>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> {Eg.Engine.users(Eg.Engine.keep(o, s, j, st)) == Co.Users.move(Co.Picked.of(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, j))), New(o, j, st), j, Eg.Engine.users(st)) : Nm.Trie<List<&2, List<&2, Word(8n)>>>}:
  %Equal.sym(Eg.Engine, Eg.Engine.keep(o, s, j, st), Eg.Engine.keep.of(New(o, j, st), Wide(Fits(o, j, st)), o, s, j, st), keep.is(o, s, j, st)) : {Eg.Engine.users(_) == Co.Users.move(Co.Picked.of(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, j))), New(o, j, st), j, Eg.Engine.users(st)) : Nm.Trie<List<&2, List<&2, Word(8n)>>>}
  {==}

def users.keep(b: Bool, +o: Wk.Out<Ob.Obj>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, h: St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.keep(o, s, j, st), k)), i),
  ih: St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k)), i) -> {Us.Reg(Eg.Engine.users(st), i, k) == True{} : Bool}) -> {Us.Reg(Eg.Engine.users(Eg.Engine.keep(o, s, j, st)), i, k) == True{} : Bool}:
  match b:
    case True{}:
      +q = Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e))
      %Np.name.eq(j, k, e) : {Us.Reg(Eg.Engine.users(Eg.Engine.keep(o, s, j, st)), i, _) == True{} : Bool}
      %Equal.sym(Nm.Trie<List<&2, List<&2, Word(8n)>>>, Eg.Engine.users(Eg.Engine.keep(o, s, j, st)), Co.Users.move(Co.Picked.of(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, j))), New(o, j, st), j, Eg.Engine.users(st)), kept.users(o, s, j, st)) : {Us.Reg(_, i, j) == True{} : Bool}
      Us.move.here(Co.Picked.of(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, j))), New(o, j, st), j, Eg.Engine.users(st), i, St.of.good(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, j))), new.good(o, j, st),
        (%kept.names(o, s, j, st) : St.In(_, i); (%q : St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.keep(o, s, j, st), _)), i); h : St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Eg.Engine.keep(o, s, j, st), j)), i)) : St.In(Co.Picked.names(New(o, j, st)), i)),
        x => (%q : {Us.Reg(Eg.Engine.users(st), i, _) == True{} : Bool}; ih((%Np.name.eq(j, k, e) : St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, _)), i); St.of.inv(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, j)), i, x) : St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k)), i))) : {Us.Reg(Eg.Engine.users(st), i, j) == True{} : Bool}))
    case False{}:
      %Equal.sym(Nm.Trie<List<&2, List<&2, Word(8n)>>>, Eg.Engine.users(Eg.Engine.keep(o, s, j, st)), Co.Users.move(Co.Picked.of(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, j))), New(o, j, st), j, Eg.Engine.users(st)), kept.users(o, s, j, st)) : {Us.Reg(_, i, k) == True{} : Bool}
      Us.move.other(Co.Picked.of(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, j))), New(o, j, st), j, Eg.Engine.users(st), i, k, e,
        ih((%kept.other(o, s, j, st, k, e) : St.In(Eg.Entry.names(_), i); h : St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k)), i))))

# FACT: a def is among the users of each name that it uses
def users.ok(h: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, u: St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(h, n), k)), i)) -> {Us.Reg(Eg.Engine.users(Op.run(h, n)), i, k) == True{} : Bool}:
  match h:
    case Nil{}:
      u
    case Con{Op.Op.move{+m}, +rest}:
      users.move(Co.Names.has(Ag.Again(Ob.Obj, Ob.Obj, Lk.Linked, m, Op.run(rest, n)), k), m, Op.run(rest, n), k, i, {==}, u, x => users.ok(rest, n, k, i, x))
    case Con{Op.Op.made{+s, +j}, +rest}:
      made.case(st => St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k)), i) -> {Us.Reg(Eg.Engine.users(st), i, k) == True{} : Bool}, s, j, Op.run(rest, n), x => users.ok(rest, n, k, i, x),
        +o => f => e => x => users.keep(Sd.Name.is_eq(j, k), o, s, j, Op.run(rest, n), k, i, {==}, x, y => users.ok(rest, n, k, i, y)))(u)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      last.case(Ob.Obj, Ob.Obj, Lk.Linked, rt => ds => kn => es => us => ws => St.In(Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es)), i) -> {Us.Reg(us, i, k) == True{} : Bool}, Op.run(rest, n), pl, la, x => users.ok(rest, n, k, i, x))(u)
