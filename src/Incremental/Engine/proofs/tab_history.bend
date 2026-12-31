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
import ../../../Compiler/Build/impl.bend as Bd
import ../../impl.bend as Inc
import ../core.bend as Co
import ./sets.bend as St
import ./users.bend as Us
import ./moves.bend as Mv
import ./ops.bend as Op
import ./entries.bend as En
import ./again.bend as Ag
import ../../../Targets/shared/walk.bend as Wk
import ../../../Compiler/shared.bend as Cfg

# what the engine st makes for the side s of the def k
def Made(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, +st: Co.Engine<TR, TO, TL>, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Maybe<&2, Wk.Out<TO>>:
  Wk.Known.made(~lim, ~TO, ~mk, Ag.Def.at(TR, TO, TL, st, k), Co.Engine.known(TR, TO, TL, st), s)

# A request leaves the engine as it is, or adds an object that it did not have
def make.case(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, -P: Co.Engine<TR, TO, TL> -> Type, y: Maybe<&2, Wk.Out<TO>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, f: {Made(~lim, ~TR, ~TO, ~TL, ~mk, st, s, k) == y : Maybe<&2, Wk.Out<TO>>}, p: P(st),
  q: @+o: Wk.Out<TO> -> {Made(~lim, ~TR, ~TO, ~TL, ~mk, st, s, k) == Some{o} : Maybe<&2, Wk.Out<TO>>} -> P(Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, k, st))) -> P(Op.Got.state(TR, TO, TL, Co.Engine.make(~TR, ~TO, ~TL, ~hom, y, s, k, st))):
  match y:
    case Some{+o}:
      q(o, f)
    case None{}:
      p

def look.case(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, -P: Co.Engine<TR, TO, TL> -> Type, x: Maybe<&2, Wk.Out<TO>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, e: {Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, st, k), s) == x : Maybe<&2, Wk.Out<TO>>}, p: P(st),
  q: @+o: Wk.Out<TO> -> {Made(~lim, ~TR, ~TO, ~TL, ~mk, st, s, k) == Some{o} : Maybe<&2, Wk.Out<TO>>} -> {Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, st, k), s) == None{} : Maybe<&2, Wk.Out<TO>>} -> P(Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, k, st))) -> P(Op.Got.state(TR, TO, TL, Co.Engine.look(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, x, s, k, st))):
  match x:
    case Some{o}:
      p
    case None{}:
      make.case(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, P, Made(~lim, ~TR, ~TO, ~TL, ~mk, st, s, k), s, k, st, {==}, p, +o => f => q(o, f, e))

def made.case(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, -P: Co.Engine<TR, TO, TL> -> Type, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, p: P(st),
  q: @+o: Wk.Out<TO> -> {Made(~lim, ~TR, ~TO, ~TL, ~mk, st, s, k) == Some{o} : Maybe<&2, Wk.Out<TO>>} -> {Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, st, k), s) == None{} : Maybe<&2, Wk.Out<TO>>} -> P(Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, k, st))) -> P(Op.Got.state(TR, TO, TL, Co.Engine.made(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, s, k))):
  look.case(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, P, Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, st, k), s), s, k, st, {==}, p, q)

# the names that the object o of the def j comes from, and the old ones when j has an object
# already
def From(-R: Data, -O: Data, -L: Data, +o: Wk.Out<O>, +j: List<&2, Word(8n)>, +st: Co.Engine<R, O, L>) -> Co.Picked:
  Co.Picked.adds(Wk.Out.names(O, o), Co.Picked.of(Co.Entry.used(O, Ag.Entry.at(R, O, L, st, j))))

def Homes(~TO: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>) -> List<&2, Nt.Home>:
  hom(Wk.Out.obj(TO, o))

# f: whether these are the names of the homes that o names
def New.if(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, f: Co.Fit, +o: Wk.Out<TO>, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>) -> Co.Picked:
  match f:
    case Co.Fit.all{}:
      From(TR, TO, TL, o, j, st)
    case Co.Fit.own{}:
      Co.Picked.add(j, From(TR, TO, TL, o, j, st))
    case Co.Fit.no{}:
      Co.Homes.names(Homes(~TO, ~hom, o), From(TR, TO, TL, o, j, st))

def Fits(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>) -> Co.Fit:
  Co.Homes.fit(Homes(~TO, ~hom, o), j, From(TR, TO, TL, o, j, st), Co.Fit.all{})

# the names that the def j uses once it has the object o
def New(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>) -> Co.Picked:
  New.if(~TR, ~TO, ~TL, ~hom, Fits(~TR, ~TO, ~TL, ~hom, o, j, st), o, j, st)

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

def new.good.if(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, f: Co.Fit, +o: Wk.Out<TO>, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>) -> St.Good(New.if(~TR, ~TO, ~TL, ~hom, f, o, j, st)):
  match f:
    case Co.Fit.all{}:
      from.good(TR, TO, TL, o, j, st)
    case Co.Fit.own{}:
      St.add.good(j, From(TR, TO, TL, o, j, st), from.good(TR, TO, TL, o, j, st))
    case Co.Fit.no{}:
      homes.good(Homes(~TO, ~hom, o), From(TR, TO, TL, o, j, st), from.good(TR, TO, TL, o, j, st))

def new.good(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>) -> St.Good(New(~TR, ~TO, ~TL, ~hom, o, j, st)):
  new.good.if(~TR, ~TO, ~TL, ~hom, Fits(~TR, ~TO, ~TL, ~hom, o, j, st), o, j, st)

# the engine once it has the object o of the side s of j
def Wide(f: Co.Fit) -> Bool:
  match f:
    case Co.Fit.no{}:
      True{}
    case _:
      False{}

def keep.if(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, f: Co.Fit, +o: Wk.Out<TO>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>) -> {Co.Engine.keep.if(TR, TO, TL, f, From(TR, TO, TL, o, j, st), Homes(~TO, ~hom, o), o, s, j, st) == Co.Engine.keep.of(TR, TO, TL, New.if(~TR, ~TO, ~TL, ~hom, f, o, j, st), Wide(f), o, s, j, st) : Co.Engine<TR, TO, TL>}:
  match f:
    case Co.Fit.all{}:
      {==}
    case Co.Fit.own{}:
      {==}
    case Co.Fit.no{}:
      {==}

def keep.is(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>) -> {Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st) == Co.Engine.keep.of(TR, TO, TL, New(~TR, ~TO, ~TL, ~hom, o, j, st), Wide(Fits(~TR, ~TO, ~TL, ~hom, o, j, st)), o, s, j, st) : Co.Engine<TR, TO, TL>}:
  keep.if(~TR, ~TO, ~TL, ~hom, Fits(~TR, ~TO, ~TL, ~hom, o, j, st), o, s, j, st)

# A request for an object changes the entries and the users alone, and what the engine tells of
# its work
def keep.rest(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, -P: TR -> Nm.Trie<Bk.Def> -> Bd.Known -> Nm.Trie<Co.Picked> -> Data, +o: Wk.Out<TO>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, p: P(Co.Engine.runtime(TR, TO, TL, st), Co.Engine.defs(TR, TO, TL, st), Co.Engine.known(TR, TO, TL, st), Co.Engine.lookers(TR, TO, TL, st))) ->
  P(Co.Engine.runtime(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st)), Co.Engine.defs(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st)), Co.Engine.known(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st)), Co.Engine.lookers(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st))):
  %Equal.sym(Co.Engine<TR, TO, TL>, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), Co.Engine.keep.of(TR, TO, TL, New(~TR, ~TO, ~TL, ~hom, o, j, st), Wide(Fits(~TR, ~TO, ~TL, ~hom, o, j, st)), o, s, j, st), keep.is(~TR, ~TO, ~TL, ~hom, o, s, j, st)) : P(Co.Engine.runtime(TR, TO, TL, _), Co.Engine.defs(TR, TO, TL, _), Co.Engine.known(TR, TO, TL, _), Co.Engine.lookers(TR, TO, TL, _))
  p

def keep.defs(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>) -> {Co.Engine.defs(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st)) == Co.Engine.defs(TR, TO, TL, st) : Nm.Trie<Bk.Def>}:
  keep.rest(~TR, ~TO, ~TL, ~hom, rt => ds => kn => ws => {ds == Co.Engine.defs(TR, TO, TL, st) : Nm.Trie<Bk.Def>}, o, s, j, st, {==})

def made.rest(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, -P: TR -> Nm.Trie<Bk.Def> -> Bd.Known -> Nm.Trie<Co.Picked> -> Data, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, +p: P(Co.Engine.runtime(TR, TO, TL, st), Co.Engine.defs(TR, TO, TL, st), Co.Engine.known(TR, TO, TL, st), Co.Engine.lookers(TR, TO, TL, st))) ->
  P(Co.Engine.runtime(TR, TO, TL, Op.Got.state(TR, TO, TL, Co.Engine.made(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, s, k))), Co.Engine.defs(TR, TO, TL, Op.Got.state(TR, TO, TL, Co.Engine.made(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, s, k))), Co.Engine.known(TR, TO, TL, Op.Got.state(TR, TO, TL, Co.Engine.made(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, s, k))), Co.Engine.lookers(TR, TO, TL, Op.Got.state(TR, TO, TL, Co.Engine.made(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, s, k)))):
  made.case(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, x => P(Co.Engine.runtime(TR, TO, TL, x), Co.Engine.defs(TR, TO, TL, x), Co.Engine.known(TR, TO, TL, x), Co.Engine.lookers(TR, TO, TL, x)), s, k, st, p, +o => f => e => keep.rest(~TR, ~TO, ~TL, ~hom, P, o, s, k, st, p))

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
def sigs.ok(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +k: List<&2, Word(8n)>) -> Ag.Sig.right(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k):
  match h:
    case Nil{}:
      {==}
    case Con{Op.Op.move{+m}, +rest}:
      Mv.move.sigs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), k, sigs.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k))
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = sigs.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k)
      made.rest(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, rt => ds => kn => ws => {Nm.Trie.get(Nv.Sig, k, Bd.Known.sigs(kn)) == Co.Sig.of(Nm.Trie.get(Bk.Def, k, ds)) : Maybe<&2, Nv.Sig>}, s, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      last.case(TR, TO, TL, rt => ds => kn => es => us => ws => {Nm.Trie.get(Nv.Sig, k, Bd.Known.sigs(kn)) == Co.Sig.of(Nm.Trie.get(Bk.Def, k, ds)) : Maybe<&2, Nv.Sig>}, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), pl, la, sigs.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k))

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
def named.ok(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +k: List<&2, Word(8n)>) -> Named(Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), k):
  match h:
    case Nil{}:
      Unit{}
    case Con{Op.Op.move{+m}, +rest}:
      move.named(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), k, named.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k))
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = named.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k)
      made.rest(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, rt => ds => kn => ws => Named(Nm.Trie.get(Bk.Def, k, ds), k), s, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      last.case(TR, TO, TL, rt => ds => kn => es => us => ws => Named(Nm.Trie.get(Bk.Def, k, ds), k), Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), pl, la, named.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k))

# Users
# -----

# the entries that a move leaves: a def that is done again uses its old names and
# those in its term now, any other one the same names as before
def Renewed(-R: Data, -O: Data, -L: Data, +m: Mv.Move, +st: Co.Engine<R, O, L>, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  Co.Picked.names(En.Renewed(O, Mv.Move.defs(R, O, L, m, st), k, Ag.Entry.at(R, O, L, st, k)))

def names.again(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, +m: Mv.Move, +st: Co.Engine<TR, TO, TL>, +k: List<&2, Word(8n)>, i: St.In(Ag.Again(TR, TO, TL, m, st), k)) -> {Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st), k)) == Renewed(TR, TO, TL, m, st, k) : List<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st), k), Co.Entry.bare(TO, Co.Picked.names(En.Renewed(TO, Mv.Move.defs(TR, TO, TL, m, st), k, Nm.Trie.get(Co.Entry<TO>, k, Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, st), Co.Engine.entries(TR, TO, TL, st)))))),
    En.renew.in(TO, Ag.Again(TR, TO, TL, m, st), Mv.Move.defs(TR, TO, TL, m, st), Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, st), Co.Engine.entries(TR, TO, TL, st)), k, i, Ag.again.once(TR, TO, TL, m, st))) : {Co.Entry.names(TO, _) == Renewed(TR, TO, TL, m, st, k) : List<&2, List<&2, Word(8n)>>}
  %En.drop.names(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, st), Co.Engine.entries(TR, TO, TL, st), k) :
    {Co.Entry.names(TO, Co.Entry.bare(TO, Co.Picked.names(En.Renewed(TO, Mv.Move.defs(TR, TO, TL, m, st), k, Nm.Trie.get(Co.Entry<TO>, k, Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, st), Co.Engine.entries(TR, TO, TL, st))))))) == Co.Picked.names(Co.Names.renewed(Nm.Trie.get(Bk.Def, k, Mv.Move.defs(TR, TO, TL, m, st)), _)) : List<&2, List<&2, Word(8n)>>}
  En.bare.names(TO, Co.Picked.names(En.Renewed(TO, Mv.Move.defs(TR, TO, TL, m, st), k, Nm.Trie.get(Co.Entry<TO>, k, Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, st), Co.Engine.entries(TR, TO, TL, st))))))

def entry.stays(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, +m: Mv.Move, +st: Co.Engine<TR, TO, TL>, +k: List<&2, Word(8n)>, o: St.Out(Ag.Again(TR, TO, TL, m, st), k)) -> {Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st), k) == Nm.Trie.get(Co.Entry<TO>, k, Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, st), Co.Engine.entries(TR, TO, TL, st))) : Maybe<&2, Co.Entry<TO>>}:
  En.renew.out(TO, Ag.Again(TR, TO, TL, m, st), Mv.Move.defs(TR, TO, TL, m, st), Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, st), Co.Engine.entries(TR, TO, TL, st)), k, o)

def names.stay(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, +m: Mv.Move, +st: Co.Engine<TR, TO, TL>, +k: List<&2, Word(8n)>, o: St.Out(Ag.Again(TR, TO, TL, m, st), k)) -> {Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st), k)) == Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k)) : List<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st), k), Nm.Trie.get(Co.Entry<TO>, k, Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, st), Co.Engine.entries(TR, TO, TL, st))), entry.stays(~lim, ~TR, ~TO, ~TL, m, st, k, o)) : {Co.Entry.names(TO, _) == Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k)) : List<&2, List<&2, Word(8n)>>}
  En.drop.names(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, st), Co.Engine.entries(TR, TO, TL, st), k)

def users.move(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, b: Bool, +m: Mv.Move, +st: Co.Engine<TR, TO, TL>, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: {Co.Names.has(Ag.Again(TR, TO, TL, m, st), k) == b : Bool}, h: St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st), k)), i),
  ih: St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k)), i) -> {Us.Reg(Co.Engine.users(TR, TO, TL, st), i, k) == True{} : Bool}) -> {Us.Reg(Co.Engine.users(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st)), i, k) == True{} : Bool}:
  match b:
    case True{}:
      En.uses.in(TO, Ag.Again(TR, TO, TL, m, st), Mv.Move.defs(TR, TO, TL, m, st), Co.Engine.entries(TR, TO, TL, st), Co.Engine.users(TR, TO, TL, st), i, k, e, Ag.again.once(TR, TO, TL, m, st), (%names.again(~lim, ~TR, ~TO, ~TL, m, st, k, e) : St.In(_, i); h : St.In(Renewed(TR, TO, TL, m, st, k), i)), ih)
    case False{}:
      En.uses.out(TO, Ag.Again(TR, TO, TL, m, st), Mv.Move.defs(TR, TO, TL, m, st), Co.Engine.entries(TR, TO, TL, st), Co.Engine.users(TR, TO, TL, st), i, k, e, ih((%names.stay(~lim, ~TR, ~TO, ~TL, m, st, k, e) : St.In(_, i); h : St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k)), i))))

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
def Kept(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, s: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>) -> Co.Entry<TO>:
  Co.Entry.with(TO, Maybe.default(&2, Co.Entry<TO>, Ag.Entry.at(TR, TO, TL, st, j), Co.Entry.empty(TO, Nil{})), s, o, Co.Picked.names(New(~TR, ~TO, ~TL, ~hom, o, j, st)))

def kept.here(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>) -> {Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), j) == Some{Kept(~TR, ~TO, ~TL, ~hom, o, s, j, st)} : Maybe<&2, Co.Entry<TO>>}:
  %Equal.sym(Co.Engine<TR, TO, TL>, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), Co.Engine.keep.of(TR, TO, TL, New(~TR, ~TO, ~TL, ~hom, o, j, st), Wide(Fits(~TR, ~TO, ~TL, ~hom, o, j, st)), o, s, j, st), keep.is(~TR, ~TO, ~TL, ~hom, o, s, j, st)) : {Ag.Entry.at(TR, TO, TL, _, j) == Some{Kept(~TR, ~TO, ~TL, ~hom, o, s, j, st)} : Maybe<&2, Co.Entry<TO>>}
  Np.get.same(Co.Entry<TO>, j, Some{Kept(~TR, ~TO, ~TL, ~hom, o, s, j, st)}, Co.Engine.entries(TR, TO, TL, st))

def kept.other(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), k) == Ag.Entry.at(TR, TO, TL, st, k) : Maybe<&2, Co.Entry<TO>>}:
  %Equal.sym(Co.Engine<TR, TO, TL>, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), Co.Engine.keep.of(TR, TO, TL, New(~TR, ~TO, ~TL, ~hom, o, j, st), Wide(Fits(~TR, ~TO, ~TL, ~hom, o, j, st)), o, s, j, st), keep.is(~TR, ~TO, ~TL, ~hom, o, s, j, st)) : {Ag.Entry.at(TR, TO, TL, _, k) == Ag.Entry.at(TR, TO, TL, st, k) : Maybe<&2, Co.Entry<TO>>}
  Np.get.other(Co.Entry<TO>, k, j, Some{Kept(~TR, ~TO, ~TL, ~hom, o, s, j, st)}, Co.Engine.entries(TR, TO, TL, st), Np.name.sym(j, k, n))

def kept.names(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>) -> {Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), j)) == Co.Picked.names(New(~TR, ~TO, ~TL, ~hom, o, j, st)) : List<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), j), Some{Kept(~TR, ~TO, ~TL, ~hom, o, s, j, st)}, kept.here(~TR, ~TO, ~TL, ~hom, o, s, j, st)) : {Co.Entry.names(TO, _) == Co.Picked.names(New(~TR, ~TO, ~TL, ~hom, o, j, st)) : List<&2, List<&2, Word(8n)>>}
  with.names(TO, Maybe.default(&2, Co.Entry<TO>, Ag.Entry.at(TR, TO, TL, st, j), Co.Entry.empty(TO, Nil{})), s, o, Co.Picked.names(New(~TR, ~TO, ~TL, ~hom, o, j, st)))

def kept.users(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>) -> {Co.Engine.users(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st)) == Co.Users.move(Co.Picked.of(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, j))), New(~TR, ~TO, ~TL, ~hom, o, j, st), j, Co.Engine.users(TR, TO, TL, st)) : Nm.Trie<List<&2, List<&2, Word(8n)>>>}:
  %Equal.sym(Co.Engine<TR, TO, TL>, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), Co.Engine.keep.of(TR, TO, TL, New(~TR, ~TO, ~TL, ~hom, o, j, st), Wide(Fits(~TR, ~TO, ~TL, ~hom, o, j, st)), o, s, j, st), keep.is(~TR, ~TO, ~TL, ~hom, o, s, j, st)) : {Co.Engine.users(TR, TO, TL, _) == Co.Users.move(Co.Picked.of(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, j))), New(~TR, ~TO, ~TL, ~hom, o, j, st), j, Co.Engine.users(TR, TO, TL, st)) : Nm.Trie<List<&2, List<&2, Word(8n)>>>}
  {==}

def users.keep(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, b: Bool, +o: Wk.Out<TO>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, h: St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), k)), i),
  ih: St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k)), i) -> {Us.Reg(Co.Engine.users(TR, TO, TL, st), i, k) == True{} : Bool}) -> {Us.Reg(Co.Engine.users(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st)), i, k) == True{} : Bool}:
  match b:
    case True{}:
      +q = Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e))
      %Np.name.eq(j, k, e) : {Us.Reg(Co.Engine.users(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st)), i, _) == True{} : Bool}
      %Equal.sym(Nm.Trie<List<&2, List<&2, Word(8n)>>>, Co.Engine.users(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st)), Co.Users.move(Co.Picked.of(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, j))), New(~TR, ~TO, ~TL, ~hom, o, j, st), j, Co.Engine.users(TR, TO, TL, st)), kept.users(~TR, ~TO, ~TL, ~hom, o, s, j, st)) : {Us.Reg(_, i, j) == True{} : Bool}
      Us.move.here(Co.Picked.of(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, j))), New(~TR, ~TO, ~TL, ~hom, o, j, st), j, Co.Engine.users(TR, TO, TL, st), i, St.of.good(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, j))), new.good(~TR, ~TO, ~TL, ~hom, o, j, st), (%kept.names(~TR, ~TO, ~TL, ~hom, o, s, j, st) : St.In(_, i); (%q : St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), _)), i); h : St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), j)), i)) : St.In(Co.Picked.names(New(~TR, ~TO, ~TL, ~hom, o, j, st)), i)), x => (%q : {Us.Reg(Co.Engine.users(TR, TO, TL, st), i, _) == True{} : Bool}; ih((%Np.name.eq(j, k, e) : St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, _)), i); St.of.inv(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, j)), i, x) : St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k)), i))) : {Us.Reg(Co.Engine.users(TR, TO, TL, st), i, j) == True{} : Bool}))
    case False{}:
      %Equal.sym(Nm.Trie<List<&2, List<&2, Word(8n)>>>, Co.Engine.users(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st)), Co.Users.move(Co.Picked.of(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, j))), New(~TR, ~TO, ~TL, ~hom, o, j, st), j, Co.Engine.users(TR, TO, TL, st)), kept.users(~TR, ~TO, ~TL, ~hom, o, s, j, st)) : {Us.Reg(_, i, k) == True{} : Bool}
      Us.move.other(Co.Picked.of(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, j))), New(~TR, ~TO, ~TL, ~hom, o, j, st), j, Co.Engine.users(TR, TO, TL, st), i, k, e, ih((%kept.other(~TR, ~TO, ~TL, ~hom, o, s, j, st, k, e) : St.In(Co.Entry.names(TO, _), i); h : St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k)), i))))

# FACT: a def is among the users of each name that it uses
def users.ok(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, u: St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), i)) -> {Us.Reg(Co.Engine.users(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), i, k) == True{} : Bool}:
  match h:
    case Nil{}:
      u
    case Con{Op.Op.move{+m}, +rest}:
      users.move(~lim, ~TR, ~TO, ~TL, Co.Names.has(Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)), k), m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), k, i, {==}, u, x => users.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k, i, x))
    case Con{Op.Op.made{+s, +j}, +rest}:
      made.case(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st => St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k)), i) -> {Us.Reg(Co.Engine.users(TR, TO, TL, st), i, k) == True{} : Bool}, s, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), x => users.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k, i, x), +o => f => e => x => users.keep(~TR, ~TO, ~TL, ~hom, Sd.Name.is_eq(j, k), o, s, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), k, i, {==}, x, y => users.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k, i, y)))(u)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      last.case(TR, TO, TL, rt => ds => kn => es => us => ws => St.In(Co.Entry.names(TO, Nm.Trie.get(Co.Entry<TO>, k, es)), i) -> {Us.Reg(us, i, k) == True{} : Bool}, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), pl, la, x => users.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k, i, x))(u)
