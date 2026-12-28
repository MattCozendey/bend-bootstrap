# The engine: which defs a move does again
# ========================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg
import ./sets.bend as St
import ./users.bend as Us
import ./picks.bend as Pk
import ./moves.bend as Mv
import ./diff.bend as Df

# Words
# -----

# the def k of an engine, its signatures and Iface, and what it keeps of k
def Def.at(st: Eg.Engine, +k: List<&2, Word(8n)>) -> Maybe<&2, Bk.Def>:
  Nm.Trie.get(Bk.Def, k, Eg.Engine.defs(st))

def Sigs(st: Eg.Engine) -> Nm.Trie<Nv.Sig>:
  Bd.Known.sigs(Eg.Engine.known(st))

def Ifs(st: Eg.Engine) -> Nm.Trie<Bd.Iface>:
  Bd.Known.ifaces(Eg.Engine.known(st))

def Entry.at(st: Eg.Engine, +k: List<&2, Word(8n)>) -> Maybe<&2, Eg.Entry>:
  Nm.Trie.get(Eg.Entry, k, Eg.Engine.entries(st))

# what the move m of st finds: the names that differ, the defs that it does again,
# the Iface, and the defs whose objects it drops
def Diff0() -> Eg.Diff:
  Eg.Diff{Eg.Picked.empty(), Eg.Picked.empty()}

def Found(+m: Mv.Move, +st: Eg.Engine) -> Eg.Diff:
  Eg.Diff.of(Mv.Move.names(m, st), Eg.Engine.defs(st), Sigs(st), Mv.Move.defs(m, st), Mv.Move.sigs(m, st), Diff0())

# what our solver says of the defs after the move, and whether it said so before
def Answer(+m: Mv.Move, +st: Eg.Engine) -> Eg.Answer:
  Eg.Facts.move(Eg.Types.same(Mv.Move.names(m, st), Eg.Engine.types(st), Mv.Move.types(m, st)), Mv.Move.names(m, st), Mv.Move.types(m, st), Bd.Known.found(Eg.Engine.known(st)), Eg.Facts.kept(Eg.Engine.facts(st)))

def Fd(+m: Mv.Move, +st: Eg.Engine) -> Bool:
  Eg.Answer.fd(Answer(m, st))

def Same(+m: Mv.Move, +st: Eg.Engine) -> Bool:
  Nt.Bool.is_eq(Fd(m, st), Bd.Known.found(Eg.Engine.known(st)))

# the defs that the edit itself makes to do again
def Inside(+m: Mv.Move, +st: Eg.Engine) -> List<&2, List<&2, Word(8n)>>:
  Eg.Engine.again(Found(m, st), st)

def Again(+m: Mv.Move, +st: Eg.Engine) -> List<&2, List<&2, Word(8n)>>:
  Eg.Engine.redo(Same(m, st), Inside(m, st), st, Mv.Move.defs(m, st))

def Redone(+m: Mv.Move, +st: Eg.Engine) -> Eg.Ifaces:
  Eg.Ifaces.redo(Again(m, st), Eg.Engine.defs(st), Mv.Move.defs(m, st), Fd(m, st), Same(m, st), Mv.Move.sigs(m, st), Eg.Diff.sigs(Found(m, st)), Eg.Ifaces{Ifs(st), Nil{}})

# the defs that use a name with another Iface
def Marked(+m: Mv.Move, +st: Eg.Engine) -> List<&2, List<&2, Word(8n)>>:
  Eg.Picked.names(Eg.Users.all(Eg.Ifaces.changed(Redone(m, st)), Eg.Engine.users(st), Eg.Picked.empty()))

def Dropped(+m: Mv.Move, +st: Eg.Engine) -> List<&2, List<&2, Word(8n)>>:
  Eg.Names.dropped(Eg.Engine.is_wide(st), Marked(m, st), Eg.Ifaces.changed(Redone(m, st)), Eg.Engine.entries(st))

# b is no, since it would make c yes
def not.in(b: Bool, -c: Bool, f: {b == True{} : Bool} -> {c == True{} : Bool}, o: {c == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Df.no.both({True{} == False{} : Bool}, c, f({==}), o)
    case False{}:
      {==}

# The defs that are done again
# ----------------------------

def found.goods(+m: Mv.Move, +st: Eg.Engine) -> Df.Goods(Found(m, st)):
  Df.of.goods(Mv.Move.names(m, st), Eg.Engine.defs(st), Sigs(st), Mv.Move.defs(m, st), Mv.Move.sigs(m, st), Diff0(), Tuple{St.good.empty(), St.good.empty()})

# the defs with another def, and then those that name one with another signature
def Inner(+m: Mv.Move, +st: Eg.Engine) -> Eg.Picked:
  Eg.Picked.calls(Eg.Picked.names(Eg.Users.all(Df.Ss(Found(m, st)), Eg.Engine.users(st), Eg.Picked.empty())), Eg.Diff.sigs(Found(m, st)), Eg.Engine.defs(st), Eg.Diff.defs(Found(m, st)))

def defs.good(+m: Mv.Move, +st: Eg.Engine) -> St.Good(Eg.Diff.defs(Found(m, st))):
  K.p2.fst(St.Good(Eg.Diff.defs(Found(m, st))), St.Good(Eg.Diff.sigs(Found(m, st))), found.goods(m, st))

def sigs.good(+m: Mv.Move, +st: Eg.Engine) -> St.Good(Eg.Diff.sigs(Found(m, st))):
  K.p2.snd(St.Good(Eg.Diff.defs(Found(m, st))), St.Good(Eg.Diff.sigs(Found(m, st))), found.goods(m, st))

def inner.good(+m: Mv.Move, +st: Eg.Engine) -> St.Good(Inner(m, st)):
  Pk.calls.good(Eg.Picked.names(Eg.Users.all(Df.Ss(Found(m, st)), Eg.Engine.users(st), Eg.Picked.empty())), Eg.Diff.sigs(Found(m, st)), Eg.Engine.defs(st), Eg.Diff.defs(Found(m, st)), defs.good(m, st))

def inside.once(+m: Mv.Move, +st: Eg.Engine) -> St.Once(Inside(m, st)):
  +ks = Eg.Picked.names(Eg.Users.all(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Eg.Picked.empty()))
  St.picked.once(Eg.Picked.looks(ks, Eg.Diff.defs(Found(m, st)), Eg.Engine.defs(st), Inner(m, st)), Pk.looks.good(ks, Eg.Diff.defs(Found(m, st)), Eg.Engine.defs(st), Inner(m, st), inner.good(m, st)))

# the names that are done again, each once, and a name of js among them
def redo.once(b: Bool, +js: List<&2, List<&2, Word(8n)>>, +st: Eg.Engine, +ds: Nm.Trie<Bk.Def>, u: St.Once(js)) -> St.Once(Eg.Engine.redo(b, js, st, ds)):
  match b:
    case True{}:
      u
    case False{}:
      St.picked.once(Eg.Picked.adds(Eg.Trie.names(Bk.Def, ds, Eg.Trie.names(Bk.Def, Eg.Engine.defs(st), Nil{})), Eg.Picked.of(js)),
        St.adds.good(Eg.Trie.names(Bk.Def, ds, Eg.Trie.names(Bk.Def, Eg.Engine.defs(st), Nil{})), Eg.Picked.of(js), St.of.good(js)))

def redo.keep(b: Bool, +js: List<&2, List<&2, Word(8n)>>, +st: Eg.Engine, +ds: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, h: St.In(js, k)) -> St.In(Eg.Engine.redo(b, js, st, ds), k):
  match b:
    case True{}:
      h
    case False{}:
      St.adds.keep(Eg.Trie.names(Bk.Def, ds, Eg.Trie.names(Bk.Def, Eg.Engine.defs(st), Nil{})), Eg.Picked.of(js), k, St.of.here(js, k, h))

def again.once(+m: Mv.Move, +st: Eg.Engine) -> St.Once(Again(m, st)):
  redo.once(Same(m, st), Inside(m, st), st, Mv.Move.defs(m, st), inside.once(m, st))

def inside.again(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, h: St.In(Inside(m, st), k)) -> St.In(Again(m, st), k):
  redo.keep(Same(m, st), Inside(m, st), st, Mv.Move.defs(m, st), k, h)

# a def that is another one
def inside.def(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, h: St.In(Df.Ds(Found(m, st)), k)) -> St.In(Inside(m, st), k):
  Pk.looks.keep(Eg.Picked.names(Eg.Users.all(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Eg.Picked.empty())), Eg.Diff.defs(Found(m, st)), Eg.Engine.defs(st), Inner(m, st), k,
    Pk.calls.keep(Eg.Picked.names(Eg.Users.all(Df.Ss(Found(m, st)), Eg.Engine.users(st), Eg.Picked.empty())), Eg.Diff.sigs(Found(m, st)), Eg.Engine.defs(st), Eg.Diff.defs(Found(m, st)), k, h))

def again.def(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, h: St.In(Df.Ds(Found(m, st)), k)) -> St.In(Again(m, st), k):
  inside.again(m, st, k, inside.def(m, st, k, h))

def picked.in(+s: Eg.Picked, +i: List<&2, Word(8n)>, g: St.Good(s), h: St.In(Eg.Picked.names(s), i)) -> {Eg.Picked.has(s, i) == True{} : Bool}:
  Equal.trans(Bool, Eg.Picked.has(s, i), Eg.Names.has(Eg.Picked.names(s), i), True{}, St.picked.has(s, i, g), h)

# a def that looks at one
def inside.look(+m: Mv.Move, +st: Eg.Engine, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h: St.In(Df.Ds(Found(m, st)), i), p: St.In(Eg.Prims.names(Eg.Engine.defs(st), k), i), +r: {Us.Reg(Eg.Engine.lookers(st), i, k) == True{} : Bool}) -> St.In(Inside(m, st), k):
  Pk.looks.here(Eg.Picked.names(Eg.Users.all(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Eg.Picked.empty())), Eg.Diff.defs(Found(m, st)), Eg.Engine.defs(st), Inner(m, st), k, inner.good(m, st),
    Us.all.here(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Eg.Picked.empty(), i, k, St.good.empty(), h, r),
    Pk.misses.no(Eg.Prims.names(Eg.Engine.defs(st), k), Eg.Diff.defs(Found(m, st)), i, p, picked.in(Eg.Diff.defs(Found(m, st)), i, defs.good(m, st), h)))

def again.look(+m: Mv.Move, +st: Eg.Engine, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h: St.In(Df.Ds(Found(m, st)), i), p: St.In(Eg.Prims.names(Eg.Engine.defs(st), k), i), +r: {Us.Reg(Eg.Engine.lookers(st), i, k) == True{} : Bool}) -> St.In(Again(m, st), k):
  inside.again(m, st, k, inside.look(m, st, i, k, h, p, r))

# a def that names one with another signature
def inside.sig(+m: Mv.Move, +st: Eg.Engine, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h: St.In(Df.Ss(Found(m, st)), i), p: St.In(Eg.Def.names(Def.at(st, k)), i), +r: {Us.Reg(Eg.Engine.users(st), i, k) == True{} : Bool}) -> St.In(Inside(m, st), k):
  Pk.looks.keep(Eg.Picked.names(Eg.Users.all(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Eg.Picked.empty())), Eg.Diff.defs(Found(m, st)), Eg.Engine.defs(st), Inner(m, st), k,
    Pk.calls.here(Eg.Picked.names(Eg.Users.all(Df.Ss(Found(m, st)), Eg.Engine.users(st), Eg.Picked.empty())), Eg.Diff.sigs(Found(m, st)), Eg.Engine.defs(st), Eg.Diff.defs(Found(m, st)), k, defs.good(m, st),
      Us.all.here(Df.Ss(Found(m, st)), Eg.Engine.users(st), Eg.Picked.empty(), i, k, St.good.empty(), h, r),
      Pk.misses.no(Eg.Def.names(Def.at(st, k)), Eg.Diff.sigs(Found(m, st)), i, p, picked.in(Eg.Diff.sigs(Found(m, st)), i, sigs.good(m, st), h))))

def again.sig(+m: Mv.Move, +st: Eg.Engine, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h: St.In(Df.Ss(Found(m, st)), i), p: St.In(Eg.Def.names(Def.at(st, k)), i), +r: {Us.Reg(Eg.Engine.users(st), i, k) == True{} : Bool}) -> St.In(Again(m, st), k):
  inside.again(m, st, k, inside.sig(m, st, i, k, h, p, r))

# What stays the same
# -------------------

def def.stays.if(b: Bool, +m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, e: {Eg.Names.has(Mv.Move.names(m, st), k) == b : Bool}, o: St.Out(Df.Ds(Found(m, st)), k)) -> {Def.at(st, k) == Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, st)) : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      Df.of.def(Mv.Move.names(m, st), Eg.Engine.defs(st), Sigs(st), Mv.Move.defs(m, st), Mv.Move.sigs(m, st), Diff0(), k, Tuple{St.good.empty(), St.good.empty()}, e, o)
    case False{}:
      Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, st)), Def.at(st, k), Mv.move.out(m, st, k, e))

# FACT: a def that is not found to differ is the same
def def.stays(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, o: St.Out(Df.Ds(Found(m, st)), k)) -> {Def.at(st, k) == Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, st)) : Maybe<&2, Bk.Def>}:
  def.stays.if(Eg.Names.has(Mv.Move.names(m, st), k), m, st, k, {==}, o)

# whether the signature of k is the one of its def
def Sig.right(st: Eg.Engine, k: List<&2, Word(8n)>) -> Data:
  +s = st
  +j = k
  {Nm.Trie.get(Nv.Sig, j, Sigs(s)) == Eg.Sig.of(Def.at(s, j)) : Maybe<&2, Nv.Sig>}

def sig.stays.if(b: Bool, +m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, +e: {Eg.Names.has(Mv.Move.names(m, st), k) == b : Bool}, o: St.Out(Df.Ss(Found(m, st)), k), +h: Sig.right(st, k)) ->
  {Nm.Trie.get(Nv.Sig, k, Sigs(st)) == Nm.Trie.get(Nv.Sig, k, Mv.Move.sigs(m, st)) : Maybe<&2, Nv.Sig>}:
  match b:
    case True{}:
      Df.of.sig(Mv.Move.names(m, st), Eg.Engine.defs(st), Sigs(st), Mv.Move.defs(m, st), Mv.Move.sigs(m, st), Diff0(), k, Tuple{St.good.empty(), St.good.empty()}, e, o, h, Mv.move.sigs(m, st, k, h))
    case False{}:
      %Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Mv.Move.sigs(m, st)), Eg.Sig.of(Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, st))), Mv.move.sigs(m, st, k, h)) : {Nm.Trie.get(Nv.Sig, k, Sigs(st)) == _ : Maybe<&2, Nv.Sig>}
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, st)), Def.at(st, k), Mv.move.out(m, st, k, e)) : {Nm.Trie.get(Nv.Sig, k, Sigs(st)) == Eg.Sig.of(_) : Maybe<&2, Nv.Sig>}
      h

# FACT: and so is a signature
def sig.stays(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, o: St.Out(Df.Ss(Found(m, st)), k), +h: Sig.right(st, k)) -> {Nm.Trie.get(Nv.Sig, k, Sigs(st)) == Nm.Trie.get(Nv.Sig, k, Mv.Move.sigs(m, st)) : Maybe<&2, Nv.Sig>}:
  sig.stays.if(Eg.Names.has(Mv.Move.names(m, st), k), m, st, k, {==}, o, h)
