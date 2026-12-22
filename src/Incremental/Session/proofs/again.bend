# The engine: which defs a move does again
# ========================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg
import ./sets.bend as St
import ./users.bend as Us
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

def Again(+m: Mv.Move, +st: Eg.Engine) -> List<&2, List<&2, Word(8n)>>:
  Eg.Engine.again(Found(m, st), st)

def Redone(+m: Mv.Move, +st: Eg.Engine) -> Eg.Ifaces:
  Eg.Ifaces.redo(Again(m, st), Eg.Engine.defs(st), Mv.Move.defs(m, st), Mv.Move.sigs(m, st), Eg.Diff.sigs(Found(m, st)), Eg.Ifaces{Ifs(st), Nil{}})

def Dropped(+m: Mv.Move, +st: Eg.Engine) -> List<&2, List<&2, Word(8n)>>:
  Eg.Picked.names(Eg.Users.all(Eg.Ifaces.changed(Redone(m, st)), Eg.Engine.users(st), Eg.Picked.empty()))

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

def inner.good(+m: Mv.Move, +st: Eg.Engine) -> St.Good(Eg.Users.all(Df.Ss(Found(m, st)), Eg.Engine.users(st), Eg.Diff.defs(Found(m, st)))):
  Us.all.good(Df.Ss(Found(m, st)), Eg.Engine.users(st), Eg.Diff.defs(Found(m, st)), K.p2.fst(St.Good(Eg.Diff.defs(Found(m, st))), St.Good(Eg.Diff.sigs(Found(m, st))), found.goods(m, st)))

def again.once(+m: Mv.Move, +st: Eg.Engine) -> St.Once(Again(m, st)):
  St.picked.once(Eg.Users.all(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Eg.Users.all(Df.Ss(Found(m, st)), Eg.Engine.users(st), Eg.Diff.defs(Found(m, st)))),
    Us.all.good(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Eg.Users.all(Df.Ss(Found(m, st)), Eg.Engine.users(st), Eg.Diff.defs(Found(m, st))), inner.good(m, st)))

# a def that is another one
def again.def(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, h: St.In(Df.Ds(Found(m, st)), k)) -> St.In(Again(m, st), k):
  Us.all.keep(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Eg.Users.all(Df.Ss(Found(m, st)), Eg.Engine.users(st), Eg.Diff.defs(Found(m, st))), k,
    Us.all.keep(Df.Ss(Found(m, st)), Eg.Engine.users(st), Eg.Diff.defs(Found(m, st)), k, h))

# a def that looks at one
def again.look(+m: Mv.Move, +st: Eg.Engine, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: St.In(Df.Ds(Found(m, st)), i), +r: {Us.Reg(Eg.Engine.lookers(st), i, k) == True{} : Bool}) -> St.In(Again(m, st), k):
  Us.all.here(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Eg.Users.all(Df.Ss(Found(m, st)), Eg.Engine.users(st), Eg.Diff.defs(Found(m, st))), i, k, inner.good(m, st), h, r)

# a def that uses one with another signature
def again.sig(+m: Mv.Move, +st: Eg.Engine, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: St.In(Df.Ss(Found(m, st)), i), +r: {Us.Reg(Eg.Engine.users(st), i, k) == True{} : Bool}) -> St.In(Again(m, st), k):
  Us.all.keep(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Eg.Users.all(Df.Ss(Found(m, st)), Eg.Engine.users(st), Eg.Diff.defs(Found(m, st))), k,
    Us.all.here(Df.Ss(Found(m, st)), Eg.Engine.users(st), Eg.Diff.defs(Found(m, st)), i, k, K.p2.fst(St.Good(Eg.Diff.defs(Found(m, st))), St.Good(Eg.Diff.sigs(Found(m, st))), found.goods(m, st)), h, r))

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
