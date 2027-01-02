# The engine: which defs a move does again
# ========================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Build/impl.bend as Bd
import ../impl.bend as Eg
import ./sets.bend as St
import ./users.bend as Us
import ./picks.bend as Pk
import ./moves.bend as Mv
import ./diff.bend as Df
import ./ifaces.bend as If
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/bools.bend as Bo
import ./tables.bend as Stables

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

def used.at(st2: Eg.Engine, k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  Eg.Entry.used(Entry.at(st2, k))


# what the move m of st finds: the names that differ, the defs that it does again,
# the Iface, and the defs whose objects it drops
def Diff0() -> Eg.Diff:
  Eg.Diff{Eg.Picked.empty(), Eg.Picked.empty()}

def Found(+m: Mv.Move, +st: Eg.Engine) -> Eg.Diff:
  Eg.Diff.of(Mv.Move.names(m, st), Eg.Engine.defs(st), Sigs(st), Mv.Move.defs(m, st), Mv.Move.sigs(m, st), Diff0())

def Fd(+m: Mv.Move, +st: Eg.Engine) -> Bool:
  Eg.Answer.fd(Eg.Facts.move(Eg.Types.same(Mv.Move.names(m, st), Eg.Engine.types(st), Mv.Move.types(m, st)), Mv.Move.names(m, st), Mv.Move.types(m, st), Bd.Known.found(Eg.Engine.known(st)), Eg.Facts.kept(Eg.Engine.facts(st))))

def Same(+m: Mv.Move, +st: Eg.Engine) -> Bool:
  Sd.Bool.is_eq(Fd(m, st), Bd.Known.found(Eg.Engine.known(st)))

# the defs that the edit itself makes to do again
def Inside(+m: Mv.Move, +st: Eg.Engine) -> List<&2, List<&2, Word(8n)>>:
  Eg.Engine.again(Found(m, st), st)

def Again(+m: Mv.Move, +st: Eg.Engine) -> List<&2, List<&2, Word(8n)>>:
  Eg.Engine.redo(Same(m, st), Inside(m, st), st, Mv.Move.defs(m, st))

def Redone(+m: Mv.Move, +st: Eg.Engine) -> Eg.Ifaces:
  Eg.Ifaces.redo(Again(m, st), Eg.Engine.defs(st), Mv.Move.defs(m, st), Fd(m, st), Same(m, st), Mv.Move.sigs(m, st), Eg.Diff.sigs(Found(m, st)), Eg.Ifaces{Ifs(st), Nil{}})

def changed.Redone(m: Mv.Move, st: Eg.Engine) -> List<&2, List<&2, Word(8n)>>:
  Eg.Ifaces.changed(Redone(m, st))


# the defs that use a name with another Iface
def Marked(+m: Mv.Move, +st: Eg.Engine) -> List<&2, List<&2, Word(8n)>>:
  Eg.Picked.names(Eg.Users.all(changed.Redone(m, st), Eg.Engine.users(st), Eg.Picked.empty()))

def Dropped(+m: Mv.Move, +st: Eg.Engine) -> List<&2, List<&2, Word(8n)>>:
  Eg.Names.dropped(Eg.Engine.is_wide(st), Marked(m, st), changed.Redone(m, st), Eg.Engine.entries(st))

def get.drop(k: List<&2, Word(8n)>, m: Mv.Move, +st: Eg.Engine) -> Maybe<&2, (Eg.Entry)>:
  Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Dropped(m, st), Eg.Engine.entries(st)))


# The defs that are done again
# ----------------------------

def found.goods(+m: Mv.Move, +st: Eg.Engine) -> Df.Goods(Found(m, st)):
  Df.of.goods(Mv.Move.names(m, st), Eg.Engine.defs(st), Sigs(st), Mv.Move.defs(m, st), Mv.Move.sigs(m, st), Diff0(), Tuple{St.good.empty(), St.good.empty()})

# the defs with another def, and then those that name one with another signature
def Inner(+m: Mv.Move, +st: Eg.Engine) -> Eg.Picked:
  Eg.Picked.calls(Eg.Picked.names(Eg.Users.all(Df.Ss(Found(m, st)), Eg.Engine.users(st), Eg.Picked.empty())), Eg.Diff.sigs(Found(m, st)), Eg.Engine.defs(st), Eg.Diff.defs(Found(m, st)))

def defs.good(+m: Mv.Move, +st: Eg.Engine) -> St.Good(Eg.Diff.defs(Found(m, st))):
  K1.p2.fst(St.Good(Eg.Diff.defs(Found(m, st))), St.Good(Eg.Diff.sigs(Found(m, st))), found.goods(m, st))

def sigs.good(+m: Mv.Move, +st: Eg.Engine) -> St.Good(Eg.Diff.sigs(Found(m, st))):
  K1.p2.snd(St.Good(Eg.Diff.defs(Found(m, st))), St.Good(Eg.Diff.sigs(Found(m, st))), found.goods(m, st))

def inner.good(+m: Mv.Move, +st: Eg.Engine) -> St.Good(Inner(m, st)):
  Pk.calls.good(Eg.Picked.names(Eg.Users.all(Df.Ss(Found(m, st)), Eg.Engine.users(st), Eg.Picked.empty())), Eg.Diff.sigs(Found(m, st)), Eg.Engine.defs(st), Eg.Diff.defs(Found(m, st)), defs.good(m, st))

def again.once(+m: Mv.Move, +st: Eg.Engine) -> St.Once(Again(m, st)):
  +t1 = Eg.Trie.names(Bk.Def, Mv.Move.defs(m, st), Eg.Trie.names(Bk.Def, Eg.Engine.defs(st), Nil{}))
  By.bool(Same(m, st), b => St.Once(Eg.Engine.redo(b, Inside(m, st), st, Mv.Move.defs(m, st))), (+ks = Eg.Picked.names(Eg.Users.all(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Eg.Picked.empty())); St.picked.once(Eg.Picked.looks(ks, Eg.Diff.defs(Found(m, st)), Eg.Engine.defs(st), Inner(m, st)), Pk.looks.good(ks, Eg.Diff.defs(Found(m, st)), Eg.Engine.defs(st), Inner(m, st), inner.good(m, st)))), St.picked.once(Eg.Picked.adds(t1, Eg.Picked.of(Inside(m, st))), St.adds.good(t1, Eg.Picked.of(Inside(m, st)), St.of.good(Inside(m, st)))))

def inside.again(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, +h: St.In(Inside(m, st), k)) -> St.In(Again(m, st), k):
  By.bool(Same(m, st), b => St.In(Eg.Engine.redo(b, Inside(m, st), st, Mv.Move.defs(m, st)), k), h, St.adds.keep(Eg.Trie.names(Bk.Def, Mv.Move.defs(m, st), Eg.Trie.names(Bk.Def, Eg.Engine.defs(st), Nil{})), Eg.Picked.of(Inside(m, st)), k, St.of.here(Inside(m, st), k, h)))

def again.def(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, h: St.In(Df.Ds(Found(m, st)), k)) -> St.In(Again(m, st), k):
  inside.again(m, st, k, Pk.looks.keep(Eg.Picked.names(Eg.Users.all(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Eg.Picked.empty())), Eg.Diff.defs(Found(m, st)), Eg.Engine.defs(st), Inner(m, st), k, Pk.calls.keep(Eg.Picked.names(Eg.Users.all(Df.Ss(Found(m, st)), Eg.Engine.users(st), Eg.Picked.empty())), Eg.Diff.sigs(Found(m, st)), Eg.Engine.defs(st), Eg.Diff.defs(Found(m, st)), k, h)))

def picked.in(+s: Eg.Picked, +i: List<&2, Word(8n)>, g: St.Good(s), h: St.In(Eg.Picked.names(s), i)) -> K1.Yes(Eg.Picked.has(s, i)):
  %h : {Eg.Picked.has(s, i) == _ : Bool}
  St.picked.has(s, i, g)

# FACT: a def that is not found to differ is the same
def def.stays(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, o: St.Out(Df.Ds(Found(m, st)), k)) -> {Def.at(st, k) == Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, st)) : Maybe<&2, Bk.Def>}:
  -t1 = Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, st))
  By.bool.of(Sd.Names.has(Mv.Move.names(m, st), k), b => {Def.at(st, k) == t1 : Maybe<&2, Bk.Def>}, e => Df.of.def(Mv.Move.names(m, st), Eg.Engine.defs(st), Sigs(st), Mv.Move.defs(m, st), Mv.Move.sigs(m, st), Diff0(), k, Tuple{St.good.empty(), St.good.empty()}, e, o), e => Equal.sym(Maybe<&2, Bk.Def>, t1, Def.at(st, k), Mv.move.out(m, st, k, e)))

# whether the signature of k is the one of its def
def Sig.right(st: Eg.Engine, k: List<&2, Word(8n)>) -> Data:
  +s = st
  +j = k
  {Nm.Trie.get(Nv.Sig, j, Sigs(s)) == Eg.Sig.of(Def.at(s, j)) : Maybe<&2, Nv.Sig>}

# FACT: and so is a signature
def sig.stays(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, o: St.Out(Df.Ss(Found(m, st)), k), +h: Sig.right(st, k)) -> {Nm.Trie.get(Nv.Sig, k, Sigs(st)) == Nm.Trie.get(Nv.Sig, k, Mv.Move.sigs(m, st)) : Maybe<&2, Nv.Sig>}:
  -t3 = Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, st))
  -t2 = Nm.Trie.get(Nv.Sig, k, Mv.Move.sigs(m, st))
  -t1 = Nm.Trie.get(Nv.Sig, k, Sigs(st))
  By.bool.of(Sd.Names.has(Mv.Move.names(m, st), k), b => {t1 == t2 : Maybe<&2, Nv.Sig>}, +e => Df.of.sig(Mv.Move.names(m, st), Eg.Engine.defs(st), Sigs(st), Mv.Move.defs(m, st), Mv.Move.sigs(m, st), Diff0(), k, Tuple{St.good.empty(), St.good.empty()}, e, o, h, Mv.move.sigs(m, st, k, h)), e => (%Equal.sym(Maybe<&2, Nv.Sig>, t2, Eg.Sig.of(t3), Mv.move.sigs(m, st, k, h)) : {t1 == _ : Maybe<&2, Nv.Sig>}; %Equal.sym(Maybe<&2, Bk.Def>, t3, Def.at(st, k), Mv.move.out(m, st, k, e)) : {t1 == Eg.Sig.of(_) : Maybe<&2, Nv.Sig>}; h))

# a name that is not among those of a trie has no value there

# the names of both books, when all are done again
def All(+m: Mv.Move, +st: Eg.Engine) -> List<&2, List<&2, Word(8n)>>:
  Eg.Trie.names(Bk.Def, Mv.Move.defs(m, st), Eg.Trie.names(Bk.Def, Eg.Engine.defs(st), Nil{}))

# a def that is not done again has no def before, when the answer of our solver changed
def none.before(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, o: St.Out(Eg.Engine.redo(False{}, Inside(m, st), st, Mv.Move.defs(m, st)), k)) -> {Def.at(st, k) == None{} : Maybe<&2, Bk.Def>}:
  Np.to.get(Bk.Def, x2 => {x2 == None{} : Maybe<&2, Bk.Def>}, k, Eg.Engine.defs(st), Stables.find.none(Bk.Def, Eg.Engine.defs(st), Nil{}, Nm.Name.hash(k), Nm.Name.hash(k), k, Stables.trie.after(Bk.Def, Mv.Move.defs(m, st), Eg.Trie.names(Bk.Def, Eg.Engine.defs(st), Nil{}), k, Bo.not.in(Sd.Names.has(All(m, st), k), Sd.Names.has(Eg.Engine.redo(False{}, Inside(m, st), st, Mv.Move.defs(m, st)), k), x => St.adds.here(All(m, st), Eg.Picked.of(Inside(m, st)), k, St.of.good(Inside(m, st)), x), o))))

# a def that is not done again keeps what our solver said, or has no def
def fd.or.none(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, -G: Type, o: St.Out(Again(m, st), k),
  f: {Bd.Known.found(Eg.Engine.known(st)) == Fd(m, st) : Bool} -> G, g: {Def.at(st, k) == None{} : Maybe<&2, Bk.Def>} -> G) -> G:
  By.bool.of(Same(m, st), c => @o2: St.Out(Eg.Engine.redo(c, Inside(m, st), st, Mv.Move.defs(m, st)), k) -> G, e => o2 => f(If.fd.eq(Fd(m, st), Bd.Known.found(Eg.Engine.known(st)), e)), e => o2 => g(none.before(m, st, k, o2)))(o)

def again.sig(+m: Mv.Move, +st: Eg.Engine, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h: St.In(Df.Ss(Found(m, st)), i), p: St.In(Eg.Def.names(Def.at(st, k)), i), +r: K1.Yes(Us.Reg(Eg.Engine.users(st), i, k))) -> St.In(Again(m, st), k):
  inside.again(m, st, k, Pk.looks.keep(Eg.Picked.names(Eg.Users.all(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Eg.Picked.empty())), Eg.Diff.defs(Found(m, st)), Eg.Engine.defs(st), Inner(m, st), k, Pk.calls.here(Eg.Picked.names(Eg.Users.all(Df.Ss(Found(m, st)), Eg.Engine.users(st), Eg.Picked.empty())), Eg.Diff.sigs(Found(m, st)), Eg.Engine.defs(st), Eg.Diff.defs(Found(m, st)), k, defs.good(m, st), Us.all.here(Df.Ss(Found(m, st)), Eg.Engine.users(st), Eg.Picked.empty(), i, k, St.good.empty(), h, r), Pk.misses.no(Eg.Def.names(Def.at(st, k)), Eg.Diff.sigs(Found(m, st)), i, p, picked.in(Eg.Diff.sigs(Found(m, st)), i, sigs.good(m, st), h)))))

def again.look(+m: Mv.Move, +st: Eg.Engine, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h: St.In(Df.Ds(Found(m, st)), i), p: St.In(Eg.Prims.names(Eg.Engine.defs(st), k), i), +r: K1.Yes(Us.Reg(Eg.Engine.lookers(st), i, k))) -> St.In(Again(m, st), k):
  inside.again(m, st, k, Pk.looks.here(Eg.Picked.names(Eg.Users.all(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Eg.Picked.empty())), Eg.Diff.defs(Found(m, st)), Eg.Engine.defs(st), Inner(m, st), k, inner.good(m, st), Us.all.here(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Eg.Picked.empty(), i, k, St.good.empty(), h, r), Pk.misses.no(Eg.Prims.names(Eg.Engine.defs(st), k), Eg.Diff.defs(Found(m, st)), i, p, picked.in(Eg.Diff.defs(Found(m, st)), i, defs.good(m, st), h))))
