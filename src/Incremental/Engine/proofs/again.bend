# The engine: which defs a move does again
# ========================================

import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg
import ../core.bend as Co
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ./sets.bend as St
import ./users.bend as Us
import ./picks.bend as Pk
import ./moves.bend as Mv
import ./diff.bend as Df
import ./ifaces.bend as If

# Words
# -----

# the def k of an engine, its signatures and Iface, and what it keeps of k
def Def.at(st: Eg.Engine, +k: List<&2, Word(8n)>) -> Maybe<&2, Bk.Def>:
  Nm.Trie.get(Bk.Def, k, Eg.Engine.defs(st))

def Sigs(st: Eg.Engine) -> Nm.Trie<Nv.Sig>:
  Bd.Known.sigs(Eg.Engine.known(st))

def Ifs(st: Eg.Engine) -> Nm.Trie<Bd.Iface>:
  Bd.Known.ifaces(Eg.Engine.known(st))

def Entry.at(st: Eg.Engine, +k: List<&2, Word(8n)>) -> Maybe<&2, Co.Entry<Ob.Obj>>:
  Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Engine.entries(st))

# what the move m of st finds: the names that differ, the defs that it does again,
# the Iface, and the defs whose objects it drops
def Diff0() -> Co.Diff:
  Co.Diff{Co.Picked.empty(), Co.Picked.empty()}

def Found(+m: Mv.Move, +st: Eg.Engine) -> Co.Diff:
  Co.Diff.of(Mv.Move.names(m, st), Eg.Engine.defs(st), Sigs(st), Mv.Move.defs(m, st), Mv.Move.sigs(m, st), Diff0())

# what our solver says of the defs after the move, and whether it said so before
def Answer(+m: Mv.Move, +st: Eg.Engine) -> Co.Answer:
  Co.Facts.move(Co.Types.same(Mv.Move.names(m, st), Eg.Engine.types(st), Mv.Move.types(m, st)), Mv.Move.names(m, st), Mv.Move.types(m, st), Bd.Known.found(Eg.Engine.known(st)), Co.Facts.kept(Eg.Engine.facts(st)))

def Fd(+m: Mv.Move, +st: Eg.Engine) -> Bool:
  Co.Answer.fd(Answer(m, st))

def Same(+m: Mv.Move, +st: Eg.Engine) -> Bool:
  Nt.Bool.is_eq(Fd(m, st), Bd.Known.found(Eg.Engine.known(st)))

# the defs that the edit itself makes to do again
def Inside(+m: Mv.Move, +st: Eg.Engine) -> List<&2, List<&2, Word(8n)>>:
  Co.Again(Found(m, st), Eg.Engine.defs(st), Eg.Engine.users(st), Eg.Engine.lookers(st))

def Again(+m: Mv.Move, +st: Eg.Engine) -> List<&2, List<&2, Word(8n)>>:
  Co.Redo(Same(m, st), Inside(m, st), Eg.Engine.defs(st), Mv.Move.defs(m, st))

def Redone(+m: Mv.Move, +st: Eg.Engine) -> Co.Ifaces:
  Co.Ifaces.redo(Again(m, st), Eg.Engine.defs(st), Mv.Move.defs(m, st), Fd(m, st), Same(m, st), Mv.Move.sigs(m, st), Co.Diff.sigs(Found(m, st)), Co.Ifaces{Ifs(st), Nil{}})

# the defs that use a name with another Iface
def Marked(+m: Mv.Move, +st: Eg.Engine) -> List<&2, List<&2, Word(8n)>>:
  Co.Picked.names(Co.Users.all(Co.Ifaces.changed(Redone(m, st)), Eg.Engine.users(st), Co.Picked.empty()))

def Dropped(+m: Mv.Move, +st: Eg.Engine) -> List<&2, List<&2, Word(8n)>>:
  Co.Names.dropped(Ob.Obj, Eg.Engine.is_wide(st), Marked(m, st), Co.Ifaces.changed(Redone(m, st)), Eg.Engine.entries(st))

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
def Inner(+m: Mv.Move, +st: Eg.Engine) -> Co.Picked:
  Co.Picked.calls(Co.Picked.names(Co.Users.all(Df.Ss(Found(m, st)), Eg.Engine.users(st), Co.Picked.empty())), Co.Diff.sigs(Found(m, st)), Eg.Engine.defs(st), Co.Diff.defs(Found(m, st)))

def defs.good(+m: Mv.Move, +st: Eg.Engine) -> St.Good(Co.Diff.defs(Found(m, st))):
  K.p2.fst(St.Good(Co.Diff.defs(Found(m, st))), St.Good(Co.Diff.sigs(Found(m, st))), found.goods(m, st))

def sigs.good(+m: Mv.Move, +st: Eg.Engine) -> St.Good(Co.Diff.sigs(Found(m, st))):
  K.p2.snd(St.Good(Co.Diff.defs(Found(m, st))), St.Good(Co.Diff.sigs(Found(m, st))), found.goods(m, st))

def inner.good(+m: Mv.Move, +st: Eg.Engine) -> St.Good(Inner(m, st)):
  Pk.calls.good(Co.Picked.names(Co.Users.all(Df.Ss(Found(m, st)), Eg.Engine.users(st), Co.Picked.empty())), Co.Diff.sigs(Found(m, st)), Eg.Engine.defs(st), Co.Diff.defs(Found(m, st)), defs.good(m, st))

def inside.once(+m: Mv.Move, +st: Eg.Engine) -> St.Once(Inside(m, st)):
  +ks = Co.Picked.names(Co.Lookers.all(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Co.Picked.empty()))
  St.picked.once(Co.Picked.looks(ks, Co.Diff.defs(Found(m, st)), Eg.Engine.defs(st), Inner(m, st)), Pk.looks.good(ks, Co.Diff.defs(Found(m, st)), Eg.Engine.defs(st), Inner(m, st), inner.good(m, st)))

# the names that are done again, each once, and a name of js among them
def redo.once(b: Bool, +js: List<&2, List<&2, Word(8n)>>, +st: Eg.Engine, +ds: Nm.Trie<Bk.Def>, u: St.Once(js)) -> St.Once(Co.Redo(b, js, Eg.Engine.defs(st), ds)):
  match b:
    case True{}:
      u
    case False{}:
      St.picked.once(Co.Picked.adds(Co.Trie.names(Bk.Def, ds, Co.Trie.names(Bk.Def, Eg.Engine.defs(st), Nil{})), Co.Picked.of(js)),
        St.adds.good(Co.Trie.names(Bk.Def, ds, Co.Trie.names(Bk.Def, Eg.Engine.defs(st), Nil{})), Co.Picked.of(js), St.of.good(js)))

def redo.keep(b: Bool, +js: List<&2, List<&2, Word(8n)>>, +st: Eg.Engine, +ds: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, h: St.In(js, k)) -> St.In(Co.Redo(b, js, Eg.Engine.defs(st), ds), k):
  match b:
    case True{}:
      h
    case False{}:
      St.adds.keep(Co.Trie.names(Bk.Def, ds, Co.Trie.names(Bk.Def, Eg.Engine.defs(st), Nil{})), Co.Picked.of(js), k, St.of.here(js, k, h))

def again.once(+m: Mv.Move, +st: Eg.Engine) -> St.Once(Again(m, st)):
  redo.once(Same(m, st), Inside(m, st), st, Mv.Move.defs(m, st), inside.once(m, st))

def inside.again(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, h: St.In(Inside(m, st), k)) -> St.In(Again(m, st), k):
  redo.keep(Same(m, st), Inside(m, st), st, Mv.Move.defs(m, st), k, h)

# a def that is another one
def inside.def(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, h: St.In(Df.Ds(Found(m, st)), k)) -> St.In(Inside(m, st), k):
  Pk.looks.keep(Co.Picked.names(Co.Lookers.all(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Co.Picked.empty())), Co.Diff.defs(Found(m, st)), Eg.Engine.defs(st), Inner(m, st), k,
    Pk.calls.keep(Co.Picked.names(Co.Users.all(Df.Ss(Found(m, st)), Eg.Engine.users(st), Co.Picked.empty())), Co.Diff.sigs(Found(m, st)), Eg.Engine.defs(st), Co.Diff.defs(Found(m, st)), k, h))

def again.def(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, h: St.In(Df.Ds(Found(m, st)), k)) -> St.In(Again(m, st), k):
  inside.again(m, st, k, inside.def(m, st, k, h))

def picked.in(+s: Co.Picked, +i: List<&2, Word(8n)>, g: St.Good(s), h: St.In(Co.Picked.names(s), i)) -> {Co.Picked.has(s, i) == True{} : Bool}:
  Equal.trans(Bool, Co.Picked.has(s, i), Co.Names.has(Co.Picked.names(s), i), True{}, St.picked.has(s, i, g), h)

# a def that looks at one
def inside.look(+m: Mv.Move, +st: Eg.Engine, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h: St.In(Df.Ds(Found(m, st)), i), p: St.In(Eg.Prims.names(Eg.Engine.defs(st), k), i), +r: {Us.LookReg(Eg.Engine.lookers(st), i, k) == True{} : Bool}) -> St.In(Inside(m, st), k):
  Pk.looks.here(Co.Picked.names(Co.Lookers.all(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Co.Picked.empty())), Co.Diff.defs(Found(m, st)), Eg.Engine.defs(st), Inner(m, st), k, inner.good(m, st),
    Us.look.all.here(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Co.Picked.empty(), i, k, St.good.empty(), h, r),
    Pk.misses.no(Eg.Prims.names(Eg.Engine.defs(st), k), Co.Diff.defs(Found(m, st)), i, p, picked.in(Co.Diff.defs(Found(m, st)), i, defs.good(m, st), h)))

def again.look(+m: Mv.Move, +st: Eg.Engine, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h: St.In(Df.Ds(Found(m, st)), i), p: St.In(Eg.Prims.names(Eg.Engine.defs(st), k), i), +r: {Us.LookReg(Eg.Engine.lookers(st), i, k) == True{} : Bool}) -> St.In(Again(m, st), k):
  inside.again(m, st, k, inside.look(m, st, i, k, h, p, r))

# a def that names one with another signature
def inside.sig(+m: Mv.Move, +st: Eg.Engine, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h: St.In(Df.Ss(Found(m, st)), i), p: St.In(Co.Def.names(Def.at(st, k)), i), +r: {Us.Reg(Eg.Engine.users(st), i, k) == True{} : Bool}) -> St.In(Inside(m, st), k):
  Pk.looks.keep(Co.Picked.names(Co.Lookers.all(Df.Ds(Found(m, st)), Eg.Engine.lookers(st), Co.Picked.empty())), Co.Diff.defs(Found(m, st)), Eg.Engine.defs(st), Inner(m, st), k,
    Pk.calls.here(Co.Picked.names(Co.Users.all(Df.Ss(Found(m, st)), Eg.Engine.users(st), Co.Picked.empty())), Co.Diff.sigs(Found(m, st)), Eg.Engine.defs(st), Co.Diff.defs(Found(m, st)), k, defs.good(m, st),
      Us.all.here(Df.Ss(Found(m, st)), Eg.Engine.users(st), Co.Picked.empty(), i, k, St.good.empty(), h, r),
      Pk.misses.no(Co.Def.names(Def.at(st, k)), Co.Diff.sigs(Found(m, st)), i, p, picked.in(Co.Diff.sigs(Found(m, st)), i, sigs.good(m, st), h))))

def again.sig(+m: Mv.Move, +st: Eg.Engine, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h: St.In(Df.Ss(Found(m, st)), i), p: St.In(Co.Def.names(Def.at(st, k)), i), +r: {Us.Reg(Eg.Engine.users(st), i, k) == True{} : Bool}) -> St.In(Again(m, st), k):
  inside.again(m, st, k, inside.sig(m, st, i, k, h, p, r))

# What stays the same
# -------------------

def def.stays.if(b: Bool, +m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, e: {Co.Names.has(Mv.Move.names(m, st), k) == b : Bool}, o: St.Out(Df.Ds(Found(m, st)), k)) -> {Def.at(st, k) == Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, st)) : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      Df.of.def(Mv.Move.names(m, st), Eg.Engine.defs(st), Sigs(st), Mv.Move.defs(m, st), Mv.Move.sigs(m, st), Diff0(), k, Tuple{St.good.empty(), St.good.empty()}, e, o)
    case False{}:
      Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, st)), Def.at(st, k), Mv.move.out(m, st, k, e))

# FACT: a def that is not found to differ is the same
def def.stays(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, o: St.Out(Df.Ds(Found(m, st)), k)) -> {Def.at(st, k) == Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, st)) : Maybe<&2, Bk.Def>}:
  def.stays.if(Co.Names.has(Mv.Move.names(m, st), k), m, st, k, {==}, o)

# whether the signature of k is the one of its def
def Sig.right(st: Eg.Engine, k: List<&2, Word(8n)>) -> Data:
  +s = st
  +j = k
  {Nm.Trie.get(Nv.Sig, j, Sigs(s)) == Co.Sig.of(Def.at(s, j)) : Maybe<&2, Nv.Sig>}

def sig.stays.if(b: Bool, +m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, +e: {Co.Names.has(Mv.Move.names(m, st), k) == b : Bool}, o: St.Out(Df.Ss(Found(m, st)), k), +h: Sig.right(st, k)) ->
  {Nm.Trie.get(Nv.Sig, k, Sigs(st)) == Nm.Trie.get(Nv.Sig, k, Mv.Move.sigs(m, st)) : Maybe<&2, Nv.Sig>}:
  match b:
    case True{}:
      Df.of.sig(Mv.Move.names(m, st), Eg.Engine.defs(st), Sigs(st), Mv.Move.defs(m, st), Mv.Move.sigs(m, st), Diff0(), k, Tuple{St.good.empty(), St.good.empty()}, e, o, h, Mv.move.sigs(m, st, k, h))
    case False{}:
      %Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Mv.Move.sigs(m, st)), Co.Sig.of(Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, st))), Mv.move.sigs(m, st, k, h)) : {Nm.Trie.get(Nv.Sig, k, Sigs(st)) == _ : Maybe<&2, Nv.Sig>}
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, st)), Def.at(st, k), Mv.move.out(m, st, k, e)) : {Nm.Trie.get(Nv.Sig, k, Sigs(st)) == Co.Sig.of(_) : Maybe<&2, Nv.Sig>}
      h

# FACT: and so is a signature
def sig.stays(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, o: St.Out(Df.Ss(Found(m, st)), k), +h: Sig.right(st, k)) -> {Nm.Trie.get(Nv.Sig, k, Sigs(st)) == Nm.Trie.get(Nv.Sig, k, Mv.Move.sigs(m, st)) : Maybe<&2, Nv.Sig>}:
  sig.stays.if(Co.Names.has(Mv.Move.names(m, st), k), m, st, k, {==}, o, h)

# The answer of our solver
# ------------------------

# the names of a trie, then js
def names.keep(-V: Data, t: Nm.Trie<V>, +js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, h: St.In(js, k)) -> St.In(Co.Trie.names(V, t, js), k):
  match t:
    case Nm.Trie.empty{}:
      h
    case Nm.Trie.node{_, +j, _, +lo, +hi}:
      St.in.there(j, Co.Trie.names(V, lo, Co.Trie.names(V, hi, js)), k, names.keep(V, lo, Co.Trie.names(V, hi, js), k, names.keep(V, hi, js, k, h)))

def names.rest(-V: Data, +t: Nm.Trie<V>, +js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, o: St.Out(Co.Trie.names(V, t, js), k)) -> St.Out(js, k):
  not.in(Co.Names.has(js, k), Co.Names.has(Co.Trie.names(V, t, js), k), x => names.keep(V, t, js, k, x), o)

def find.none.if(-V: Data, zero: Bool, -v: Maybe<&2, V>, -a: Maybe<&2, V>, -c: Maybe<&2, V>, ea: {a == None{} : Maybe<&2, V>}, ec: {c == None{} : Maybe<&2, V>}) -> {Nm.Find.if(V, False{}, zero, v, u => a, u => c) == None{} : Maybe<&2, V>}:
  match zero:
    case True{}:
      ea
    case False{}:
      ec

# a name that is not among those of a trie has no value there
def find.none(-V: Data, t: Nm.Trie<V>, +js: List<&2, List<&2, Word(8n)>>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, +o: St.Out(Co.Trie.names(V, t, js), k)) -> {Nm.Trie.find(V, t, b, h, k) == None{} : Maybe<&2, V>}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, v, +lo, +hi}:
      +o2 = Bo.or.f.r(Sd.Name.is_eq(j, k), Co.Names.has(Co.Trie.names(V, lo, Co.Trie.names(V, hi, js)), k), o)
      %Equal.sym(Bool, Nm.Node.has(i, j, h, k), False{}, Np.same.f(U32.is_eq(i, h), j, k, Bo.or.f.l(Sd.Name.is_eq(j, k), Co.Names.has(Co.Trie.names(V, lo, Co.Trie.names(V, hi, js)), k), o))) :
        {Nm.Find.if(V, _, Nm.Bit.is_zero(b), v, u => Nm.Trie.find(V, lo, U32.shr(b), h, k), u => Nm.Trie.find(V, hi, U32.shr(b), h, k)) == None{} : Maybe<&2, V>}
      find.none.if(V, Nm.Bit.is_zero(b), v, Nm.Trie.find(V, lo, U32.shr(b), h, k), Nm.Trie.find(V, hi, U32.shr(b), h, k),
        find.none(V, lo, Co.Trie.names(V, hi, js), U32.shr(b), h, k, o2), find.none(V, hi, js, U32.shr(b), h, k, names.rest(V, lo, Co.Trie.names(V, hi, js), k, o2)))

def get.none(-V: Data, +t: Nm.Trie<V>, +js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, o: St.Out(Co.Trie.names(V, t, js), k)) -> {Nm.Trie.get(V, k, t) == None{} : Maybe<&2, V>}:
  Np.to.get(V, x => {x == None{} : Maybe<&2, V>}, k, t, find.none(V, t, js, Nm.Name.hash(k), Nm.Name.hash(k), k, o))

# the names of both books, when all are done again
def All(+m: Mv.Move, +st: Eg.Engine) -> List<&2, List<&2, Word(8n)>>:
  Co.Trie.names(Bk.Def, Mv.Move.defs(m, st), Co.Trie.names(Bk.Def, Eg.Engine.defs(st), Nil{}))

def all.again(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, h: St.In(All(m, st), k)) -> St.In(Co.Redo(False{}, Inside(m, st), Eg.Engine.defs(st), Mv.Move.defs(m, st)), k):
  St.adds.here(All(m, st), Co.Picked.of(Inside(m, st)), k, St.of.good(Inside(m, st)), h)

# a def that is not done again has no def before, when the answer of our solver changed
def none.before(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, o: St.Out(Co.Redo(False{}, Inside(m, st), Eg.Engine.defs(st), Mv.Move.defs(m, st)), k)) -> {Def.at(st, k) == None{} : Maybe<&2, Bk.Def>}:
  get.none(Bk.Def, Eg.Engine.defs(st), Nil{}, k,
    names.rest(Bk.Def, Mv.Move.defs(m, st), Co.Trie.names(Bk.Def, Eg.Engine.defs(st), Nil{}), k,
      not.in(Co.Names.has(All(m, st), k), Co.Names.has(Co.Redo(False{}, Inside(m, st), Eg.Engine.defs(st), Mv.Move.defs(m, st)), k), x => all.again(m, st, k, x), o)))

# and none now
def none.now(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, o: St.Out(Co.Redo(False{}, Inside(m, st), Eg.Engine.defs(st), Mv.Move.defs(m, st)), k)) -> {Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, st)) == None{} : Maybe<&2, Bk.Def>}:
  get.none(Bk.Def, Mv.Move.defs(m, st), Co.Trie.names(Bk.Def, Eg.Engine.defs(st), Nil{}), k,
    not.in(Co.Names.has(All(m, st), k), Co.Names.has(Co.Redo(False{}, Inside(m, st), Eg.Engine.defs(st), Mv.Move.defs(m, st)), k), x => all.again(m, st, k, x), o))

def fd.stays.if(c: Bool, +m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, +sg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, e: {Same(m, st) == c : Bool}, o: St.Out(Co.Redo(c, Inside(m, st), Eg.Engine.defs(st), Mv.Move.defs(m, st)), k)) ->
  {Co.Iface.of(Def.at(st, k), Bd.Known.found(Eg.Engine.known(st)), sg, ds) == Co.Iface.of(Def.at(st, k), Fd(m, st), sg, ds) : Maybe<&2, Bd.Iface>}:
  match c:
    case True{}:
      Equal.cong(Bool, Maybe<&2, Bd.Iface>, x => Co.Iface.of(Def.at(st, k), x, sg, ds), Bd.Known.found(Eg.Engine.known(st)), Fd(m, st), If.fd.eq(Fd(m, st), Bd.Known.found(Eg.Engine.known(st)), e))
    case False{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Def.at(st, k), None{}, none.before(m, st, k, o)) :
        {Co.Iface.of(_, Bd.Known.found(Eg.Engine.known(st)), sg, ds) == Co.Iface.of(_, Fd(m, st), sg, ds) : Maybe<&2, Bd.Iface>}
      {==}

# FACT: the Iface of a def that is not done again does not depend on what our solver says
def fd.stays(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, +sg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, o: St.Out(Again(m, st), k)) ->
  {Co.Iface.of(Def.at(st, k), Bd.Known.found(Eg.Engine.known(st)), sg, ds) == Co.Iface.of(Def.at(st, k), Fd(m, st), sg, ds) : Maybe<&2, Bd.Iface>}:
  fd.stays.if(Same(m, st), m, st, k, sg, ds, {==}, o)

def fd.or.none.if(c: Bool, +m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, -G: Type, e: {Same(m, st) == c : Bool}, o: St.Out(Co.Redo(c, Inside(m, st), Eg.Engine.defs(st), Mv.Move.defs(m, st)), k),
  f: {Bd.Known.found(Eg.Engine.known(st)) == Fd(m, st) : Bool} -> G, g: {Def.at(st, k) == None{} : Maybe<&2, Bk.Def>} -> G) -> G:
  match c:
    case True{}:
      f(If.fd.eq(Fd(m, st), Bd.Known.found(Eg.Engine.known(st)), e))
    case False{}:
      g(none.before(m, st, k, o))

# a def that is not done again keeps what our solver said, or has no def
def fd.or.none(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, -G: Type, o: St.Out(Again(m, st), k),
  f: {Bd.Known.found(Eg.Engine.known(st)) == Fd(m, st) : Bool} -> G, g: {Def.at(st, k) == None{} : Maybe<&2, Bk.Def>} -> G) -> G:
  fd.or.none.if(Same(m, st), m, st, k, G, {==}, o, f, g)

# when our solver says what it said, the defs done again are those of the edit
def same.again(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, sq: {Same(m, st) == True{} : Bool}, o: St.Out(Inside(m, st), k)) -> St.Out(Again(m, st), k):
  %Equal.sym(Bool, Same(m, st), True{}, sq) : St.Out(Co.Redo(_, Inside(m, st), Eg.Engine.defs(st), Mv.Move.defs(m, st)), k)
  o
