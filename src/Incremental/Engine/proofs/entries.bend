# The engine: the entries of the defs, and the users of their names
# =================================================================

import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg
import ../core.bend as Co
import ./sets.bend as St
import ./users.bend as Us
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/shared/walk.bend as Wk

# Bare entries
# ------------

def bare.names(ks: List<&2, List<&2, Word(8n)>>) -> {Eg.Entry.names(Eg.Entry.bare(ks)) == ks : List<&2, List<&2, Word(8n)>>}:
  match ks:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def bare.out(ks: List<&2, List<&2, Word(8n)>>, s: Nt.Side) -> {Eg.Entry.out(Eg.Entry.bare(ks), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}:
  match ks s:
    case Nil{} Nt.Side.call{}:
      {==}
    case Nil{} Nt.Side.value{}:
      {==}
    case Nil{} Nt.Side.tree{}:
      {==}
    case Con{_, _} Nt.Side.call{}:
      {==}
    case Con{_, _} Nt.Side.value{}:
      {==}
    case Con{_, _} Nt.Side.tree{}:
      {==}

# Drop
# ----

def Bare(e: Maybe<&2, Co.Entry<Ob.Obj>>) -> Maybe<&2, Co.Entry<Ob.Obj>>:
  Eg.Entry.bare(Eg.Entry.names(e))

def drop.names.if(b: Bool, +j: List<&2, Word(8n)>, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}) ->
  {Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, k, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es))) == Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es)) : List<&2, List<&2, Word(8n)>>}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, _, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es))) == Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, _, es)) : List<&2, List<&2, Word(8n)>>}
      %Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Nm.Trie.get(Co.Entry<Ob.Obj>, j, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es)), Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), Np.get.same(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es)) :
        {Eg.Entry.names(_) == Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)) : List<&2, List<&2, Word(8n)>>}
      bare.names(Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)))
    case False{}:
      %Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Nm.Trie.get(Co.Entry<Ob.Obj>, k, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es)), Nm.Trie.get(Co.Entry<Ob.Obj>, k, es), Np.get.other(Co.Entry<Ob.Obj>, k, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es, Np.name.sym(j, k, e))) :
        {Eg.Entry.names(_) == Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es)) : List<&2, List<&2, Word(8n)>>}
      {==}

# FACT: a def keeps its names
def drop.names(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +k: List<&2, Word(8n)>) -> {Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(js, es))) == Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es)) : List<&2, List<&2, Word(8n)>>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.trans(List<&2, List<&2, Word(8n)>>, Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(rest, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es)))),
        Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, k, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es))), Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es)),
        drop.names(rest, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es), k), drop.names.if(Sd.Name.is_eq(j, k), j, es, k, {==}))

# FACT: a def that is not dropped keeps its entry
def drop.out(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +k: List<&2, Word(8n)>, +o: St.Out(js, k)) -> {Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(js, es)) == Nm.Trie.get(Co.Entry<Ob.Obj>, k, es) : Maybe<&2, Co.Entry<Ob.Obj>>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.trans(Maybe<&2, Co.Entry<Ob.Obj>>, Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(rest, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es))), Nm.Trie.get(Co.Entry<Ob.Obj>, k, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es)), Nm.Trie.get(Co.Entry<Ob.Obj>, k, es),
        drop.out(rest, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es), k, Bo.or.f.r(Sd.Name.is_eq(j, k), Co.Names.has(rest, k), o)),
        Np.get.other(Co.Entry<Ob.Obj>, k, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es, Np.name.sym(j, k, Bo.or.f.l(Sd.Name.is_eq(j, k), Co.Names.has(rest, k), o))))

def drop.none.if(b: Bool, +j: List<&2, Word(8n)>, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +k: List<&2, Word(8n)>, +s: Nt.Side, +e: {Sd.Name.is_eq(j, k) == b : Bool}, h: {Eg.Entry.out(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}) ->
  {Eg.Entry.out(Nm.Trie.get(Co.Entry<Ob.Obj>, k, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es)), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Eg.Entry.out(Nm.Trie.get(Co.Entry<Ob.Obj>, _, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es)), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}
      %Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Nm.Trie.get(Co.Entry<Ob.Obj>, j, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es)), Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), Np.get.same(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es)) : {Eg.Entry.out(_, s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}
      bare.out(Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), s)
    case False{}:
      %Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Nm.Trie.get(Co.Entry<Ob.Obj>, k, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es)), Nm.Trie.get(Co.Entry<Ob.Obj>, k, es), Np.get.other(Co.Entry<Ob.Obj>, k, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es, Np.name.sym(j, k, e))) : {Eg.Entry.out(_, s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}
      h

def drop.none(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +k: List<&2, Word(8n)>, +s: Nt.Side, h: {Eg.Entry.out(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}) -> {Eg.Entry.out(Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(js, es)), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      drop.none(rest, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es), k, s, drop.none.if(Sd.Name.is_eq(j, k), j, es, k, s, {==}, h))

def drop.in.if(b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +k: List<&2, Word(8n)>, +s: Nt.Side, +e: {Sd.Name.is_eq(j, k) == b : Bool}, i: {Bool.or(b, Co.Names.has(rest, k)) == True{} : Bool},
  next: St.In(rest, k) -> {Eg.Entry.out(Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(rest, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es))), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}) ->
  {Eg.Entry.out(Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(rest, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es))), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}:
  match b:
    case True{}:
      drop.none(rest, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es), k, s,
        (%Np.name.eq(j, k, e) : {Eg.Entry.out(Nm.Trie.get(Co.Entry<Ob.Obj>, _, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es)), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>};
          %Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Nm.Trie.get(Co.Entry<Ob.Obj>, j, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es)), Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), Np.get.same(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es)) : {Eg.Entry.out(_, s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>};
          bare.out(Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), s) : {Eg.Entry.out(Nm.Trie.get(Co.Entry<Ob.Obj>, k, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es)), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}))
    case False{}:
      next(i)

# FACT: a def that is dropped has no object
def drop.in(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +k: List<&2, Word(8n)>, +s: Nt.Side, i: St.In(js, k)) -> {Eg.Entry.out(Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(js, es)), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}:
  match js:
    case Nil{}:
      K.ff({Eg.Entry.out(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}, i)
    case Con{+j, +rest}:
      drop.in.if(Sd.Name.is_eq(j, k), j, rest, es, k, s, {==}, i, x => drop.in(rest, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Bare(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), es), k, s, x))

# Renew
# -----

# the names that the def k uses after a move. e: its entry before
def Renewed(ds: Nm.Trie<Bk.Def>, k: List<&2, Word(8n)>, e: Maybe<&2, Co.Entry<Ob.Obj>>) -> Co.Picked:
  Co.Names.renewed(Nm.Trie.get(Bk.Def, k, ds), Eg.Entry.names(e))

def renewed.good(d: Maybe<&2, Bk.Def>, +old: List<&2, List<&2, Word(8n)>>) -> St.Good(Co.Names.renewed(d, old)):
  match d:
    case Some{+d0}:
      St.adds.good(Bd.Def.names(d0), Co.Picked.of(old), St.of.good(old))
    case None{}:
      St.good.empty()

def renew.out(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +k: List<&2, Word(8n)>, +o: St.Out(js, k)) -> {Nm.Trie.get(Co.Entry<Ob.Obj>, k, Co.Entries.renew(Ob.Obj, js, ds, es)) == Nm.Trie.get(Co.Entry<Ob.Obj>, k, es) : Maybe<&2, Co.Entry<Ob.Obj>>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.trans(Maybe<&2, Co.Entry<Ob.Obj>>, Nm.Trie.get(Co.Entry<Ob.Obj>, k, Co.Entries.renew(Ob.Obj, rest, ds, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Eg.Entry.bare(Co.Picked.names(Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)))), es))),
        Nm.Trie.get(Co.Entry<Ob.Obj>, k, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Eg.Entry.bare(Co.Picked.names(Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)))), es)), Nm.Trie.get(Co.Entry<Ob.Obj>, k, es),
        renew.out(rest, ds, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Eg.Entry.bare(Co.Picked.names(Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)))), es), k, Bo.or.f.r(Sd.Name.is_eq(j, k), Co.Names.has(rest, k), o)),
        Np.get.other(Co.Entry<Ob.Obj>, k, j, Eg.Entry.bare(Co.Picked.names(Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)))), es, Np.name.sym(j, k, Bo.or.f.l(Sd.Name.is_eq(j, k), Co.Names.has(rest, k), o))))

def renew.in.if(b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, i: {Bool.or(b, Co.Names.has(rest, k)) == True{} : Bool}, u: St.Once(Con{j, rest}),
  next: St.In(rest, k) -> St.Once(rest) -> {Nm.Trie.get(Co.Entry<Ob.Obj>, k, Co.Entries.renew(Ob.Obj, rest, ds, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Eg.Entry.bare(Co.Picked.names(Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)))), es))) ==
    Eg.Entry.bare(Co.Picked.names(Renewed(ds, k, Nm.Trie.get(Co.Entry<Ob.Obj>, k, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Eg.Entry.bare(Co.Picked.names(Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)))), es))))) : Maybe<&2, Co.Entry<Ob.Obj>>}) ->
  {Nm.Trie.get(Co.Entry<Ob.Obj>, k, Co.Entries.renew(Ob.Obj, rest, ds, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Eg.Entry.bare(Co.Picked.names(Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)))), es))) == Eg.Entry.bare(Co.Picked.names(Renewed(ds, k, Nm.Trie.get(Co.Entry<Ob.Obj>, k, es)))) : Maybe<&2, Co.Entry<Ob.Obj>>}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Nm.Trie.get(Co.Entry<Ob.Obj>, _, Co.Entries.renew(Ob.Obj, rest, ds, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Eg.Entry.bare(Co.Picked.names(Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)))), es))) == Eg.Entry.bare(Co.Picked.names(Renewed(ds, _, Nm.Trie.get(Co.Entry<Ob.Obj>, _, es)))) : Maybe<&2, Co.Entry<Ob.Obj>>}
      Equal.trans(Maybe<&2, Co.Entry<Ob.Obj>>, Nm.Trie.get(Co.Entry<Ob.Obj>, j, Co.Entries.renew(Ob.Obj, rest, ds, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Eg.Entry.bare(Co.Picked.names(Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)))), es))),
        Nm.Trie.get(Co.Entry<Ob.Obj>, j, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Eg.Entry.bare(Co.Picked.names(Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)))), es)), Eg.Entry.bare(Co.Picked.names(Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)))),
        renew.out(rest, ds, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Eg.Entry.bare(Co.Picked.names(Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)))), es), j, K.p2.fst(St.Out(rest, j), St.Once(rest), u)),
        Np.get.same(Co.Entry<Ob.Obj>, j, Eg.Entry.bare(Co.Picked.names(Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)))), es))
    case False{}:
      %Np.get.other(Co.Entry<Ob.Obj>, k, j, Eg.Entry.bare(Co.Picked.names(Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)))), es, Np.name.sym(j, k, e)) :
        {Nm.Trie.get(Co.Entry<Ob.Obj>, k, Co.Entries.renew(Ob.Obj, rest, ds, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Eg.Entry.bare(Co.Picked.names(Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)))), es))) == Eg.Entry.bare(Co.Picked.names(Renewed(ds, k, _))) : Maybe<&2, Co.Entry<Ob.Obj>>}
      next(i, K.p2.snd(St.Out(rest, j), St.Once(rest), u))

# FACT: a def that is done again uses its old names and those in its term
def renew.in(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +k: List<&2, Word(8n)>, i: St.In(js, k), u: St.Once(js)) ->
  {Nm.Trie.get(Co.Entry<Ob.Obj>, k, Co.Entries.renew(Ob.Obj, js, ds, es)) == Eg.Entry.bare(Co.Picked.names(Renewed(ds, k, Nm.Trie.get(Co.Entry<Ob.Obj>, k, es)))) : Maybe<&2, Co.Entry<Ob.Obj>>}:
  match js:
    case Nil{}:
      K.ff({Nm.Trie.get(Co.Entry<Ob.Obj>, k, es) == Eg.Entry.bare(Co.Picked.names(Renewed(ds, k, Nm.Trie.get(Co.Entry<Ob.Obj>, k, es)))) : Maybe<&2, Co.Entry<Ob.Obj>>}, i)
    case Con{+j, +rest}:
      renew.in.if(Sd.Name.is_eq(j, k), j, rest, ds, es, k, {==}, i, u, x => y => renew.in(rest, ds, Nm.Trie.set(Co.Entry<Ob.Obj>, j, Eg.Entry.bare(Co.Picked.names(Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)))), es), k, x, y))

# Users
# -----

# what a move does to the users for the def j
def Moved(+ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +j: List<&2, Word(8n)>, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  Co.Users.move(Co.Picked.of(Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es))), Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), j, us)

def uses.out(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +o: St.Out(js, k), h: {Us.Reg(us, i, k) == True{} : Bool}) ->
  {Us.Reg(Co.Users.renew(Ob.Obj, js, ds, es, us), i, k) == True{} : Bool}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      uses.out(rest, ds, es, Moved(ds, es, j, us), i, k, Bo.or.f.r(Sd.Name.is_eq(j, k), Co.Names.has(rest, k), o),
        Us.move.other(Co.Picked.of(Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es))), Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), j, us, i, k, Bo.or.f.l(Sd.Name.is_eq(j, k), Co.Names.has(rest, k), o), h))

def uses.in.if(b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool},
  n: {Bool.or(b, Co.Names.has(rest, k)) == True{} : Bool}, u: St.Once(Con{j, rest}), h: St.In(Co.Picked.names(Renewed(ds, k, Nm.Trie.get(Co.Entry<Ob.Obj>, k, es))), i), r: St.In(Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es)), i) -> {Us.Reg(us, i, k) == True{} : Bool},
  next: St.In(rest, k) -> St.Once(rest) -> St.In(Co.Picked.names(Renewed(ds, k, Nm.Trie.get(Co.Entry<Ob.Obj>, k, es))), i) -> (St.In(Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es)), i) -> {Us.Reg(Moved(ds, es, j, us), i, k) == True{} : Bool}) ->
    {Us.Reg(Co.Users.renew(Ob.Obj, rest, ds, es, Moved(ds, es, j, us)), i, k) == True{} : Bool}) -> {Us.Reg(Co.Users.renew(Ob.Obj, rest, ds, es, Moved(ds, es, j, us)), i, k) == True{} : Bool}:
  match b:
    case True{}:
      +q = Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e))
      %Np.name.eq(j, k, e) : {Us.Reg(Co.Users.renew(Ob.Obj, rest, ds, es, Moved(ds, es, j, us)), i, _) == True{} : Bool}
      uses.out(rest, ds, es, Moved(ds, es, j, us), i, j, K.p2.fst(St.Out(rest, j), St.Once(rest), u),
        Us.move.here(Co.Picked.of(Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es))), Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), j, us, i, St.of.good(Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es))), renewed.good(Nm.Trie.get(Bk.Def, j, ds), Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es))),
          (%q : St.In(Co.Picked.names(Renewed(ds, _, Nm.Trie.get(Co.Entry<Ob.Obj>, _, es))), i); h : St.In(Co.Picked.names(Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es))), i)),
          x => (%q : {Us.Reg(us, i, _) == True{} : Bool}; r((%Np.name.eq(j, k, e) : St.In(Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, _, es)), i); St.of.inv(Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), i, x) : St.In(Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es)), i))) : {Us.Reg(us, i, j) == True{} : Bool})))
    case False{}:
      next(n, K.p2.snd(St.Out(rest, j), St.Once(rest), u), h,
        x => Us.move.other(Co.Picked.of(Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, j, es))), Renewed(ds, j, Nm.Trie.get(Co.Entry<Ob.Obj>, j, es)), j, us, i, k, e, r(x)))

# FACT: and it is among the users of each of them
def uses.in(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Co.Entry<Ob.Obj>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, n: St.In(js, k), u: St.Once(js),
  h: St.In(Co.Picked.names(Renewed(ds, k, Nm.Trie.get(Co.Entry<Ob.Obj>, k, es))), i), r: St.In(Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es)), i) -> {Us.Reg(us, i, k) == True{} : Bool}) -> {Us.Reg(Co.Users.renew(Ob.Obj, js, ds, es, us), i, k) == True{} : Bool}:
  match js:
    case Nil{}:
      K.ff({Us.Reg(us, i, k) == True{} : Bool}, n)
    case Con{+j, +rest}:
      uses.in.if(Sd.Name.is_eq(j, k), j, rest, ds, es, us, i, k, {==}, n, u, h, r, x => y => z => w => uses.in(rest, ds, es, Moved(ds, es, j, us), i, k, x, y, z, w))
