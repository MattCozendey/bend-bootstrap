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

def bare.names(-O: Data, ks: List<&2, List<&2, Word(8n)>>) -> {Co.Entry.names(O, Co.Entry.bare(O, ks)) == ks : List<&2, List<&2, Word(8n)>>}:
  match ks:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def bare.out(-O: Data, ks: List<&2, List<&2, Word(8n)>>, s: Nt.Side) -> {Co.Entry.out(O, Co.Entry.bare(O, ks), s) == None{} : Maybe<&2, Wk.Out<O>>}:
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

def Bare(-O: Data, e: Maybe<&2, Co.Entry<O>>) -> Maybe<&2, Co.Entry<O>>:
  Co.Entry.bare(O, Co.Entry.names(O, e))

def drop.names.if(-O: Data, b: Bool, +j: List<&2, Word(8n)>, +es: Nm.Trie<Co.Entry<O>>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}) ->
  {Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, k, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es))) == Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, k, es)) : List<&2, List<&2, Word(8n)>>}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, _, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es))) == Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, _, es)) : List<&2, List<&2, Word(8n)>>}
      %Equal.sym(Maybe<&2, Co.Entry<O>>, Nm.Trie.get(Co.Entry<O>, j, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es)), Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), Np.get.same(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es)) :
        {Co.Entry.names(O, _) == Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, j, es)) : List<&2, List<&2, Word(8n)>>}
      bare.names(O, Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, j, es)))
    case False{}:
      %Equal.sym(Maybe<&2, Co.Entry<O>>, Nm.Trie.get(Co.Entry<O>, k, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es)), Nm.Trie.get(Co.Entry<O>, k, es), Np.get.other(Co.Entry<O>, k, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es, Np.name.sym(j, k, e))) :
        {Co.Entry.names(O, _) == Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, k, es)) : List<&2, List<&2, Word(8n)>>}
      {==}

# FACT: a def keeps its names
def drop.names(-O: Data, js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Co.Entry<O>>, +k: List<&2, Word(8n)>) -> {Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, k, Co.Entries.drop(O, js, es))) == Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, k, es)) : List<&2, List<&2, Word(8n)>>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.trans(List<&2, List<&2, Word(8n)>>, Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, k, Co.Entries.drop(O, rest, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es)))),
        Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, k, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es))), Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, k, es)),
        drop.names(O, rest, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es), k), drop.names.if(O, Sd.Name.is_eq(j, k), j, es, k, {==}))

# FACT: a def that is not dropped keeps its entry
def drop.out(-O: Data, js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Co.Entry<O>>, +k: List<&2, Word(8n)>, +o: St.Out(js, k)) -> {Nm.Trie.get(Co.Entry<O>, k, Co.Entries.drop(O, js, es)) == Nm.Trie.get(Co.Entry<O>, k, es) : Maybe<&2, Co.Entry<O>>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.trans(Maybe<&2, Co.Entry<O>>, Nm.Trie.get(Co.Entry<O>, k, Co.Entries.drop(O, rest, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es))), Nm.Trie.get(Co.Entry<O>, k, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es)), Nm.Trie.get(Co.Entry<O>, k, es),
        drop.out(O, rest, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es), k, Bo.or.f.r(Sd.Name.is_eq(j, k), Co.Names.has(rest, k), o)),
        Np.get.other(Co.Entry<O>, k, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es, Np.name.sym(j, k, Bo.or.f.l(Sd.Name.is_eq(j, k), Co.Names.has(rest, k), o))))

def drop.none.if(-O: Data, b: Bool, +j: List<&2, Word(8n)>, +es: Nm.Trie<Co.Entry<O>>, +k: List<&2, Word(8n)>, +s: Nt.Side, +e: {Sd.Name.is_eq(j, k) == b : Bool}, h: {Co.Entry.out(O, Nm.Trie.get(Co.Entry<O>, k, es), s) == None{} : Maybe<&2, Wk.Out<O>>}) ->
  {Co.Entry.out(O, Nm.Trie.get(Co.Entry<O>, k, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es)), s) == None{} : Maybe<&2, Wk.Out<O>>}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Co.Entry.out(O, Nm.Trie.get(Co.Entry<O>, _, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es)), s) == None{} : Maybe<&2, Wk.Out<O>>}
      %Equal.sym(Maybe<&2, Co.Entry<O>>, Nm.Trie.get(Co.Entry<O>, j, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es)), Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), Np.get.same(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es)) : {Co.Entry.out(O, _, s) == None{} : Maybe<&2, Wk.Out<O>>}
      bare.out(O, Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, j, es)), s)
    case False{}:
      %Equal.sym(Maybe<&2, Co.Entry<O>>, Nm.Trie.get(Co.Entry<O>, k, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es)), Nm.Trie.get(Co.Entry<O>, k, es), Np.get.other(Co.Entry<O>, k, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es, Np.name.sym(j, k, e))) : {Co.Entry.out(O, _, s) == None{} : Maybe<&2, Wk.Out<O>>}
      h

def drop.none(-O: Data, js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Co.Entry<O>>, +k: List<&2, Word(8n)>, +s: Nt.Side, h: {Co.Entry.out(O, Nm.Trie.get(Co.Entry<O>, k, es), s) == None{} : Maybe<&2, Wk.Out<O>>}) -> {Co.Entry.out(O, Nm.Trie.get(Co.Entry<O>, k, Co.Entries.drop(O, js, es)), s) == None{} : Maybe<&2, Wk.Out<O>>}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      drop.none(O, rest, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es), k, s, drop.none.if(O, Sd.Name.is_eq(j, k), j, es, k, s, {==}, h))

def drop.in.if(-O: Data, b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Co.Entry<O>>, +k: List<&2, Word(8n)>, +s: Nt.Side, +e: {Sd.Name.is_eq(j, k) == b : Bool}, i: {Bool.or(b, Co.Names.has(rest, k)) == True{} : Bool},
  next: St.In(rest, k) -> {Co.Entry.out(O, Nm.Trie.get(Co.Entry<O>, k, Co.Entries.drop(O, rest, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es))), s) == None{} : Maybe<&2, Wk.Out<O>>}) ->
  {Co.Entry.out(O, Nm.Trie.get(Co.Entry<O>, k, Co.Entries.drop(O, rest, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es))), s) == None{} : Maybe<&2, Wk.Out<O>>}:
  match b:
    case True{}:
      drop.none(O, rest, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es), k, s,
        (%Np.name.eq(j, k, e) : {Co.Entry.out(O, Nm.Trie.get(Co.Entry<O>, _, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es)), s) == None{} : Maybe<&2, Wk.Out<O>>};
          %Equal.sym(Maybe<&2, Co.Entry<O>>, Nm.Trie.get(Co.Entry<O>, j, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es)), Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), Np.get.same(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es)) : {Co.Entry.out(O, _, s) == None{} : Maybe<&2, Wk.Out<O>>};
          bare.out(O, Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, j, es)), s) : {Co.Entry.out(O, Nm.Trie.get(Co.Entry<O>, k, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es)), s) == None{} : Maybe<&2, Wk.Out<O>>}))
    case False{}:
      next(i)

# FACT: a def that is dropped has no object
def drop.in(-O: Data, js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Co.Entry<O>>, +k: List<&2, Word(8n)>, +s: Nt.Side, i: St.In(js, k)) -> {Co.Entry.out(O, Nm.Trie.get(Co.Entry<O>, k, Co.Entries.drop(O, js, es)), s) == None{} : Maybe<&2, Wk.Out<O>>}:
  match js:
    case Nil{}:
      K.ff({Co.Entry.out(O, Nm.Trie.get(Co.Entry<O>, k, es), s) == None{} : Maybe<&2, Wk.Out<O>>}, i)
    case Con{+j, +rest}:
      drop.in.if(O, Sd.Name.is_eq(j, k), j, rest, es, k, s, {==}, i, x => drop.in(O, rest, Nm.Trie.set(Co.Entry<O>, j, Bare(O, Nm.Trie.get(Co.Entry<O>, j, es)), es), k, s, x))

# Renew
# -----

# the names that the def k uses after a move. e: its entry before
def Renewed(-O: Data, ds: Nm.Trie<Bk.Def>, k: List<&2, Word(8n)>, e: Maybe<&2, Co.Entry<O>>) -> Co.Picked:
  Co.Names.renewed(Nm.Trie.get(Bk.Def, k, ds), Co.Entry.names(O, e))

def renewed.good(d: Maybe<&2, Bk.Def>, +old: List<&2, List<&2, Word(8n)>>) -> St.Good(Co.Names.renewed(d, old)):
  match d:
    case Some{+d0}:
      St.adds.good(Bd.Def.names(d0), Co.Picked.of(old), St.of.good(old))
    case None{}:
      St.good.empty()

def renew.out(-O: Data, js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Co.Entry<O>>, +k: List<&2, Word(8n)>, +o: St.Out(js, k)) -> {Nm.Trie.get(Co.Entry<O>, k, Co.Entries.renew(O, js, ds, es)) == Nm.Trie.get(Co.Entry<O>, k, es) : Maybe<&2, Co.Entry<O>>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.trans(Maybe<&2, Co.Entry<O>>, Nm.Trie.get(Co.Entry<O>, k, Co.Entries.renew(O, rest, ds, Nm.Trie.set(Co.Entry<O>, j, Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)))), es))),
        Nm.Trie.get(Co.Entry<O>, k, Nm.Trie.set(Co.Entry<O>, j, Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)))), es)), Nm.Trie.get(Co.Entry<O>, k, es),
        renew.out(O, rest, ds, Nm.Trie.set(Co.Entry<O>, j, Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)))), es), k, Bo.or.f.r(Sd.Name.is_eq(j, k), Co.Names.has(rest, k), o)),
        Np.get.other(Co.Entry<O>, k, j, Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)))), es, Np.name.sym(j, k, Bo.or.f.l(Sd.Name.is_eq(j, k), Co.Names.has(rest, k), o))))

def renew.in.if(-O: Data, b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Co.Entry<O>>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, i: {Bool.or(b, Co.Names.has(rest, k)) == True{} : Bool}, u: St.Once(Con{j, rest}),
  next: St.In(rest, k) -> St.Once(rest) -> {Nm.Trie.get(Co.Entry<O>, k, Co.Entries.renew(O, rest, ds, Nm.Trie.set(Co.Entry<O>, j, Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)))), es))) ==
    Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, k, Nm.Trie.get(Co.Entry<O>, k, Nm.Trie.set(Co.Entry<O>, j, Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)))), es))))) : Maybe<&2, Co.Entry<O>>}) ->
  {Nm.Trie.get(Co.Entry<O>, k, Co.Entries.renew(O, rest, ds, Nm.Trie.set(Co.Entry<O>, j, Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)))), es))) == Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, k, Nm.Trie.get(Co.Entry<O>, k, es)))) : Maybe<&2, Co.Entry<O>>}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Nm.Trie.get(Co.Entry<O>, _, Co.Entries.renew(O, rest, ds, Nm.Trie.set(Co.Entry<O>, j, Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)))), es))) == Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, _, Nm.Trie.get(Co.Entry<O>, _, es)))) : Maybe<&2, Co.Entry<O>>}
      Equal.trans(Maybe<&2, Co.Entry<O>>, Nm.Trie.get(Co.Entry<O>, j, Co.Entries.renew(O, rest, ds, Nm.Trie.set(Co.Entry<O>, j, Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)))), es))),
        Nm.Trie.get(Co.Entry<O>, j, Nm.Trie.set(Co.Entry<O>, j, Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)))), es)), Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)))),
        renew.out(O, rest, ds, Nm.Trie.set(Co.Entry<O>, j, Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)))), es), j, K.p2.fst(St.Out(rest, j), St.Once(rest), u)),
        Np.get.same(Co.Entry<O>, j, Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)))), es))
    case False{}:
      %Np.get.other(Co.Entry<O>, k, j, Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)))), es, Np.name.sym(j, k, e)) :
        {Nm.Trie.get(Co.Entry<O>, k, Co.Entries.renew(O, rest, ds, Nm.Trie.set(Co.Entry<O>, j, Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)))), es))) == Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, k, _))) : Maybe<&2, Co.Entry<O>>}
      next(i, K.p2.snd(St.Out(rest, j), St.Once(rest), u))

# FACT: a def that is done again uses its old names and those in its term
def renew.in(-O: Data, js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Co.Entry<O>>, +k: List<&2, Word(8n)>, i: St.In(js, k), u: St.Once(js)) ->
  {Nm.Trie.get(Co.Entry<O>, k, Co.Entries.renew(O, js, ds, es)) == Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, k, Nm.Trie.get(Co.Entry<O>, k, es)))) : Maybe<&2, Co.Entry<O>>}:
  match js:
    case Nil{}:
      K.ff({Nm.Trie.get(Co.Entry<O>, k, es) == Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, k, Nm.Trie.get(Co.Entry<O>, k, es)))) : Maybe<&2, Co.Entry<O>>}, i)
    case Con{+j, +rest}:
      renew.in.if(O, Sd.Name.is_eq(j, k), j, rest, ds, es, k, {==}, i, u, x => y => renew.in(O, rest, ds, Nm.Trie.set(Co.Entry<O>, j, Co.Entry.bare(O, Co.Picked.names(Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)))), es), k, x, y))

# Users
# -----

# what a move does to the users for the def j
def Moved(-O: Data, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Co.Entry<O>>, +j: List<&2, Word(8n)>, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  Co.Users.move(Co.Picked.of(Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, j, es))), Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)), j, us)

def uses.out(-O: Data, js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Co.Entry<O>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +o: St.Out(js, k), h: {Us.Reg(us, i, k) == True{} : Bool}) ->
  {Us.Reg(Co.Users.renew(O, js, ds, es, us), i, k) == True{} : Bool}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      uses.out(O, rest, ds, es, Moved(O, ds, es, j, us), i, k, Bo.or.f.r(Sd.Name.is_eq(j, k), Co.Names.has(rest, k), o),
        Us.move.other(Co.Picked.of(Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, j, es))), Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)), j, us, i, k, Bo.or.f.l(Sd.Name.is_eq(j, k), Co.Names.has(rest, k), o), h))

def uses.in.if(-O: Data, b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Co.Entry<O>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool},
  n: {Bool.or(b, Co.Names.has(rest, k)) == True{} : Bool}, u: St.Once(Con{j, rest}), h: St.In(Co.Picked.names(Renewed(O, ds, k, Nm.Trie.get(Co.Entry<O>, k, es))), i), r: St.In(Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, k, es)), i) -> {Us.Reg(us, i, k) == True{} : Bool},
  next: St.In(rest, k) -> St.Once(rest) -> St.In(Co.Picked.names(Renewed(O, ds, k, Nm.Trie.get(Co.Entry<O>, k, es))), i) -> (St.In(Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, k, es)), i) -> {Us.Reg(Moved(O, ds, es, j, us), i, k) == True{} : Bool}) ->
    {Us.Reg(Co.Users.renew(O, rest, ds, es, Moved(O, ds, es, j, us)), i, k) == True{} : Bool}) -> {Us.Reg(Co.Users.renew(O, rest, ds, es, Moved(O, ds, es, j, us)), i, k) == True{} : Bool}:
  match b:
    case True{}:
      +q = Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e))
      %Np.name.eq(j, k, e) : {Us.Reg(Co.Users.renew(O, rest, ds, es, Moved(O, ds, es, j, us)), i, _) == True{} : Bool}
      uses.out(O, rest, ds, es, Moved(O, ds, es, j, us), i, j, K.p2.fst(St.Out(rest, j), St.Once(rest), u),
        Us.move.here(Co.Picked.of(Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, j, es))), Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)), j, us, i, St.of.good(Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, j, es))), renewed.good(Nm.Trie.get(Bk.Def, j, ds), Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, j, es))),
          (%q : St.In(Co.Picked.names(Renewed(O, ds, _, Nm.Trie.get(Co.Entry<O>, _, es))), i); h : St.In(Co.Picked.names(Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es))), i)),
          x => (%q : {Us.Reg(us, i, _) == True{} : Bool}; r((%Np.name.eq(j, k, e) : St.In(Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, _, es)), i); St.of.inv(Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, j, es)), i, x) : St.In(Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, k, es)), i))) : {Us.Reg(us, i, j) == True{} : Bool})))
    case False{}:
      next(n, K.p2.snd(St.Out(rest, j), St.Once(rest), u), h,
        x => Us.move.other(Co.Picked.of(Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, j, es))), Renewed(O, ds, j, Nm.Trie.get(Co.Entry<O>, j, es)), j, us, i, k, e, r(x)))

# FACT: and it is among the users of each of them
def uses.in(-O: Data, js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Co.Entry<O>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, n: St.In(js, k), u: St.Once(js),
  h: St.In(Co.Picked.names(Renewed(O, ds, k, Nm.Trie.get(Co.Entry<O>, k, es))), i), r: St.In(Co.Entry.names(O, Nm.Trie.get(Co.Entry<O>, k, es)), i) -> {Us.Reg(us, i, k) == True{} : Bool}) -> {Us.Reg(Co.Users.renew(O, js, ds, es, us), i, k) == True{} : Bool}:
  match js:
    case Nil{}:
      K.ff({Us.Reg(us, i, k) == True{} : Bool}, n)
    case Con{+j, +rest}:
      uses.in.if(O, Sd.Name.is_eq(j, k), j, rest, ds, es, us, i, k, {==}, n, u, h, r, x => y => z => w => uses.in(O, rest, ds, es, Moved(O, ds, es, j, us), i, k, x, y, z, w))
