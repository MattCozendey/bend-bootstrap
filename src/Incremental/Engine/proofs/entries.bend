# The engine: the entries of the defs, and the users of their names
# =================================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg
import ./sets.bend as St
import ./users.bend as Us
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By

# Bare entries
# ------------

def bare.names(ks: List<&2, List<&2, Word(8n)>>) -> {Eg.Entry.names(Eg.Entry.bare(ks)) == ks : List<&2, List<&2, Word(8n)>>}:
  match ks:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def bare.out(ks: List<&2, List<&2, Word(8n)>>, s: Nt.Side) -> {Eg.Entry.out(Eg.Entry.bare(ks), s) == None{} : Maybe<&2, Bui.Out>}:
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

def Bare(e: Maybe<&2, Eg.Entry>) -> Maybe<&2, Eg.Entry>:
  Eg.Entry.bare(Eg.Entry.names(e))

# FACT: a def keeps its names
def drop.names(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Eg.Entry>, +k: List<&2, Word(8n)>) -> {Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(js, es))) == Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, es)) : List<&2, List<&2, Word(8n)>>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.trans(List<&2, List<&2, Word(8n)>>, Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(rest, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es)))),
        Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es))), Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, es)),
        drop.names(rest, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es), k), By.bool.of(Sd.Name.is_eq(j, k), b => {Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es))) == Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, es)) : List<&2, List<&2, Word(8n)>>}, +e => (%Np.name.eq(j, k, e) : {Eg.Entry.names(Nm.Trie.get(Eg.Entry, _, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es))) == Eg.Entry.names(Nm.Trie.get(Eg.Entry, _, es)) : List<&2, List<&2, Word(8n)>>}; %Equal.sym(Maybe<&2, Eg.Entry>, Nm.Trie.get(Eg.Entry, j, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es)), Bare(Nm.Trie.get(Eg.Entry, j, es)), Np.get.same(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es)) : {Eg.Entry.names(_) == Eg.Entry.names(Nm.Trie.get(Eg.Entry, j, es)) : List<&2, List<&2, Word(8n)>>}; bare.names(Eg.Entry.names(Nm.Trie.get(Eg.Entry, j, es)))), +e => (%Equal.sym(Maybe<&2, Eg.Entry>, Nm.Trie.get(Eg.Entry, k, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es)), Nm.Trie.get(Eg.Entry, k, es), Np.get.other(Eg.Entry, k, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es, Np.name.sym(j, k, e))) : {Eg.Entry.names(_) == Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, es)) : List<&2, List<&2, Word(8n)>>}; {==})))

# FACT: a def that is not dropped keeps its entry
def drop.out(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Eg.Entry>, +k: List<&2, Word(8n)>, +o: St.Out(js, k)) -> {Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(js, es)) == Nm.Trie.get(Eg.Entry, k, es) : Maybe<&2, Eg.Entry>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.trans(Maybe<&2, Eg.Entry>, Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(rest, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es))), Nm.Trie.get(Eg.Entry, k, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es)), Nm.Trie.get(Eg.Entry, k, es),
        drop.out(rest, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es), k, St.or.no.r(Sd.Name.is_eq(j, k), Eg.Names.has(rest, k), o)),
        Np.get.other(Eg.Entry, k, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es, Np.name.sym(j, k, St.or.no.l(Sd.Name.is_eq(j, k), Eg.Names.has(rest, k), o))))

def drop.none(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Eg.Entry>, +k: List<&2, Word(8n)>, +s: Nt.Side, h: {Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, es), s) == None{} : Maybe<&2, Bui.Out>}) -> {Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(js, es)), s) == None{} : Maybe<&2, Bui.Out>}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      drop.none(rest, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es), k, s, By.bool.of(Sd.Name.is_eq(j, k), b => {Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es)), s) == None{} : Maybe<&2, Bui.Out>}, +e => (%Np.name.eq(j, k, e) : {Eg.Entry.out(Nm.Trie.get(Eg.Entry, _, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es)), s) == None{} : Maybe<&2, Bui.Out>}; %Equal.sym(Maybe<&2, Eg.Entry>, Nm.Trie.get(Eg.Entry, j, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es)), Bare(Nm.Trie.get(Eg.Entry, j, es)), Np.get.same(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es)) : {Eg.Entry.out(_, s) == None{} : Maybe<&2, Bui.Out>}; bare.out(Eg.Entry.names(Nm.Trie.get(Eg.Entry, j, es)), s)), +e => (%Equal.sym(Maybe<&2, Eg.Entry>, Nm.Trie.get(Eg.Entry, k, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es)), Nm.Trie.get(Eg.Entry, k, es), Np.get.other(Eg.Entry, k, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es, Np.name.sym(j, k, e))) : {Eg.Entry.out(_, s) == None{} : Maybe<&2, Bui.Out>}; h)))

# FACT: a def that is dropped has no object
def drop.in(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Eg.Entry>, +k: List<&2, Word(8n)>, +s: Nt.Side, i: St.In(js, k)) -> {Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(js, es)), s) == None{} : Maybe<&2, Bui.Out>}:
  match js:
    case Nil{}:
      K.ff({Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, es), s) == None{} : Maybe<&2, Bui.Out>}, i)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @i2: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool} -> {Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(rest, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es))), s) == None{} : Maybe<&2, Bui.Out>}, +e => i2 => drop.none(rest, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es), k, s, (%Np.name.eq(j, k, e) : {Eg.Entry.out(Nm.Trie.get(Eg.Entry, _, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es)), s) == None{} : Maybe<&2, Bui.Out>}; %Equal.sym(Maybe<&2, Eg.Entry>, Nm.Trie.get(Eg.Entry, j, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es)), Bare(Nm.Trie.get(Eg.Entry, j, es)), Np.get.same(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es)) : {Eg.Entry.out(_, s) == None{} : Maybe<&2, Bui.Out>}; bare.out(Eg.Entry.names(Nm.Trie.get(Eg.Entry, j, es)), s) : {Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es)), s) == None{} : Maybe<&2, Bui.Out>})), +e => i2 => drop.in(rest, Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es), k, s, i2))(i)

# Renew
# -----

# the names that the def k uses after a move. e: its entry before
def Renewed(ds: Nm.Trie<Bk.Def>, k: List<&2, Word(8n)>, e: Maybe<&2, Eg.Entry>) -> Eg.Picked:
  Eg.Names.renewed(Nm.Trie.get(Bk.Def, k, ds), Eg.Entry.names(e))

def renewed.good(d: Maybe<&2, Bk.Def>, +old: List<&2, List<&2, Word(8n)>>) -> St.Good(Eg.Names.renewed(d, old)):
  match d:
    case Some{+d0}:
      St.adds.good(Bd.Def.names(d0), Eg.Picked.of(old), St.of.good(old))
    case None{}:
      St.good.empty()

def renew.out(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Eg.Entry>, +k: List<&2, Word(8n)>, +o: St.Out(js, k)) -> {Nm.Trie.get(Eg.Entry, k, Eg.Entries.renew(js, ds, es)) == Nm.Trie.get(Eg.Entry, k, es) : Maybe<&2, Eg.Entry>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.trans(Maybe<&2, Eg.Entry>, Nm.Trie.get(Eg.Entry, k, Eg.Entries.renew(rest, ds, Nm.Trie.set(Eg.Entry, j, Eg.Entry.bare(Eg.Picked.names(Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)))), es))),
        Nm.Trie.get(Eg.Entry, k, Nm.Trie.set(Eg.Entry, j, Eg.Entry.bare(Eg.Picked.names(Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)))), es)), Nm.Trie.get(Eg.Entry, k, es),
        renew.out(rest, ds, Nm.Trie.set(Eg.Entry, j, Eg.Entry.bare(Eg.Picked.names(Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)))), es), k, St.or.no.r(Sd.Name.is_eq(j, k), Eg.Names.has(rest, k), o)),
        Np.get.other(Eg.Entry, k, j, Eg.Entry.bare(Eg.Picked.names(Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)))), es, Np.name.sym(j, k, St.or.no.l(Sd.Name.is_eq(j, k), Eg.Names.has(rest, k), o))))

# FACT: a def that is done again uses its old names and those in its term
def renew.in(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Eg.Entry>, +k: List<&2, Word(8n)>, i: St.In(js, k), +u: St.Once(js)) ->
  {Nm.Trie.get(Eg.Entry, k, Eg.Entries.renew(js, ds, es)) == Eg.Entry.bare(Eg.Picked.names(Renewed(ds, k, Nm.Trie.get(Eg.Entry, k, es)))) : Maybe<&2, Eg.Entry>}:
  match js:
    case Nil{}:
      K.ff({Nm.Trie.get(Eg.Entry, k, es) == Eg.Entry.bare(Eg.Picked.names(Renewed(ds, k, Nm.Trie.get(Eg.Entry, k, es)))) : Maybe<&2, Eg.Entry>}, i)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @i2: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool} -> {Nm.Trie.get(Eg.Entry, k, Eg.Entries.renew(rest, ds, Nm.Trie.set(Eg.Entry, j, Eg.Entry.bare(Eg.Picked.names(Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)))), es))) == Eg.Entry.bare(Eg.Picked.names(Renewed(ds, k, Nm.Trie.get(Eg.Entry, k, es)))) : Maybe<&2, Eg.Entry>}, +e => i2 => (%Np.name.eq(j, k, e) : {Nm.Trie.get(Eg.Entry, _, Eg.Entries.renew(rest, ds, Nm.Trie.set(Eg.Entry, j, Eg.Entry.bare(Eg.Picked.names(Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)))), es))) == Eg.Entry.bare(Eg.Picked.names(Renewed(ds, _, Nm.Trie.get(Eg.Entry, _, es)))) : Maybe<&2, Eg.Entry>}; Equal.trans(Maybe<&2, Eg.Entry>, Nm.Trie.get(Eg.Entry, j, Eg.Entries.renew(rest, ds, Nm.Trie.set(Eg.Entry, j, Eg.Entry.bare(Eg.Picked.names(Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)))), es))), Nm.Trie.get(Eg.Entry, j, Nm.Trie.set(Eg.Entry, j, Eg.Entry.bare(Eg.Picked.names(Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)))), es)), Eg.Entry.bare(Eg.Picked.names(Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)))), renew.out(rest, ds, Nm.Trie.set(Eg.Entry, j, Eg.Entry.bare(Eg.Picked.names(Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)))), es), j, K.p2.fst(St.Out(rest, j), St.Once(rest), u)), Np.get.same(Eg.Entry, j, Eg.Entry.bare(Eg.Picked.names(Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)))), es))), +e => i2 => (%Np.get.other(Eg.Entry, k, j, Eg.Entry.bare(Eg.Picked.names(Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)))), es, Np.name.sym(j, k, e)) : {Nm.Trie.get(Eg.Entry, k, Eg.Entries.renew(rest, ds, Nm.Trie.set(Eg.Entry, j, Eg.Entry.bare(Eg.Picked.names(Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)))), es))) == Eg.Entry.bare(Eg.Picked.names(Renewed(ds, k, _))) : Maybe<&2, Eg.Entry>}; renew.in(rest, ds, Nm.Trie.set(Eg.Entry, j, Eg.Entry.bare(Eg.Picked.names(Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)))), es), k, i2, K.p2.snd(St.Out(rest, j), St.Once(rest), u))))(i)

# Users
# -----

# what a move does to the users for the def j
def Moved(+ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Eg.Entry>, +j: List<&2, Word(8n)>, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  Eg.Users.move(Eg.Picked.of(Eg.Entry.names(Nm.Trie.get(Eg.Entry, j, es))), Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)), j, us)

def uses.out(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Eg.Entry>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +o: St.Out(js, k), h: {Us.Reg(us, i, k) == True{} : Bool}) ->
  {Us.Reg(Eg.Users.renew(js, ds, es, us), i, k) == True{} : Bool}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      uses.out(rest, ds, es, Moved(ds, es, j, us), i, k, St.or.no.r(Sd.Name.is_eq(j, k), Eg.Names.has(rest, k), o),
        Us.move.other(Eg.Picked.of(Eg.Entry.names(Nm.Trie.get(Eg.Entry, j, es))), Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)), j, us, i, k, St.or.no.l(Sd.Name.is_eq(j, k), Eg.Names.has(rest, k), o), h))

# FACT: and it is among the users of each of them
def uses.in(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Eg.Entry>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, n: St.In(js, k), u: St.Once(js),
  h: St.In(Eg.Picked.names(Renewed(ds, k, Nm.Trie.get(Eg.Entry, k, es))), i), r: St.In(Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, es)), i) -> {Us.Reg(us, i, k) == True{} : Bool}) -> {Us.Reg(Eg.Users.renew(js, ds, es, us), i, k) == True{} : Bool}:
  match js:
    case Nil{}:
      K.ff({Us.Reg(us, i, k) == True{} : Bool}, n)
    case Con{+j, +rest}:
      {\{True: +e2 => n2 => (+q = Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e2)); %Np.name.eq(j, k, e2) : {Us.Reg(Eg.Users.renew(rest, ds, es, Moved(ds, es, j, us)), i, _) == True{} : Bool}; uses.out(rest, ds, es, Moved(ds, es, j, us), i, j, K.p2.fst(St.Out(rest, j), St.Once(rest), u), Us.move.here(Eg.Picked.of(Eg.Entry.names(Nm.Trie.get(Eg.Entry, j, es))), Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)), j, us, i, St.of.good(Eg.Entry.names(Nm.Trie.get(Eg.Entry, j, es))), renewed.good(Nm.Trie.get(Bk.Def, j, ds), Eg.Entry.names(Nm.Trie.get(Eg.Entry, j, es))), (%q : St.In(Eg.Picked.names(Renewed(ds, _, Nm.Trie.get(Eg.Entry, _, es))), i); h : St.In(Eg.Picked.names(Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es))), i)), x2 => (%q : {Us.Reg(us, i, _) == True{} : Bool}; r((%Np.name.eq(j, k, e2) : St.In(Eg.Entry.names(Nm.Trie.get(Eg.Entry, _, es)), i); St.of.inv(Eg.Entry.names(Nm.Trie.get(Eg.Entry, j, es)), i, x2) : St.In(Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, es)), i))) : {Us.Reg(us, i, j) == True{} : Bool})))); \{False: +e2 => n2 => uses.in(rest, ds, es, Moved(ds, es, j, us), i, k, n2, K.p2.snd(St.Out(rest, j), St.Once(rest), u), h, x2 => Us.move.other(Eg.Picked.of(Eg.Entry.names(Nm.Trie.get(Eg.Entry, j, es))), Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)), j, us, i, k, e2, r(x2))); \{}}} : @b2: Bool -> @+e2: {Sd.Name.is_eq(j, k) == b2 : Bool} -> @n2: {Bool.or(b2, Eg.Names.has(rest, k)) == True{} : Bool} -> {Us.Reg(Eg.Users.renew(rest, ds, es, Moved(ds, es, j, us)), i, k) == True{} : Bool}}(Sd.Name.is_eq(j, k), {==}, n)
