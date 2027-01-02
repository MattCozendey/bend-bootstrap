# The engine: the entries of the defs, and the users of their names
# =================================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/impl.bend as Bd
import ../impl.bend as Eg
import ./sets.bend as St
import ./users.bend as Us
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te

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
    case _ Nt.Side.value{}:
      {==}
    case _ Nt.Side.tree{}:
      {==}
    case Con{_, _} Nt.Side.call{}:
      {==}
# Drop
# ----

def Bare(e: Maybe<&2, Eg.Entry>) -> Maybe<&2, Eg.Entry>:
  Eg.Entry.bare(Eg.Entry.names(e))

def set.Bare(+j: List<&2, Word(8n)>, +es: Nm.Trie<(Eg.Entry)>) -> Nm.Trie<(Eg.Entry)>:
  Nm.Trie.set(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es)


# FACT: a def keeps its names
def drop.names(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Eg.Entry>, +k: List<&2, Word(8n)>) -> {Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(js, es))) == Te.names.get(k, es) : List<&2, List<&2, Word(8n)>>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +t2 = Bare(Nm.Trie.get(Eg.Entry, j, es))
      +t1 = set.Bare(j, es)
      %By.bool.of(Sd.Name.is_eq(j, k), b => {Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, t1)) == Te.names.get(k, es) : List<&2, List<&2, Word(8n)>>}, +e => (%Np.name.eq(j, k, e) : {Eg.Entry.names(Nm.Trie.get(Eg.Entry, _, t1)) == Eg.Entry.names(Nm.Trie.get(Eg.Entry, _, es)) : List<&2, List<&2, Word(8n)>>}; %Equal.sym(Maybe<&2, Eg.Entry>, Nm.Trie.get(Eg.Entry, j, t1), t2, Np.get.same(Eg.Entry, j, t2, es)) : {Eg.Entry.names(_) == Te.names.get(j, es) : List<&2, List<&2, Word(8n)>>}; bare.names(Te.names.get(j, es))), e => (%Equal.sym(Maybe<&2, Eg.Entry>, Nm.Trie.get(Eg.Entry, k, t1), Nm.Trie.get(Eg.Entry, k, es), Np.get.other(Eg.Entry, k, j, t2, es, Np.name.sym(j, k, e))) : {Eg.Entry.names(_) == Te.names.get(k, es) : List<&2, List<&2, Word(8n)>>}; {==})) : {Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(rest, t1))) == _ : List<&2, List<&2, Word(8n)>>}
      drop.names(rest, t1, k)

# FACT: a def that is not dropped keeps its entry
def drop.out(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Eg.Entry>, +k: List<&2, Word(8n)>, +o: St.Out(js, k)) -> {Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(js, es)) == Nm.Trie.get(Eg.Entry, k, es) : Maybe<&2, Eg.Entry>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Np.get.other(Eg.Entry, k, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es, Np.name.sym(j, k, K1.or.l(Sd.Name.is_eq(j, k), Sd.Names.has(rest, k), o))) : {Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(rest, set.Bare(j, es))) == _ : Maybe<&2, Eg.Entry>}
      drop.out(rest, set.Bare(j, es), k, K1.or.r(Sd.Name.is_eq(j, k), Sd.Names.has(rest, k), o))

def drop.none(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Eg.Entry>, +k: List<&2, Word(8n)>, +s: Nt.Side, h: {Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, es), s) == None{} : Maybe<&2, Bui.Out>}) -> {Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(js, es)), s) == None{} : Maybe<&2, Bui.Out>}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      +t2 = set.Bare(j, es)
      +t1 = Bare(Nm.Trie.get(Eg.Entry, j, es))
      drop.none(rest, t2, k, s, By.bool.of(Sd.Name.is_eq(j, k), b => {Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, t2), s) == None{} : Maybe<&2, Bui.Out>}, +e => (%Np.name.eq(j, k, e) : {Eg.Entry.out(Nm.Trie.get(Eg.Entry, _, t2), s) == None{} : Maybe<&2, Bui.Out>}; %Equal.sym(Maybe<&2, Eg.Entry>, Nm.Trie.get(Eg.Entry, j, t2), t1, Np.get.same(Eg.Entry, j, t1, es)) : {Eg.Entry.out(_, s) == None{} : Maybe<&2, Bui.Out>}; bare.out(Te.names.get(j, es), s)), e => (%Equal.sym(Maybe<&2, Eg.Entry>, Nm.Trie.get(Eg.Entry, k, t2), Nm.Trie.get(Eg.Entry, k, es), Np.get.other(Eg.Entry, k, j, t1, es, Np.name.sym(j, k, e))) : {Eg.Entry.out(_, s) == None{} : Maybe<&2, Bui.Out>}; h)))

# FACT: a def that is dropped has no object
def drop.in(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Eg.Entry>, +k: List<&2, Word(8n)>, +s: Nt.Side, i: St.In(js, k)) -> {Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(js, es)), s) == None{} : Maybe<&2, Bui.Out>}:
  match js:
    case Nil{}:
      K1.ff({Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, es), s) == None{} : Maybe<&2, Bui.Out>}, i)
    case Con{+j, +rest}:
      +t1 = set.Bare(j, es)
      By.bool.of(Sd.Name.is_eq(j, k), b => @i2: K1.Yes(Bool.or(b, Sd.Names.has(rest, k))) -> {Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(rest, t1)), s) == None{} : Maybe<&2, Bui.Out>}, +e => i2 => drop.none(rest, t1, k, s, (%Np.name.eq(j, k, e) : {Eg.Entry.out(Nm.Trie.get(Eg.Entry, _, t1), s) == None{} : Maybe<&2, Bui.Out>}; %Equal.sym(Maybe<&2, Eg.Entry>, Nm.Trie.get(Eg.Entry, j, t1), Bare(Nm.Trie.get(Eg.Entry, j, es)), Np.get.same(Eg.Entry, j, Bare(Nm.Trie.get(Eg.Entry, j, es)), es)) : {Eg.Entry.out(_, s) == None{} : Maybe<&2, Bui.Out>}; bare.out(Te.names.get(j, es), s) : {Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, t1), s) == None{} : Maybe<&2, Bui.Out>})), e => i2 => drop.in(rest, t1, k, s, i2))(i)

# Renew
# -----

# the names that the def k uses after a move. e: its entry before
def Renewed(ds: Nm.Trie<Bk.Def>, k: List<&2, Word(8n)>, e: Maybe<&2, Eg.Entry>) -> Eg.Picked:
  Eg.Names.renewed(Nm.Trie.get(Bk.Def, k, ds), Eg.Entry.names(e))

def names.Renewed(ds: Nm.Trie<Bk.Def>, +j: List<&2, Word(8n)>, es: Nm.Trie<(Eg.Entry)>) -> List<&2, List<&2, Word(8n)>>:
  Eg.Picked.names(Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)))

def set.bare(+j: List<&2, Word(8n)>, ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<(Eg.Entry)>) -> Nm.Trie<(Eg.Entry)>:
  Nm.Trie.set(Eg.Entry, j, Eg.Entry.bare(names.Renewed(ds, j, es)), es)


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
      %Np.get.other(Eg.Entry, k, j, Eg.Entry.bare(names.Renewed(ds, j, es)), es, Np.name.sym(j, k, K1.or.l(Sd.Name.is_eq(j, k), Sd.Names.has(rest, k), o))) : {Nm.Trie.get(Eg.Entry, k, Eg.Entries.renew(rest, ds, set.bare(j, ds, es))) == _ : Maybe<&2, Eg.Entry>}
      renew.out(rest, ds, set.bare(j, ds, es), k, K1.or.r(Sd.Name.is_eq(j, k), Sd.Names.has(rest, k), o))

# FACT: a def that is done again uses its old names and those in its term
def renew.in(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Eg.Entry>, +k: List<&2, Word(8n)>, i: St.In(js, k), +u: St.Once(js)) ->
  {Nm.Trie.get(Eg.Entry, k, Eg.Entries.renew(js, ds, es)) == Eg.Entry.bare(names.Renewed(ds, k, es)) : Maybe<&2, Eg.Entry>}:
  match js:
    case Nil{}:
      K1.ff({Nm.Trie.get(Eg.Entry, k, es) == Eg.Entry.bare(names.Renewed(ds, k, es)) : Maybe<&2, Eg.Entry>}, i)
    case Con{+j, +rest}:
      -t1 = Eg.Entries.renew(rest, ds, set.bare(j, ds, es))
      By.bool.of(Sd.Name.is_eq(j, k), b => @i2: K1.Yes(Bool.or(b, Sd.Names.has(rest, k))) -> {Nm.Trie.get(Eg.Entry, k, t1) == Eg.Entry.bare(names.Renewed(ds, k, es)) : Maybe<&2, Eg.Entry>}, +e => i2 => (%Np.name.eq(j, k, e) : {Nm.Trie.get(Eg.Entry, _, t1) == Eg.Entry.bare(Eg.Picked.names(Renewed(ds, _, Nm.Trie.get(Eg.Entry, _, es)))) : Maybe<&2, Eg.Entry>}; (%Np.get.same(Eg.Entry, j, Eg.Entry.bare(names.Renewed(ds, j, es)), es) : {Nm.Trie.get(Eg.Entry, j, t1) == _ : Maybe<&2, Eg.Entry>}; renew.out(rest, ds, set.bare(j, ds, es), j, K1.p2.fst(St.Out(rest, j), St.Once(rest), u)))), e => i2 => (%Np.get.other(Eg.Entry, k, j, Eg.Entry.bare(names.Renewed(ds, j, es)), es, Np.name.sym(j, k, e)) : {Nm.Trie.get(Eg.Entry, k, t1) == Eg.Entry.bare(Eg.Picked.names(Renewed(ds, k, _))) : Maybe<&2, Eg.Entry>}; renew.in(rest, ds, set.bare(j, ds, es), k, i2, K1.p2.snd(St.Out(rest, j), St.Once(rest), u))))(i)

# Users
# -----

# what a move does to the users for the def j
def Moved(+ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Eg.Entry>, +j: List<&2, Word(8n)>, us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  Eg.Users.move(Eg.Picked.of(Te.names.get(j, es)), Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)), j, us)

def uses.out(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Eg.Entry>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +o: St.Out(js, k), h: K1.Yes(Us.Reg(us, i, k))) ->
  K1.Yes(Us.Reg(Eg.Users.renew(js, ds, es, us), i, k)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      uses.out(rest, ds, es, Moved(ds, es, j, us), i, k, K1.or.r(Sd.Name.is_eq(j, k), Sd.Names.has(rest, k), o),
        Us.move.other(Eg.Picked.of(Te.names.get(j, es)), Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es)), j, us, i, k, K1.or.l(Sd.Name.is_eq(j, k), Sd.Names.has(rest, k), o), h))

# FACT: and it is among the users of each of them
def uses.in(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +es: Nm.Trie<Eg.Entry>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, n: St.In(js, k), u: St.Once(js),
  h: St.In(names.Renewed(ds, k, es), i), r: St.In(Te.names.get(k, es), i) -> K1.Yes(Us.Reg(us, i, k))) -> K1.Yes(Us.Reg(Eg.Users.renew(js, ds, es, us), i, k)):
  match js:
    case Nil{}:
      K1.ff(K1.Yes(Us.Reg(us, i, k)), n)
    case Con{+j, +rest}:
      +t3 = Renewed(ds, j, Nm.Trie.get(Eg.Entry, j, es))
      +t2 = Moved(ds, es, j, us)
      +t1 = Te.names.get(j, es)
      {\{True: +e2 => n2 => (+q = Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e2)); %Np.name.eq(j, k, e2) : K1.Yes(Us.Reg(Eg.Users.renew(rest, ds, es, t2), i, _)); uses.out(rest, ds, es, t2, i, j, K1.p2.fst(St.Out(rest, j), St.Once(rest), u), Us.move.here(Eg.Picked.of(t1), t3, j, us, i, St.of.good(t1), renewed.good(Nm.Trie.get(Bk.Def, j, ds), t1), (%q : St.In(Eg.Picked.names(Renewed(ds, _, Nm.Trie.get(Eg.Entry, _, es))), i); h : St.In(names.Renewed(ds, j, es), i)), x2 => (%q : K1.Yes(Us.Reg(us, i, _)); r((%Np.name.eq(j, k, e2) : St.In(Eg.Entry.names(Nm.Trie.get(Eg.Entry, _, es)), i); St.of.inv(t1, i, x2) : St.In(Te.names.get(k, es), i))) : K1.Yes(Us.Reg(us, i, j)))))); \{False: e2 => n2 => uses.in(rest, ds, es, t2, i, k, n2, K1.p2.snd(St.Out(rest, j), St.Once(rest), u), h, x2 => Us.move.other(Eg.Picked.of(t1), t3, j, us, i, k, e2, r(x2))); \{}}} : @b2: Bool -> @+e2: {Sd.Name.is_eq(j, k) == b2 : Bool} -> @n2: K1.Yes(Bool.or(b2, Sd.Names.has(rest, k))) -> K1.Yes(Us.Reg(Eg.Users.renew(rest, ds, es, t2), i, k))}(Sd.Name.is_eq(j, k), {==}, n)
