# The engine: the tables of a book, name by name
# ==============================================

import Base
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../impl.bend as Inc
import ../core.bend as Eg
import ./sets.bend as St

# A fresh compile
# ---------------

# what Nv.Sigs.of has for the def d is its signature, with or without a type
def sig.core(d: Bk.Def, +rest: List<&2, Bk.Def>) -> {Nm.Trie.get(Nv.Sig, Bd.Def.name(d), Nv.Sigs.of(Con{d, rest})) == Eg.Sig.of(Some{Bd.Def.core(d)}) : Maybe<&2, Nv.Sig>}:
  match d:
    case Bk.Def{+k, _, +v, _}:
      +x = {Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))} : Maybe<&2, Nv.Sig>}
      Equal.trans(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nm.Trie.set(Nv.Sig, k, x, Nv.Sigs.of(rest))), x, Nm.Trie.get(Nv.Sig, k, Nm.Trie.set(Nv.Sig, k, x, Nm.Trie.empty{})),
        Np.get.same(Nv.Sig, k, x, Nv.Sigs.of(rest)),
        Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nm.Trie.set(Nv.Sig, k, x, Nm.Trie.empty{})), x, Np.get.same(Nv.Sig, k, x, Nm.Trie.empty{})))

def sig.rest(d: Bk.Def, +rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool}) -> {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(Con{d, rest})) == Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(rest)) : Maybe<&2, Nv.Sig>}:
  match d:
    case Bk.Def{+j, _, +v, _}:
      Np.get.other(Nv.Sig, k, j, Some{Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))}, Nv.Sigs.of(rest), Np.name.sym(j, k, n))

def def.here(+d: Bk.Def, +rest: List<&2, Bk.Def>) -> {Nm.Trie.get(Bk.Def, Bd.Def.name(d), Bd.Defs.of(Con{d, rest})) == Some{Bd.Def.core(d)} : Maybe<&2, Bk.Def>}:
  Np.get.same(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, Bd.Defs.of(rest))

def def.rest(+d: Bk.Def, +rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool}) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)) : Maybe<&2, Bk.Def>}:
  Np.get.other(Bk.Def, k, Bd.Def.name(d), Some{Bd.Def.core(d)}, Bd.Defs.of(rest), Np.name.sym(Bd.Def.name(d), k, n))

def sigs.fresh.if(b: Bool, +d: Bk.Def, +rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(Bd.Def.name(d), k) == b : Bool}, ih: {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(rest)) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest))) : Maybe<&2, Nv.Sig>}) ->
  {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(Con{d, rest})) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest}))) : Maybe<&2, Nv.Sig>}:
  match b:
    case True{}:
      %Np.name.eq(Bd.Def.name(d), k, e) : {Nm.Trie.get(Nv.Sig, _, Nv.Sigs.of(Con{d, rest})) == Eg.Sig.of(Nm.Trie.get(Bk.Def, _, Bd.Defs.of(Con{d, rest}))) : Maybe<&2, Nv.Sig>}
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Bd.Defs.of(Con{d, rest})), Some{Bd.Def.core(d)}, def.here(d, rest)) : {Nm.Trie.get(Nv.Sig, Bd.Def.name(d), Nv.Sigs.of(Con{d, rest})) == Eg.Sig.of(_) : Maybe<&2, Nv.Sig>}
      sig.core(d, rest)
    case False{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)), def.rest(d, rest, k, e)) : {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(Con{d, rest})) == Eg.Sig.of(_) : Maybe<&2, Nv.Sig>}
      %Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(Con{d, rest})), Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(rest)), sig.rest(d, rest, k, e)) : {_ == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest))) : Maybe<&2, Nv.Sig>}
      ih

# the signatures of a book are those of its defs
def sigs.fresh(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds))) : Maybe<&2, Nv.Sig>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      sigs.fresh.if(Sd.Name.is_eq(Bd.Def.name(d), k), d, rest, k, {==}, sigs.fresh(rest, k))

def core.name(d: Bk.Def) -> {Bd.Def.name(Bd.Def.core(d)) == Bd.Def.name(d) : List<&2, Word(8n)>}:
  match d:
    case Bk.Def{_, _, _, _}:
      {==}

def ifs.fresh.if(b: Bool, +d: Bk.Def, +rest: List<&2, Bk.Def>, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(Bd.Def.name(d), k) == b : Bool},
  ih: {Nm.Trie.get(Bd.Iface, k, Bd.Defs.ifaces(~Tune.limits(), rest, fd, sg, t)) == Eg.Iface.of(~Tune.limits(), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)), fd, sg, t) : Maybe<&2, Bd.Iface>}) ->
  {Nm.Trie.get(Bd.Iface, k, Nm.Trie.set(Bd.Iface, Bd.Def.name(d), Some{Bd.Def.iface(~Tune.limits(), fd, sg, t, Bd.Def.core(d))}, Bd.Defs.ifaces(~Tune.limits(), rest, fd, sg, t))) == Eg.Iface.of(~Tune.limits(), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})), fd, sg, t) : Maybe<&2, Bd.Iface>}:
  match b:
    case True{}:
      %Np.name.eq(Bd.Def.name(d), k, e) : {Nm.Trie.get(Bd.Iface, _, Nm.Trie.set(Bd.Iface, Bd.Def.name(d), Some{Bd.Def.iface(~Tune.limits(), fd, sg, t, Bd.Def.core(d))}, Bd.Defs.ifaces(~Tune.limits(), rest, fd, sg, t))) == Eg.Iface.of(~Tune.limits(), Nm.Trie.get(Bk.Def, _, Bd.Defs.of(Con{d, rest})), fd, sg, t) : Maybe<&2, Bd.Iface>}
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Bd.Defs.of(Con{d, rest})), Some{Bd.Def.core(d)}, def.here(d, rest)) :
        {Nm.Trie.get(Bd.Iface, Bd.Def.name(d), Nm.Trie.set(Bd.Iface, Bd.Def.name(d), Some{Bd.Def.iface(~Tune.limits(), fd, sg, t, Bd.Def.core(d))}, Bd.Defs.ifaces(~Tune.limits(), rest, fd, sg, t))) == Eg.Iface.of(~Tune.limits(), _, fd, sg, t) : Maybe<&2, Bd.Iface>}
      Np.get.same(Bd.Iface, Bd.Def.name(d), Some{Bd.Def.iface(~Tune.limits(), fd, sg, t, Bd.Def.core(d))}, Bd.Defs.ifaces(~Tune.limits(), rest, fd, sg, t))
    case False{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)), def.rest(d, rest, k, e)) :
        {Nm.Trie.get(Bd.Iface, k, Nm.Trie.set(Bd.Iface, Bd.Def.name(d), Some{Bd.Def.iface(~Tune.limits(), fd, sg, t, Bd.Def.core(d))}, Bd.Defs.ifaces(~Tune.limits(), rest, fd, sg, t))) == Eg.Iface.of(~Tune.limits(), _, fd, sg, t) : Maybe<&2, Bd.Iface>}
      %Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Nm.Trie.set(Bd.Iface, Bd.Def.name(d), Some{Bd.Def.iface(~Tune.limits(), fd, sg, t, Bd.Def.core(d))}, Bd.Defs.ifaces(~Tune.limits(), rest, fd, sg, t))), Nm.Trie.get(Bd.Iface, k, Bd.Defs.ifaces(~Tune.limits(), rest, fd, sg, t)),
        Np.get.other(Bd.Iface, k, Bd.Def.name(d), Some{Bd.Def.iface(~Tune.limits(), fd, sg, t, Bd.Def.core(d))}, Bd.Defs.ifaces(~Tune.limits(), rest, fd, sg, t), Np.name.sym(Bd.Def.name(d), k, e))) : {_ == Eg.Iface.of(~Tune.limits(), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)), fd, sg, t) : Maybe<&2, Bd.Iface>}
      ih

# and so are the Iface
def ifs.fresh(ds: List<&2, Bk.Def>, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Bd.Iface, k, Bd.Defs.ifaces(~Tune.limits(), ds, fd, sg, t)) == Eg.Iface.of(~Tune.limits(), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), fd, sg, t) : Maybe<&2, Bd.Iface>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Bd.Def.name(Bd.Def.core(d)), Bd.Def.name(d), core.name(d)) :
        {Nm.Trie.get(Bd.Iface, k, Nm.Trie.set(Bd.Iface, _, Some{Bd.Def.iface(~Tune.limits(), fd, sg, t, Bd.Def.core(d))}, Bd.Defs.ifaces(~Tune.limits(), rest, fd, sg, t))) == Eg.Iface.of(~Tune.limits(), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})), fd, sg, t) : Maybe<&2, Bd.Iface>}
      ifs.fresh.if(Sd.Name.is_eq(Bd.Def.name(d), k), d, rest, fd, sg, t, k, {==}, ifs.fresh(rest, fd, sg, t, k))

# Names that are nowhere
# ----------------------

# the names after those of a list
def names.after(ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, o: St.Out(Eg.Defs.names(ds, js), k)) -> St.Out(js, k):
  match ds:
    case Nil{}:
      o
    case Con{+d, +rest}:
      names.after(rest, js, k, Bo.or.f.r(Sd.Name.is_eq(Bd.Def.name(d), k), Eg.Names.has(Eg.Defs.names(rest, js), k), o))

# a name that is not one of the defs ds has no def there
def defs.none(ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +o: St.Out(Eg.Defs.names(ds, js), k)) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)), def.rest(d, rest, k, Bo.or.f.l(Sd.Name.is_eq(Bd.Def.name(d), k), Eg.Names.has(Eg.Defs.names(rest, js), k), o))) : {_ == None{} : Maybe<&2, Bk.Def>}
      defs.none(rest, js, k, Bo.or.f.r(Sd.Name.is_eq(Bd.Def.name(d), k), Eg.Names.has(Eg.Defs.names(rest, js), k), o))

def trie.after(-V: Data, t: Nm.Trie<V>, +js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, o: St.Out(Eg.Trie.names(V, t, js), k)) -> St.Out(js, k):
  match t:
    case Nm.Trie.empty{}:
      o
    case Nm.Trie.node{_, +j, _, +lo, +hi}:
      trie.after(V, hi, js, k, trie.after(V, lo, Eg.Trie.names(V, hi, js), k, Bo.or.f.r(Sd.Name.is_eq(j, k), Eg.Names.has(Eg.Trie.names(V, lo, Eg.Trie.names(V, hi, js)), k), o)))

def find.none.if(-V: Data, z: Bool, -v: Maybe<&2, V>, -a: Maybe<&2, V>, -b: Maybe<&2, V>, p: {a == None{} : Maybe<&2, V>}, q: {b == None{} : Maybe<&2, V>}) -> {Nm.Find.if(V, False{}, z, v, u => a, u => b) == None{} : Maybe<&2, V>}:
  match z:
    case True{}:
      p
    case False{}:
      q

def find.none(-V: Data, t: Nm.Trie<V>, +js: List<&2, List<&2, Word(8n)>>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, +o: St.Out(Eg.Trie.names(V, t, js), k)) -> {Nm.Trie.find(V, t, b, h, k) == None{} : Maybe<&2, V>}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      +r = Bo.or.f.r(Sd.Name.is_eq(j, k), Eg.Names.has(Eg.Trie.names(V, lo, Eg.Trie.names(V, hi, js)), k), o)
      %Equal.sym(Bool, Nm.Node.has(i, j, h, k), False{}, Np.same.f(U32.is_eq(i, h), j, k, Bo.or.f.l(Sd.Name.is_eq(j, k), Eg.Names.has(Eg.Trie.names(V, lo, Eg.Trie.names(V, hi, js)), k), o))) :
        {Nm.Find.if(V, _, Nm.Bit.is_zero(b), v, u => Nm.Trie.find(V, lo, U32.shr(b), h, k), u => Nm.Trie.find(V, hi, U32.shr(b), h, k)) == None{} : Maybe<&2, V>}
      find.none.if(V, Nm.Bit.is_zero(b), v, Nm.Trie.find(V, lo, U32.shr(b), h, k), Nm.Trie.find(V, hi, U32.shr(b), h, k),
        find.none(V, lo, Eg.Trie.names(V, hi, js), U32.shr(b), h, k, r), find.none(V, hi, js, U32.shr(b), h, k, trie.after(V, lo, Eg.Trie.names(V, hi, js), k, r)))

# a name that is not one of the trie t has nothing there
def trie.none(-V: Data, +t: Nm.Trie<V>, +js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, o: St.Out(Eg.Trie.names(V, t, js), k)) -> {Nm.Trie.get(V, k, t) == None{} : Maybe<&2, V>}:
  Np.to.get(V, m => {m == None{} : Maybe<&2, V>}, k, t, find.none(V, t, js, Nm.Name.hash(k), Nm.Name.hash(k), k, o))

# Edits
# -----

def edit.out(es: List<&2, Inc.DefDelta>, +t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, +o: St.Out(Eg.Edits.names(es), k)) -> {Nm.Trie.get(Bk.Def, k, Eg.Defs.edit(es, t)) == Nm.Trie.get(Bk.Def, k, t) : Maybe<&2, Bk.Def>}:
  match es:
    case Nil{}:
      {==}
    case Con{Inc.DefDelta.upsert{+d}, +rest}:
      +n = Bo.or.f.l(Sd.Name.is_eq(Bd.Def.name(d), k), Eg.Names.has(Eg.Edits.names(rest), k), o)
      %Np.get.other(Bk.Def, k, Bd.Def.name(d), Some{Bd.Def.core(d)}, t, Np.name.sym(Bd.Def.name(d), k, n)) : {Nm.Trie.get(Bk.Def, k, Eg.Defs.edit(rest, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t))) == _ : Maybe<&2, Bk.Def>}
      edit.out(rest, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t), k, Bo.or.f.r(Sd.Name.is_eq(Bd.Def.name(d), k), Eg.Names.has(Eg.Edits.names(rest), k), o))
    case Con{Inc.DefDelta.remove{+j}, +rest}:
      +n = Bo.or.f.l(Sd.Name.is_eq(j, k), Eg.Names.has(Eg.Edits.names(rest), k), o)
      %Np.get.other(Bk.Def, k, j, None{}, t, Np.name.sym(j, k, n)) : {Nm.Trie.get(Bk.Def, k, Eg.Defs.edit(rest, Nm.Trie.set(Bk.Def, j, None{}, t))) == _ : Maybe<&2, Bk.Def>}
      edit.out(rest, Nm.Trie.set(Bk.Def, j, None{}, t), k, Bo.or.f.r(Sd.Name.is_eq(j, k), Eg.Names.has(Eg.Edits.names(rest), k), o))

# signatures that are done again
def redo.out(js: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +o: St.Out(js, k)) -> {Nm.Trie.get(Nv.Sig, k, Eg.Sigs.redo(js, t, sg)) == Nm.Trie.get(Nv.Sig, k, sg) : Maybe<&2, Nv.Sig>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Np.get.other(Nv.Sig, k, j, Eg.Sig.of(Nm.Trie.get(Bk.Def, j, t)), sg, Np.name.sym(j, k, Bo.or.f.l(Sd.Name.is_eq(j, k), Eg.Names.has(rest, k), o))) :
        {Nm.Trie.get(Nv.Sig, k, Eg.Sigs.redo(rest, t, Nm.Trie.set(Nv.Sig, j, Eg.Sig.of(Nm.Trie.get(Bk.Def, j, t)), sg))) == _ : Maybe<&2, Nv.Sig>}
      redo.out(rest, t, Nm.Trie.set(Nv.Sig, j, Eg.Sig.of(Nm.Trie.get(Bk.Def, j, t)), sg), k, Bo.or.f.r(Sd.Name.is_eq(j, k), Eg.Names.has(rest, k), o))

# once the signature of k is right, it stays right
def redo.right.if(b: Bool, +j: List<&2, Word(8n)>, +t: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, h: {Nm.Trie.get(Nv.Sig, k, sg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Nv.Sig>}) ->
  {Nm.Trie.get(Nv.Sig, k, Nm.Trie.set(Nv.Sig, j, Eg.Sig.of(Nm.Trie.get(Bk.Def, j, t)), sg)) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Nv.Sig>}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Nm.Trie.get(Nv.Sig, _, Nm.Trie.set(Nv.Sig, j, Eg.Sig.of(Nm.Trie.get(Bk.Def, j, t)), sg)) == Eg.Sig.of(Nm.Trie.get(Bk.Def, _, t)) : Maybe<&2, Nv.Sig>}
      Np.get.same(Nv.Sig, j, Eg.Sig.of(Nm.Trie.get(Bk.Def, j, t)), sg)
    case False{}:
      %Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nm.Trie.set(Nv.Sig, j, Eg.Sig.of(Nm.Trie.get(Bk.Def, j, t)), sg)), Nm.Trie.get(Nv.Sig, k, sg), Np.get.other(Nv.Sig, k, j, Eg.Sig.of(Nm.Trie.get(Bk.Def, j, t)), sg, Np.name.sym(j, k, e))) :
        {_ == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Nv.Sig>}
      h

def redo.right(js: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, h: {Nm.Trie.get(Nv.Sig, k, sg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Nv.Sig>}) ->
  {Nm.Trie.get(Nv.Sig, k, Eg.Sigs.redo(js, t, sg)) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Nv.Sig>}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      redo.right(rest, t, Nm.Trie.set(Nv.Sig, j, Eg.Sig.of(Nm.Trie.get(Bk.Def, j, t)), sg), k, redo.right.if(Sd.Name.is_eq(j, k), j, t, sg, k, {==}, h))

def redo.in.if(b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, i: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool},
  next: St.In(rest, k) -> {Nm.Trie.get(Nv.Sig, k, Eg.Sigs.redo(rest, t, Nm.Trie.set(Nv.Sig, j, Eg.Sig.of(Nm.Trie.get(Bk.Def, j, t)), sg))) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Nv.Sig>}) ->
  {Nm.Trie.get(Nv.Sig, k, Eg.Sigs.redo(rest, t, Nm.Trie.set(Nv.Sig, j, Eg.Sig.of(Nm.Trie.get(Bk.Def, j, t)), sg))) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Nv.Sig>}:
  match b:
    case True{}:
      redo.right(rest, t, Nm.Trie.set(Nv.Sig, j, Eg.Sig.of(Nm.Trie.get(Bk.Def, j, t)), sg), k,
        (%Np.name.eq(j, k, e) : {Nm.Trie.get(Nv.Sig, _, Nm.Trie.set(Nv.Sig, j, Eg.Sig.of(Nm.Trie.get(Bk.Def, j, t)), sg)) == Eg.Sig.of(Nm.Trie.get(Bk.Def, _, t)) : Maybe<&2, Nv.Sig>};
          Np.get.same(Nv.Sig, j, Eg.Sig.of(Nm.Trie.get(Bk.Def, j, t)), sg) : {Nm.Trie.get(Nv.Sig, k, Nm.Trie.set(Nv.Sig, j, Eg.Sig.of(Nm.Trie.get(Bk.Def, j, t)), sg)) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Nv.Sig>}))
    case False{}:
      next(i)

def redo.in(js: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, i: St.In(js, k)) -> {Nm.Trie.get(Nv.Sig, k, Eg.Sigs.redo(js, t, sg)) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Nv.Sig>}:
  match js:
    case Nil{}:
      K.ff({Nm.Trie.get(Nv.Sig, k, sg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Nv.Sig>}, i)
    case Con{+j, +rest}:
      redo.in.if(Sd.Name.is_eq(j, k), j, rest, t, sg, k, {==}, i, x => redo.in(rest, t, Nm.Trie.set(Nv.Sig, j, Eg.Sig.of(Nm.Trie.get(Bk.Def, j, t)), sg), k, x))
