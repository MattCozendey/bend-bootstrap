# The engine: the tables of a book, name by name
# ==============================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Build/impl.bend as Bd
import ../../impl.bend as Inc
import ../impl.bend as Eg
import ./sets.bend as St
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/kit.bend as K1
import ../../../Compiler/Drive/proofs/terms.bend as Te
import ../../../Compiler/Naive/proofs/terms.bend as Te2
import ./terms.bend as Te3

# A fresh compile
# ---------------

# what Nv.Sigs.of has for the def d is its signature, with or without a type

def def.here(+d: Bk.Def, +rest: List<&2, Bk.Def>) -> {Nm.Trie.get(Bk.Def, Bd.Def.name(d), Bd.Defs.of(Con{d, rest})) == Some{Bd.Def.core(d)} : Maybe<&2, Bk.Def>}:
  Np.get.same(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, Bd.Defs.of(rest))

def def.rest(+d: Bk.Def, +rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, n: K1.No(Te3.is_eq.name(d, k))) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})) == Te.get.of(k, rest) : Maybe<&2, Bk.Def>}:
  Np.get.other(Bk.Def, k, Bd.Def.name(d), Some{Bd.Def.core(d)}, Bd.Defs.of(rest), Np.name.sym(Bd.Def.name(d), k, n))

# the signatures of a book are those of its defs
def sigs.fresh(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Te2.get.of(k, ds) == Eg.Sig.of(Te.get.of(k, ds)) : Maybe<&2, Nv.Sig>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      -t3 = Nv.Sigs.of(Con{d, rest})
      -t2 = Bd.Defs.of(Con{d, rest})
      -t1 = Nm.Trie.get(Nv.Sig, k, t3)
      By.bool.of(Te3.is_eq.name(d, k), b => {t1 == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, t2)) : Maybe<&2, Nv.Sig>}, +e => (%Np.name.eq(Bd.Def.name(d), k, e) : {Nm.Trie.get(Nv.Sig, _, t3) == Eg.Sig.of(Nm.Trie.get(Bk.Def, _, t2)) : Maybe<&2, Nv.Sig>}; %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), t2), Some{Bd.Def.core(d)}, def.here(d, rest)) : {Nm.Trie.get(Nv.Sig, Bd.Def.name(d), t3) == Eg.Sig.of(_) : Maybe<&2, Nv.Sig>}; {\{Bk.Def: +k2 => _ => v => _ => (+x = {Some{Te2.of.is_fun(v)} : Maybe<&2, Nv.Sig>}; (%Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k2, Nm.Trie.set(Nv.Sig, k2, x, Nm.Trie.empty{})), x, Np.get.same(Nv.Sig, k2, x, Nm.Trie.empty{})) : {Nm.Trie.get(Nv.Sig, k2, Nm.Trie.set(Nv.Sig, k2, x, Nv.Sigs.of(rest))) == _ : Maybe<&2, Nv.Sig>}; Np.get.same(Nv.Sig, k2, x, Nv.Sigs.of(rest)))); \{}} : @d2: Bk.Def -> {Nm.Trie.get(Nv.Sig, Bd.Def.name(d2), Nv.Sigs.of(Con{d2, rest})) == Eg.Sig.of(Some{Bd.Def.core(d2)}) : Maybe<&2, Nv.Sig>}}(d)), +e => (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, t2), Te.get.of(k, rest), def.rest(d, rest, k, e)) : {t1 == Eg.Sig.of(_) : Maybe<&2, Nv.Sig>}; %Equal.sym(Maybe<&2, Nv.Sig>, t1, Te2.get.of(k, rest), {\{Bk.Def: +j => _ => v2 => _ => n2 => Np.get.other(Nv.Sig, k, j, Some{Te2.of.is_fun(v2)}, Nv.Sigs.of(rest), Np.name.sym(j, k, n2)); \{}} : @d3: Bk.Def -> @n2: K1.No(Te3.is_eq.name(d3, k)) -> {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(Con{d3, rest})) == Te2.get.of(k, rest) : Maybe<&2, Nv.Sig>}}(d, e)) : {_ == Eg.Sig.of(Te.get.of(k, rest)) : Maybe<&2, Nv.Sig>}; sigs.fresh(rest, k)))

# and so are the Iface
def ifs.fresh(ds: List<&2, Bk.Def>, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Bd.Iface, k, Bd.Defs.ifaces(ds, fd, sg, t)) == Eg.Iface.of(Te.get.of(k, ds), fd, sg, t) : Maybe<&2, Bd.Iface>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      -t5 = Bd.Defs.of(Con{d, rest})
      +t4 = Bd.Def.name(d)
      +t3 = Bd.Def.iface(fd, sg, t, Bd.Def.core(d))
      +t2 = Bd.Defs.ifaces(rest, fd, sg, t)
      -t1 = Nm.Trie.set(Bd.Iface, t4, Some{t3}, t2)
      -t6 = Nm.Trie.get(Bd.Iface, k, t1)
      %Equal.sym(List<&2, Word(8n)>, Bd.Def.name(Bd.Def.core(d)), t4, {\{Bk.Def: _ => _ => _ => _ => {==}; \{}} : @d2: Bk.Def -> {Bd.Def.name(Bd.Def.core(d2)) == Bd.Def.name(d2) : List<&2, Word(8n)>}}(d)) :
        {Nm.Trie.get(Bd.Iface, k, Nm.Trie.set(Bd.Iface, _, Some{t3}, t2)) == Eg.Iface.of(Te.get.of(k, ds), fd, sg, t) : Maybe<&2, Bd.Iface>}
      By.bool.of(Te3.is_eq.name(d, k), b => {t6 == Eg.Iface.of(Nm.Trie.get(Bk.Def, k, t5), fd, sg, t) : Maybe<&2, Bd.Iface>}, +e => (%Np.name.eq(t4, k, e) : {Nm.Trie.get(Bd.Iface, _, t1) == Eg.Iface.of(Nm.Trie.get(Bk.Def, _, t5), fd, sg, t) : Maybe<&2, Bd.Iface>}; %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, t4, t5), Some{Bd.Def.core(d)}, def.here(d, rest)) : {Nm.Trie.get(Bd.Iface, t4, t1) == Eg.Iface.of(_, fd, sg, t) : Maybe<&2, Bd.Iface>}; Np.get.same(Bd.Iface, t4, Some{t3}, t2)), +e => (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, t5), Te.get.of(k, rest), def.rest(d, rest, k, e)) : {t6 == Eg.Iface.of(_, fd, sg, t) : Maybe<&2, Bd.Iface>}; %Equal.sym(Maybe<&2, Bd.Iface>, t6, Nm.Trie.get(Bd.Iface, k, t2), Np.get.other(Bd.Iface, k, t4, Some{t3}, t2, Np.name.sym(t4, k, e))) : {_ == Eg.Iface.of(Te.get.of(k, rest), fd, sg, t) : Maybe<&2, Bd.Iface>}; ifs.fresh(rest, fd, sg, t, k)))

# Names that are nowhere
# ----------------------

# the names after those of a list
def names.after(ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, o: St.Out(Eg.Defs.names(ds, js), k)) -> St.Out(js, k):
  match ds:
    case Nil{}:
      o
    case Con{+d, +rest}:
      names.after(rest, js, k, K1.or.r(Te3.is_eq.name(d, k), Sd.Names.has(Eg.Defs.names(rest, js), k), o))

# a name that is not one of the defs ds has no def there
def defs.none(ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +o: St.Out(Eg.Defs.names(ds, js), k)) -> {Te.get.of(k, ds) == None{} : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(Maybe<&2, Bk.Def>, Te.get.of(k, ds), Te.get.of(k, rest), def.rest(d, rest, k, K1.or.l(Te3.is_eq.name(d, k), Sd.Names.has(Eg.Defs.names(rest, js), k), o))) : {_ == None{} : Maybe<&2, Bk.Def>}
      defs.none(rest, js, k, K1.or.r(Te3.is_eq.name(d, k), Sd.Names.has(Eg.Defs.names(rest, js), k), o))

def trie.after(-V: Data, t: Nm.Trie<V>, +js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, o: St.Out(Eg.Trie.names(V, t, js), k)) -> St.Out(js, k):
  match t:
    case Nm.Trie.empty{}:
      o
    case Nm.Trie.node{_, +j, _, +lo, +hi}:
      trie.after(V, hi, js, k, trie.after(V, lo, Eg.Trie.names(V, hi, js), k, K1.or.r(Sd.Name.is_eq(j, k), Sd.Names.has(Eg.Trie.names(V, lo, Eg.Trie.names(V, hi, js)), k), o)))

def find.none(-V: Data, t: Nm.Trie<V>, +js: List<&2, List<&2, Word(8n)>>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, +o: St.Out(Eg.Trie.names(V, t, js), k)) -> {Nm.Trie.find(V, t, b, h, k) == None{} : Maybe<&2, V>}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      -t1 = Sd.Names.has(Eg.Trie.names(V, lo, Eg.Trie.names(V, hi, js)), k)
      +r = K1.or.r(Sd.Name.is_eq(j, k), t1, o)
      %Equal.sym(Bool, Nm.Node.has(i, j, h, k), False{}, Np.same.f(U32.is_eq(i, h), j, k, K1.or.l(Sd.Name.is_eq(j, k), t1, o))) :
        {Nm.Find.if(V, _, Nm.Bit.is_zero(b), v, u => Nm.Trie.find(V, lo, U32.shr(b), h, k), u => Nm.Trie.find(V, hi, U32.shr(b), h, k)) == None{} : Maybe<&2, V>}
      By.bool(Nm.Bit.is_zero(b), z => {Nm.Find.if(V, False{}, z, v, u2 => Nm.Trie.find(V, lo, U32.shr(b), h, k), u2 => Nm.Trie.find(V, hi, U32.shr(b), h, k)) == None{} : Maybe<&2, V>}, find.none(V, lo, Eg.Trie.names(V, hi, js), U32.shr(b), h, k, r), find.none(V, hi, js, U32.shr(b), h, k, trie.after(V, lo, Eg.Trie.names(V, hi, js), k, r)))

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
      +n = K1.or.l(Te3.is_eq.name(d, k), Sd.Names.has(Eg.Edits.names(rest), k), o)
      %Np.get.other(Bk.Def, k, Bd.Def.name(d), Some{Bd.Def.core(d)}, t, Np.name.sym(Bd.Def.name(d), k, n)) : {Nm.Trie.get(Bk.Def, k, Eg.Defs.edit(rest, Te3.set.name(d, t))) == _ : Maybe<&2, Bk.Def>}
      edit.out(rest, Te3.set.name(d, t), k, K1.or.r(Te3.is_eq.name(d, k), Sd.Names.has(Eg.Edits.names(rest), k), o))
    case Con{Inc.DefDelta.remove{+j}, +rest}:
      +n = K1.or.l(Sd.Name.is_eq(j, k), Sd.Names.has(Eg.Edits.names(rest), k), o)
      %Np.get.other(Bk.Def, k, j, None{}, t, Np.name.sym(j, k, n)) : {Nm.Trie.get(Bk.Def, k, Eg.Defs.edit(rest, Te3.set.of2(j, t))) == _ : Maybe<&2, Bk.Def>}
      edit.out(rest, Te3.set.of2(j, t), k, K1.or.r(Sd.Name.is_eq(j, k), Sd.Names.has(Eg.Edits.names(rest), k), o))

# signatures that are done again
def redo.out(js: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +o: St.Out(js, k)) -> {Nm.Trie.get(Nv.Sig, k, Eg.Sigs.redo(js, t, sg)) == Nm.Trie.get(Nv.Sig, k, sg) : Maybe<&2, Nv.Sig>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +t1 = Nm.Trie.set(Nv.Sig, j, Te3.of.get(j, t), sg)
      %Np.get.other(Nv.Sig, k, j, Te3.of.get(j, t), sg, Np.name.sym(j, k, K1.or.l(Sd.Name.is_eq(j, k), Sd.Names.has(rest, k), o))) :
        {Nm.Trie.get(Nv.Sig, k, Eg.Sigs.redo(rest, t, t1)) == _ : Maybe<&2, Nv.Sig>}
      redo.out(rest, t, t1, k, K1.or.r(Sd.Name.is_eq(j, k), Sd.Names.has(rest, k), o))

def redo.right(js: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, h: {Nm.Trie.get(Nv.Sig, k, sg) == Te3.of.get(k, t) : Maybe<&2, Nv.Sig>}) ->
  {Nm.Trie.get(Nv.Sig, k, Eg.Sigs.redo(js, t, sg)) == Te3.of.get(k, t) : Maybe<&2, Nv.Sig>}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      +t1 = Nm.Trie.set(Nv.Sig, j, Te3.of.get(j, t), sg)
      redo.right(rest, t, t1, k, By.bool.of(Sd.Name.is_eq(j, k), b => {Nm.Trie.get(Nv.Sig, k, t1) == Te3.of.get(k, t) : Maybe<&2, Nv.Sig>}, +e => (%Np.name.eq(j, k, e) : {Nm.Trie.get(Nv.Sig, _, t1) == Eg.Sig.of(Nm.Trie.get(Bk.Def, _, t)) : Maybe<&2, Nv.Sig>}; Np.get.same(Nv.Sig, j, Te3.of.get(j, t), sg)), e => (%Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, t1), Nm.Trie.get(Nv.Sig, k, sg), Np.get.other(Nv.Sig, k, j, Te3.of.get(j, t), sg, Np.name.sym(j, k, e))) : {_ == Te3.of.get(k, t) : Maybe<&2, Nv.Sig>}; h)))

def redo.in(js: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, i: St.In(js, k)) -> {Nm.Trie.get(Nv.Sig, k, Eg.Sigs.redo(js, t, sg)) == Te3.of.get(k, t) : Maybe<&2, Nv.Sig>}:
  match js:
    case Nil{}:
      K1.ff({Nm.Trie.get(Nv.Sig, k, sg) == Te3.of.get(k, t) : Maybe<&2, Nv.Sig>}, i)
    case Con{+j, +rest}:
      +t1 = Nm.Trie.set(Nv.Sig, j, Te3.of.get(j, t), sg)
      By.bool.of(Sd.Name.is_eq(j, k), b => @i2: K1.Yes(Bool.or(b, Sd.Names.has(rest, k))) -> {Nm.Trie.get(Nv.Sig, k, Eg.Sigs.redo(rest, t, t1)) == Te3.of.get(k, t) : Maybe<&2, Nv.Sig>}, +e => i2 => redo.right(rest, t, t1, k, (%Np.name.eq(j, k, e) : {Nm.Trie.get(Nv.Sig, _, t1) == Eg.Sig.of(Nm.Trie.get(Bk.Def, _, t)) : Maybe<&2, Nv.Sig>}; Np.get.same(Nv.Sig, j, Te3.of.get(j, t), sg) : {Nm.Trie.get(Nv.Sig, k, t1) == Te3.of.get(k, t) : Maybe<&2, Nv.Sig>})), e => i2 => redo.in(rest, t, t1, k, i2))(i)
