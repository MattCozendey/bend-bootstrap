# The engine: its defs are those of the final book
# ================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Build/impl.bend as Bd
import ../../impl.bend as Inc
import ../impl.bend as Eg
import ../spec.bend as Sp
import ./sets.bend as St
import ./moves.bend as Mv
import ./tables.bend as Tb
import ./again.bend as Ag
import ./ops.bend as Op
import ./tab_history.bend as Hi
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Compiler/Drive/proofs/terms.bend as Te
import ./terms.bend as Te2

# Edits of a list of defs
# -----------------------

def name.same(d: Bk.Def) -> {Inc.Def.name(d) == Bd.Def.name(d) : List<&2, Word(8n)>}:
  match d:
    case Bk.Def{_, _, _, _}:
      {==}

# the other names keep their defs
def remove.other(ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +n: K1.No(Sd.Name.is_eq(j, k))) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(ds, j))) == Te.get.of(k, ds) : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      -t5 = Bd.Defs.of(Con{d, rest})
      +t4 = Bd.Def.name(d)
      -t2 = Nm.Trie.get(Bk.Def, k, t5)
      +t1 = Inc.Book.remove(rest, j)
      -t3 = Bd.Defs.of(Con{d, t1})
      %Equal.sym(List<&2, Word(8n)>, Inc.Def.name(d), t4, name.same(d)) : {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove.if(Sd.Name.is_eq(_, j), d, t1))) == Te.get.of(k, ds) : Maybe<&2, Bk.Def>}
      By.bool.of(Te2.is_eq.name(d, j), b => {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove.if(b, d, t1))) == t2 : Maybe<&2, Bk.Def>}, +e => By.bool.of(Te2.is_eq.name(d, k), c => {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove.if(True{}, d, t1))) == t2 : Maybe<&2, Bk.Def>}, +f => K1.ft({Nm.Trie.get(Bk.Def, k, Bd.Defs.of(t1)) == t2 : Maybe<&2, Bk.Def>}, (%f : {_ == False{} : Bool}; (%Equal.sym(List<&2, Word(8n)>, t4, j, Np.name.eq(t4, j, e)) : K1.No(Sd.Name.is_eq(_, k)); n : K1.No(Te2.is_eq.name(d, k))))), f => (%Equal.sym(Maybe<&2, Bk.Def>, t2, Te.get.of(k, rest), Tb.def.rest(d, rest, k, f)) : {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(t1)) == _ : Maybe<&2, Bk.Def>}; remove.other(rest, j, k, n))), e => By.bool.of(Te2.is_eq.name(d, k), c => {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove.if(False{}, d, t1))) == t2 : Maybe<&2, Bk.Def>}, +f => (%Np.name.eq(t4, k, f) : {Nm.Trie.get(Bk.Def, _, t3) == Nm.Trie.get(Bk.Def, _, t5) : Maybe<&2, Bk.Def>}; (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, t4, t5), Some{Bd.Def.core(d)}, Tb.def.here(d, rest)) : {Nm.Trie.get(Bk.Def, t4, t3) == _ : Maybe<&2, Bk.Def>}; Tb.def.here(d, t1))), +f => (%Equal.sym(Maybe<&2, Bk.Def>, t2, Te.get.of(k, rest), Tb.def.rest(d, rest, k, f)) : {Nm.Trie.get(Bk.Def, k, t3) == _ : Maybe<&2, Bk.Def>}; %remove.other(rest, j, k, n) : {Nm.Trie.get(Bk.Def, k, t3) == _ : Maybe<&2, Bk.Def>}; Tb.def.rest(d, t1, k, f))))

# the removed name has none
def remove.here(ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>) -> {Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Inc.Book.remove(ds, j))) == None{} : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      +t1 = Inc.Book.remove(rest, j)
      %Equal.sym(List<&2, Word(8n)>, Inc.Def.name(d), Bd.Def.name(d), name.same(d)) : {Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Inc.Book.remove.if(Sd.Name.is_eq(_, j), d, t1))) == None{} : Maybe<&2, Bk.Def>}
      By.bool.of(Te2.is_eq.name(d, j), b => {Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Inc.Book.remove.if(b, d, t1))) == None{} : Maybe<&2, Bk.Def>}, +e => remove.here(rest, j), e => (%remove.here(rest, j) : {Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Con{d, t1})) == _ : Maybe<&2, Bk.Def>}; Tb.def.rest(d, t1, j, e)))

# edits of the map and of the list agree
def edits.same(es: List<&2, Inc.DefDelta>, +t: Nm.Trie<Bk.Def>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: {Nm.Trie.get(Bk.Def, k, t) == Te.get.of(k, ds) : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, Eg.Defs.edit(es, t)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.apply_deltas.go(es, ds))) : Maybe<&2, Bk.Def>}:
  match es:
    case Nil{}:
      h
    case Con{Inc.DefDelta.upsert{+d}, +rest}:
      +t5 = Te2.set.name(d, t)
      +t3 = Bd.Def.name(d)
      +t6 = Inc.Book.remove(ds, t3)
      -t2 = Nm.Trie.get(Bk.Def, k, t5)
      -t1 = Bd.Defs.of(Con{d, t6})
      -t4 = Nm.Trie.get(Bk.Def, k, t1)
      edits.same(rest, t5, Inc.Book.upsert(ds, d), k,
        (%Equal.sym(List<&2, Word(8n)>, Inc.Def.name(d), t3, name.same(d)) : {t2 == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, Inc.Book.remove(ds, _)})) : Maybe<&2, Bk.Def>};
          By.bool.of(Te2.is_eq.name(d, k), b => {t2 == t4 : Maybe<&2, Bk.Def>}, +e => (%Np.name.eq(t3, k, e) : {Nm.Trie.get(Bk.Def, _, t5) == Nm.Trie.get(Bk.Def, _, t1) : Maybe<&2, Bk.Def>}; (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, t3, t1), Some{Bd.Def.core(d)}, Tb.def.here(d, t6)) : {Nm.Trie.get(Bk.Def, t3, t5) == _ : Maybe<&2, Bk.Def>}; Np.get.same(Bk.Def, t3, Some{Bd.Def.core(d)}, t))), +e => (%Equal.sym(Maybe<&2, Bk.Def>, t4, Te.get.of(k, ds), (%remove.other(ds, t3, k, e) : {t4 == _ : Maybe<&2, Bk.Def>}; Tb.def.rest(d, t6, k, e))) : {t2 == _ : Maybe<&2, Bk.Def>}; %h : {t2 == _ : Maybe<&2, Bk.Def>}; Np.get.other(Bk.Def, k, t3, Some{Bd.Def.core(d)}, t, Np.name.sym(t3, k, e)))) : {t2 == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.upsert(ds, d))) : Maybe<&2, Bk.Def>}))
    case Con{Inc.DefDelta.remove{+j}, +rest}:
      +t9 = Te2.set.of2(j, t)
      -t8 = Nm.Trie.get(Bk.Def, k, t9)
      -t7 = Bd.Defs.of(Inc.Book.remove(ds, j))
      edits.same(rest, t9, Inc.Book.remove(ds, j), k, By.bool.of(Sd.Name.is_eq(j, k), b2 => {t8 == Nm.Trie.get(Bk.Def, k, t7) : Maybe<&2, Bk.Def>}, +e2 => (%Np.name.eq(j, k, e2) : {Nm.Trie.get(Bk.Def, _, t9) == Nm.Trie.get(Bk.Def, _, t7) : Maybe<&2, Bk.Def>}; (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, t7), None{}, remove.here(ds, j)) : {Nm.Trie.get(Bk.Def, j, t9) == _ : Maybe<&2, Bk.Def>}; Np.get.same(Bk.Def, j, None{}, t))), +e2 => (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, t7), Te.get.of(k, ds), remove.other(ds, j, k, e2)) : {t8 == _ : Maybe<&2, Bk.Def>}; %h : {t8 == _ : Maybe<&2, Bk.Def>}; Np.get.other(Bk.Def, k, j, None{}, t, Np.name.sym(j, k, e2)))))

# The book of a history
# ---------------------

# FACT: the engine has the defs of this book
def book.ok(h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>) -> {Ag.Def.at(Op.run(h, n), k) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Op.book(h))) : Maybe<&2, Bk.Def>}:
  match h:
    case Nil{}:
      {==}
    case Con{Op.Op.move{Mv.Move.load{_}}, _}:
      {==}
    case Con{Op.Op.move{Mv.Move.edit{+es}}, +rest}:
      edits.same(es, Eg.Engine.defs(Op.run(rest, n)), Op.book(rest), k, book.ok(rest, n, k))
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = book.ok(rest, n, k)
      Hi.made.rest(rt => ds => kn => ws => {Nm.Trie.get(Bk.Def, k, ds) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Op.book(rest))) : Maybe<&2, Bk.Def>}, s, j, Op.run(rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(rt => ds => kn => es => us => ws => {Nm.Trie.get(Bk.Def, k, ds) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Op.book(rest))) : Maybe<&2, Bk.Def>}, Op.run(rest, n), pl, la, book.ok(rest, n, k))

# Books with the same defs
# ------------------------

def got.core(d: Maybe<Bk.Def>) -> Maybe<&2, Bk.Def>:
  match d:
    case Some{d0}:
      Some{Bd.Def.core(d0)}
    case None{}:
      d

# Build's map has the first def of each name, as Eval's
def got.ok(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Te.get.of(k, ds) == got.core(El.Book.get(ds, k)) : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +t, +v, +o}, +rest}:
      +t1: Bk.Def = Bk.Def{j, t, v, o}
      -t2 = Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{t1, rest}))
      By.bool(Sd.Name.is_eq(j, k), b => @+e: {Sd.Name.is_eq(Bd.Def.name(t1), k) == b : Bool} -> {t2 == got.core(El.Book.get.if(b, t1, El.Book.get(rest, k))) : Maybe<&2, Bk.Def>}, +e => (%Np.name.eq(Bd.Def.name(t1), k, e) : {Nm.Trie.get(Bk.Def, _, Bd.Defs.of(Con{t1, rest})) == Some{Bd.Def.core(t1)} : Maybe<&2, Bk.Def>}; Tb.def.here(t1, rest)), e => (%got.ok(rest, k) : {t2 == _ : Maybe<&2, Bk.Def>}; Tb.def.rest(t1, rest, k, e)))({==})

# a name that no def of ds has
def none.after(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, o: St.Out(Sp.Book.names(ds, ks), k)) -> St.Out(ks, k):
  match ds:
    case Nil{}:
      o
    case Con{Bk.Def{+j, _, _, _}, +rest}:
      none.after(rest, ks, k, K1.or.r(Sd.Name.is_eq(j, k), Sd.Names.has(Sp.Book.names(rest, ks), k), o))

def none.get(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +o: St.Out(Sp.Book.names(ds, ks), k)) -> {Te.get.of(k, ds) == None{} : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +t, +v, +b}, +rest}:
      %none.get(rest, ks, k, K1.or.r(Sd.Name.is_eq(j, k), Sd.Names.has(Sp.Book.names(rest, ks), k), o)) : {Te.get.of(k, ds) == _ : Maybe<&2, Bk.Def>}
      Tb.def.rest(Bk.Def{j, t, v, b}, rest, k, K1.or.l(Sd.Name.is_eq(j, k), Sd.Names.has(Sp.Book.names(rest, ks), k), o))

def agree.at(ks: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, i: St.In(ks, k), a: Sp.Books.agree(ks, ds, es)) -> {El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}:
  match ks:
    case Nil{}:
      K1.ff({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, i)
    case Con{+j, +rest}:
      {\{True: e2 => i2 => \{Tuple: x2 => _ => (%Np.name.eq(j, k, e2) : {El.Book.get(ds, _) == El.Book.get(es, _) : Maybe<Bk.Def>}; x2); \{}}; \{False: e2 => i2 => \{Tuple: _ => y2 => agree.at(rest, ds, es, k, i2, y2); \{}}; \{}}} : @b2: Bool -> @e2: {Sd.Name.is_eq(j, k) == b2 : Bool} -> @i2: K1.Yes(Bool.or(b2, Sd.Names.has(rest, k))) -> @a2: Sp.Books.agree(Con{j, rest}, ds, es) -> {El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}}(Sd.Name.is_eq(j, k), {==}, i, a)
