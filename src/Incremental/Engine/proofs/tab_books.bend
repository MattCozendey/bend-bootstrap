# The engine: its defs are those of the final book
# ================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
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

# Edits of a list of defs
# -----------------------

def name.same(d: Bk.Def) -> {Inc.Def.name(d) == Bd.Def.name(d) : List<&2, Word(8n)>}:
  match d:
    case Bk.Def{_, _, _, _}:
      {==}

def get.con.other(+d: Bk.Def, +rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool}) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)) : Maybe<&2, Bk.Def>}:
  Tb.def.rest(d, rest, k, n)

# the other names keep their defs
def remove.other(ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +n: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(ds, j))) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Inc.Def.name(d), Bd.Def.name(d), name.same(d)) : {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove.if(Sd.Name.is_eq(_, j), d, Inc.Book.remove(rest, j)))) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) : Maybe<&2, Bk.Def>}
      By.bool.of(Sd.Name.is_eq(Bd.Def.name(d), j), b => {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove.if(b, d, Inc.Book.remove(rest, j)))) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})) : Maybe<&2, Bk.Def>}, +e => By.bool.of(Sd.Name.is_eq(Bd.Def.name(d), k), c => {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove.if(True{}, d, Inc.Book.remove(rest, j)))) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})) : Maybe<&2, Bk.Def>}, +f => K.ft({Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(rest, j))) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})) : Maybe<&2, Bk.Def>}, Equal.trans(Bool, True{}, Sd.Name.is_eq(Bd.Def.name(d), k), False{}, Equal.sym(Bool, Sd.Name.is_eq(Bd.Def.name(d), k), True{}, f), (%Equal.sym(List<&2, Word(8n)>, Bd.Def.name(d), j, Np.name.eq(Bd.Def.name(d), j, e)) : {Sd.Name.is_eq(_, k) == False{} : Bool}; n : {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool}))), +f => Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(rest, j))), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})), remove.other(rest, j, k, n), Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)), get.con.other(d, rest, k, f)))), +e => By.bool.of(Sd.Name.is_eq(Bd.Def.name(d), k), c => {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove.if(False{}, d, Inc.Book.remove(rest, j)))) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})) : Maybe<&2, Bk.Def>}, +f => (%Np.name.eq(Bd.Def.name(d), k, f) : {Nm.Trie.get(Bk.Def, _, Bd.Defs.of(Con{d, Inc.Book.remove(rest, j)})) == Nm.Trie.get(Bk.Def, _, Bd.Defs.of(Con{d, rest})) : Maybe<&2, Bk.Def>}; Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Bd.Defs.of(Con{d, Inc.Book.remove(rest, j)})), Some{Bd.Def.core(d)}, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Bd.Defs.of(Con{d, rest})), Tb.def.here(d, Inc.Book.remove(rest, j)), Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Bd.Defs.of(Con{d, rest})), Some{Bd.Def.core(d)}, Tb.def.here(d, rest)))), +f => Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, Inc.Book.remove(rest, j)})), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(rest, j))), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})), get.con.other(d, Inc.Book.remove(rest, j), k, f), Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(rest, j))), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})), remove.other(rest, j, k, n), Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)), get.con.other(d, rest, k, f))))))

# the removed name has none
def remove.here(ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>) -> {Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Inc.Book.remove(ds, j))) == None{} : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Inc.Def.name(d), Bd.Def.name(d), name.same(d)) : {Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Inc.Book.remove.if(Sd.Name.is_eq(_, j), d, Inc.Book.remove(rest, j)))) == None{} : Maybe<&2, Bk.Def>}
      By.bool.of(Sd.Name.is_eq(Bd.Def.name(d), j), b => {Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Inc.Book.remove.if(b, d, Inc.Book.remove(rest, j)))) == None{} : Maybe<&2, Bk.Def>}, +e => remove.here(rest, j), +e => Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Con{d, Inc.Book.remove(rest, j)})), Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Inc.Book.remove(rest, j))), None{}, get.con.other(d, Inc.Book.remove(rest, j), j, e), remove.here(rest, j)))

# edits of the map and of the list agree
def edits.same(es: List<&2, Inc.DefDelta>, +t: Nm.Trie<Bk.Def>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, Eg.Defs.edit(es, t)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.apply_deltas.go(es, ds))) : Maybe<&2, Bk.Def>}:
  match es:
    case Nil{}:
      h
    case Con{Inc.DefDelta.upsert{+d}, +rest}:
      edits.same(rest, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t), Inc.Book.upsert(ds, d), k,
        (%Equal.sym(List<&2, Word(8n)>, Inc.Def.name(d), Bd.Def.name(d), name.same(d)) : {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, Inc.Book.remove(ds, _)})) : Maybe<&2, Bk.Def>};
          By.bool.of(Sd.Name.is_eq(Bd.Def.name(d), k), b => {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})) : Maybe<&2, Bk.Def>}, +e => (%Np.name.eq(Bd.Def.name(d), k, e) : {Nm.Trie.get(Bk.Def, _, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t)) == Nm.Trie.get(Bk.Def, _, Bd.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})) : Maybe<&2, Bk.Def>}; Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t)), Some{Bd.Def.core(d)}, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Bd.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), Np.get.same(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t), Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Bd.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), Some{Bd.Def.core(d)}, Tb.def.here(d, Inc.Book.remove(ds, Bd.Def.name(d)))))), +e => Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t)), Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), Np.get.other(Bk.Def, k, Bd.Def.name(d), Some{Bd.Def.core(d)}, t, Np.name.sym(Bd.Def.name(d), k, e)), Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), h, Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(ds, Bd.Def.name(d)))), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), get.con.other(d, Inc.Book.remove(ds, Bd.Def.name(d)), k, e), remove.other(ds, Bd.Def.name(d), k, e)))))) : {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.upsert(ds, d))) : Maybe<&2, Bk.Def>}))
    case Con{Inc.DefDelta.remove{+j}, +rest}:
      edits.same(rest, Nm.Trie.set(Bk.Def, j, None{}, t), Inc.Book.remove(ds, j), k, By.bool.of(Sd.Name.is_eq(j, k), b2 => {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, None{}, t)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(ds, j))) : Maybe<&2, Bk.Def>}, +e2 => (%Np.name.eq(j, k, e2) : {Nm.Trie.get(Bk.Def, _, Nm.Trie.set(Bk.Def, j, None{}, t)) == Nm.Trie.get(Bk.Def, _, Bd.Defs.of(Inc.Book.remove(ds, j))) : Maybe<&2, Bk.Def>}; Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Nm.Trie.set(Bk.Def, j, None{}, t)), None{}, Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Inc.Book.remove(ds, j))), Np.get.same(Bk.Def, j, None{}, t), Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Inc.Book.remove(ds, j))), None{}, remove.here(ds, j)))), +e2 => Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, None{}, t)), Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(ds, j))), Np.get.other(Bk.Def, k, j, None{}, t, Np.name.sym(j, k, e2)), Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(ds, j))), h, Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(ds, j))), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), remove.other(ds, j, k, e2))))))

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
def got.ok(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == got.core(El.Book.get(ds, k)) : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +t, +v, +o}, +rest}:
      By.bool(Sd.Name.is_eq(j, k), b => @+e: {Sd.Name.is_eq(Bd.Def.name(Bk.Def{j, t, v, o}), k) == b : Bool} -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{Bk.Def{j, t, v, o}, rest})) == got.core(El.Book.get.if(b, Bk.Def{j, t, v, o}, El.Book.get(rest, k))) : Maybe<&2, Bk.Def>}, +e => (%Np.name.eq(Bd.Def.name(Bk.Def{j, t, v, o}), k, e) : {Nm.Trie.get(Bk.Def, _, Bd.Defs.of(Con{Bk.Def{j, t, v, o}, rest})) == Some{Bd.Def.core(Bk.Def{j, t, v, o})} : Maybe<&2, Bk.Def>}; Tb.def.here(Bk.Def{j, t, v, o}, rest)), +e => Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{Bk.Def{j, t, v, o}, rest})), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)), got.core(El.Book.get(rest, k)), get.con.other(Bk.Def{j, t, v, o}, rest, k, e), got.ok(rest, k)))({==})

# a name that no def of ds has
def none.after(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, o: St.Out(Sp.Book.names(ds, ks), k)) -> St.Out(ks, k):
  match ds:
    case Nil{}:
      o
    case Con{Bk.Def{+j, _, _, _}, +rest}:
      none.after(rest, ks, k, St.or.no.r(Sd.Name.is_eq(j, k), Eg.Names.has(Sp.Book.names(rest, ks), k), o))

def none.get(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +o: St.Out(Sp.Book.names(ds, ks), k)) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +t, +v, +b}, +rest}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)), None{}, get.con.other(Bk.Def{j, t, v, b}, rest, k, St.or.no.l(Sd.Name.is_eq(j, k), Eg.Names.has(Sp.Book.names(rest, ks), k), o)),
        none.get(rest, ks, k, St.or.no.r(Sd.Name.is_eq(j, k), Eg.Names.has(Sp.Book.names(rest, ks), k), o)))

def agree.at(ks: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, i: St.In(ks, k), a: Sp.Books.agree(ks, ds, es)) -> {El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}:
  match ks:
    case Nil{}:
      K.ff({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, i)
    case Con{+j, +rest}:
      {\{True: e2 => i2 => \{Tuple: x2 => _ => (%Np.name.eq(j, k, e2) : {El.Book.get(ds, _) == El.Book.get(es, _) : Maybe<Bk.Def>}; x2); \{}}; \{False: e2 => i2 => \{Tuple: _ => y2 => agree.at(rest, ds, es, k, i2, y2); \{}}; \{}}} : @b2: Bool -> @e2: {Sd.Name.is_eq(j, k) == b2 : Bool} -> @i2: {Bool.or(b2, Eg.Names.has(rest, k)) == True{} : Bool} -> @a2: Sp.Books.agree(Con{j, rest}, ds, es) -> {El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}}(Sd.Name.is_eq(j, k), {==}, i, a)

# FACT: books with the same defs give Build the same map, name by name
def same.get(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, a: Sp.Books.same(ds, es)) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(es)) : Maybe<&2, Bk.Def>}:
  By.bool.of(Eg.Names.has(Sp.Book.names(ds, Sp.Book.names(es, Nil{})), k), b => {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(es)) : Maybe<&2, Bk.Def>}, +e => (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), got.core(El.Book.get(ds, k)), got.ok(ds, k)) : {_ == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(es)) : Maybe<&2, Bk.Def>}; %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(es)), got.core(El.Book.get(es, k)), got.ok(es, k)) : {got.core(El.Book.get(ds, k)) == _ : Maybe<&2, Bk.Def>}; Equal.cong(Maybe<Bk.Def>, Maybe<&2, Bk.Def>, d => got.core(d), El.Book.get(ds, k), El.Book.get(es, k), agree.at(Sp.Book.names(ds, Sp.Book.names(es, Nil{})), ds, es, k, e, a))), +e => Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), None{}, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(es)), none.get(ds, Sp.Book.names(es, Nil{}), k, e), Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(es)), None{}, none.get(es, Nil{}, k, none.after(ds, Sp.Book.names(es, Nil{}), k, e)))))
