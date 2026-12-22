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
import ./history.bend as Hi

# Edits of a list of defs
# -----------------------

def name.same(d: Bk.Def) -> {Inc.Def.name(d) == Bd.Def.name(d) : List<&2, Word(8n)>}:
  match d:
    case Bk.Def{_, _, _, _}:
      {==}

def get.con.other(+d: Bk.Def, +rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool}) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)) : Maybe<&2, Bk.Def>}:
  Tb.def.rest(d, rest, k, n)

def remove.con(b: Bool, c: Bool, +d: Bk.Def, +ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(Bd.Def.name(d), j) == b : Bool}, +f: {Sd.Name.is_eq(Bd.Def.name(d), k) == c : Bool}, +n: {Sd.Name.is_eq(j, k) == False{} : Bool},
  ih: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(ds, j))) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove.if(b, d, Inc.Book.remove(ds, j)))) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, ds})) : Maybe<&2, Bk.Def>}:
  match b c:
    case True{} True{}:
      K.ft({Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(ds, j))) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, ds})) : Maybe<&2, Bk.Def>},
        Equal.trans(Bool, True{}, Sd.Name.is_eq(Bd.Def.name(d), k), False{}, Equal.sym(Bool, Sd.Name.is_eq(Bd.Def.name(d), k), True{}, f),
          (%Equal.sym(List<&2, Word(8n)>, Bd.Def.name(d), j, Np.name.eq(Bd.Def.name(d), j, e)) : {Sd.Name.is_eq(_, k) == False{} : Bool}; n : {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool})))
    case True{} False{}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(ds, j))), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, ds})), ih,
        Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, ds})), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), get.con.other(d, ds, k, f)))
    case False{} True{}:
      %Np.name.eq(Bd.Def.name(d), k, f) : {Nm.Trie.get(Bk.Def, _, Bd.Defs.of(Con{d, Inc.Book.remove(ds, j)})) == Nm.Trie.get(Bk.Def, _, Bd.Defs.of(Con{d, ds})) : Maybe<&2, Bk.Def>}
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Bd.Defs.of(Con{d, Inc.Book.remove(ds, j)})), Some{Bd.Def.core(d)}, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Bd.Defs.of(Con{d, ds})), Tb.def.here(d, Inc.Book.remove(ds, j)),
        Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Bd.Defs.of(Con{d, ds})), Some{Bd.Def.core(d)}, Tb.def.here(d, ds)))
    case False{} False{}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, Inc.Book.remove(ds, j)})), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(ds, j))), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, ds})), get.con.other(d, Inc.Book.remove(ds, j), k, f),
        Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(ds, j))), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, ds})), ih,
          Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, ds})), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), get.con.other(d, ds, k, f))))

# the other names keep their defs
def remove.other(ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +n: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(ds, j))) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Inc.Def.name(d), Bd.Def.name(d), name.same(d)) : {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove.if(Sd.Name.is_eq(_, j), d, Inc.Book.remove(rest, j)))) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})) : Maybe<&2, Bk.Def>}
      remove.con(Sd.Name.is_eq(Bd.Def.name(d), j), Sd.Name.is_eq(Bd.Def.name(d), k), d, rest, j, k, {==}, {==}, n, remove.other(rest, j, k, n))

def remove.here.if(b: Bool, +d: Bk.Def, +ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(Bd.Def.name(d), j) == b : Bool}, ih: {Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Inc.Book.remove(ds, j))) == None{} : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Inc.Book.remove.if(b, d, Inc.Book.remove(ds, j)))) == None{} : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      ih
    case False{}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Con{d, Inc.Book.remove(ds, j)})), Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Inc.Book.remove(ds, j))), None{}, get.con.other(d, Inc.Book.remove(ds, j), j, e), ih)

# the removed name has none
def remove.here(ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>) -> {Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Inc.Book.remove(ds, j))) == None{} : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Inc.Def.name(d), Bd.Def.name(d), name.same(d)) : {Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Inc.Book.remove.if(Sd.Name.is_eq(_, j), d, Inc.Book.remove(rest, j)))) == None{} : Maybe<&2, Bk.Def>}
      remove.here.if(Sd.Name.is_eq(Bd.Def.name(d), j), d, rest, j, {==}, remove.here(rest, j))

def upsert.if(b: Bool, +d: Bk.Def, +t: Nm.Trie<Bk.Def>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(Bd.Def.name(d), k) == b : Bool}, h: {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})) : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      %Np.name.eq(Bd.Def.name(d), k, e) : {Nm.Trie.get(Bk.Def, _, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t)) == Nm.Trie.get(Bk.Def, _, Bd.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})) : Maybe<&2, Bk.Def>}
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t)), Some{Bd.Def.core(d)}, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Bd.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})),
        Np.get.same(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t),
        Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Bd.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), Some{Bd.Def.core(d)}, Tb.def.here(d, Inc.Book.remove(ds, Bd.Def.name(d)))))
    case False{}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t)), Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})),
        Np.get.other(Bk.Def, k, Bd.Def.name(d), Some{Bd.Def.core(d)}, t, Np.name.sym(Bd.Def.name(d), k, e)),
        Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), h,
          Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)),
            Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(ds, Bd.Def.name(d)))), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)),
              get.con.other(d, Inc.Book.remove(ds, Bd.Def.name(d)), k, e), remove.other(ds, Bd.Def.name(d), k, e)))))

def remove.if(b: Bool, +j: List<&2, Word(8n)>, +t: Nm.Trie<Bk.Def>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, h: {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, None{}, t)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(ds, j))) : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Nm.Trie.get(Bk.Def, _, Nm.Trie.set(Bk.Def, j, None{}, t)) == Nm.Trie.get(Bk.Def, _, Bd.Defs.of(Inc.Book.remove(ds, j))) : Maybe<&2, Bk.Def>}
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Nm.Trie.set(Bk.Def, j, None{}, t)), None{}, Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Inc.Book.remove(ds, j))), Np.get.same(Bk.Def, j, None{}, t),
        Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Bd.Defs.of(Inc.Book.remove(ds, j))), None{}, remove.here(ds, j)))
    case False{}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, None{}, t)), Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(ds, j))), Np.get.other(Bk.Def, k, j, None{}, t, Np.name.sym(j, k, e)),
        Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(ds, j))), h,
          Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.remove(ds, j))), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), remove.other(ds, j, k, e))))

# edits of the map and of the list agree
def edits.same(es: List<&2, Inc.DefDelta>, +t: Nm.Trie<Bk.Def>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, Eg.Defs.edit(es, t)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.apply_deltas.go(es, ds))) : Maybe<&2, Bk.Def>}:
  match es:
    case Nil{}:
      h
    case Con{Inc.DefDelta.upsert{+d}, +rest}:
      edits.same(rest, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t), Inc.Book.upsert(ds, d), k,
        (%Equal.sym(List<&2, Word(8n)>, Inc.Def.name(d), Bd.Def.name(d), name.same(d)) : {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, Inc.Book.remove(ds, _)})) : Maybe<&2, Bk.Def>};
          upsert.if(Sd.Name.is_eq(Bd.Def.name(d), k), d, t, ds, k, {==}, h) : {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.upsert(ds, d))) : Maybe<&2, Bk.Def>}))
    case Con{Inc.DefDelta.remove{+j}, +rest}:
      edits.same(rest, Nm.Trie.set(Bk.Def, j, None{}, t), Inc.Book.remove(ds, j), k, remove.if(Sd.Name.is_eq(j, k), j, t, ds, k, {==}, h))

# The book of a history
# ---------------------

def book(h: List<&2, Hi.Op>) -> List<&2, Bk.Def>:
  match h:
    case Nil{}:
      Nil{}
    case Con{Hi.Op.move{Mv.Move.load{ds}}, _}:
      ds
    case Con{Hi.Op.move{Mv.Move.edit{es}}, rest}:
      Inc.Book.apply_deltas(book(rest), es)
    case Con{Hi.Op.made{_, _}, rest}:
      book(rest)
    case Con{Hi.Op.linked{_}, rest}:
      book(rest)

# FACT: the engine has the defs of this book
def book.ok(h: List<&2, Hi.Op>, +n: Hi.Seed, +k: List<&2, Word(8n)>) -> {Ag.Def.at(Hi.run(h, n), k) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(book(h))) : Maybe<&2, Bk.Def>}:
  match h:
    case Nil{}:
      {==}
    case Con{Hi.Op.move{Mv.Move.load{+ds}}, +rest}:
      {==}
    case Con{Hi.Op.move{Mv.Move.edit{+es}}, +rest}:
      edits.same(es, Eg.Engine.defs(Hi.run(rest, n)), book(rest), k, book.ok(rest, n, k))
    case Con{Hi.Op.made{+s, +j}, +rest}:
      +ih = book.ok(rest, n, k)
      Hi.made.case(st => {Ag.Def.at(st, k) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(book(rest))) : Maybe<&2, Bk.Def>}, s, j, Hi.run(rest, n), ih, +o => f => e => ih)
    case Con{Hi.Op.linked{_}, +rest}:
      book.ok(rest, n, k)

# Books with the same defs
# ------------------------

def got.core(d: Maybe<Bk.Def>) -> Maybe<&2, Bk.Def>:
  match d:
    case Some{d0}:
      Some{Bd.Def.core(d0)}
    case None{}:
      None{}

def got.if(b: Bool, +d: Bk.Def, +rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(Bd.Def.name(d), k) == b : Bool}, ih: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)) == got.core(El.Book.get(rest, k)) : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})) == got.core(El.Book.get.if(b, d, El.Book.get(rest, k))) : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      %Np.name.eq(Bd.Def.name(d), k, e) : {Nm.Trie.get(Bk.Def, _, Bd.Defs.of(Con{d, rest})) == Some{Bd.Def.core(d)} : Maybe<&2, Bk.Def>}
      Tb.def.here(d, rest)
    case False{}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, rest})), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)), got.core(El.Book.get(rest, k)), get.con.other(d, rest, k, e), ih)

# Build's map has the first def of each name, as Eval's
def got.ok(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == got.core(El.Book.get(ds, k)) : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +t, +v, +o}, +rest}:
      got.if(Sd.Name.is_eq(j, k), Bk.Def{j, t, v, o}, rest, k, {==}, got.ok(rest, k))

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
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{Bk.Def{j, t, v, b}, rest})), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)), None{}, get.con.other(Bk.Def{j, t, v, b}, rest, k, St.or.no.l(Sd.Name.is_eq(j, k), Eg.Names.has(Sp.Book.names(rest, ks), k), o)),
        none.get(rest, ks, k, St.or.no.r(Sd.Name.is_eq(j, k), Eg.Names.has(Sp.Book.names(rest, ks), k), o)))

def agree.if(b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, k) == b : Bool}, i: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool}, a: Sp.Books.agree(Con{j, rest}, ds, es),
  next: St.In(rest, k) -> Sp.Books.agree(rest, ds, es) -> {El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}) -> {El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}:
  match b:
    case True{}:
      (x, _) = a
      %Np.name.eq(j, k, e) : {El.Book.get(ds, _) == El.Book.get(es, _) : Maybe<Bk.Def>}
      x
    case False{}:
      (_, y) = a
      next(i, y)

def agree.at(ks: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, i: St.In(ks, k), a: Sp.Books.agree(ks, ds, es)) -> {El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}:
  match ks:
    case Nil{}:
      K.ff({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, i)
    case Con{+j, +rest}:
      agree.if(Sd.Name.is_eq(j, k), j, rest, ds, es, k, {==}, i, a, x => y => agree.at(rest, ds, es, k, x, y))

def same.if(b: Bool, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +e: {Eg.Names.has(Sp.Book.names(ds, Sp.Book.names(es, Nil{})), k) == b : Bool}, a: Sp.Books.same(ds, es)) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(es)) : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), got.core(El.Book.get(ds, k)), got.ok(ds, k)) : {_ == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(es)) : Maybe<&2, Bk.Def>}
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(es)), got.core(El.Book.get(es, k)), got.ok(es, k)) : {got.core(El.Book.get(ds, k)) == _ : Maybe<&2, Bk.Def>}
      Equal.cong(Maybe<Bk.Def>, Maybe<&2, Bk.Def>, d => got.core(d), El.Book.get(ds, k), El.Book.get(es, k), agree.at(Sp.Book.names(ds, Sp.Book.names(es, Nil{})), ds, es, k, e, a))
    case False{}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), None{}, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(es)), none.get(ds, Sp.Book.names(es, Nil{}), k, e),
        Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(es)), None{}, none.get(es, Nil{}, k, none.after(ds, Sp.Book.names(es, Nil{}), k, e))))

# FACT: books with the same defs give Build the same map, name by name
def same.get(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, a: Sp.Books.same(ds, es)) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(es)) : Maybe<&2, Bk.Def>}:
  same.if(Eg.Names.has(Sp.Book.names(ds, Sp.Book.names(es, Nil{})), k), ds, es, k, {==}, a)

# a book has the same defs as itself
def agree.refl(ks: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>) -> Sp.Books.agree(ks, ds, ds):
  match ks:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      Tuple{{==}, agree.refl(rest, ds)}
