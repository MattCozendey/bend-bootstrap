# The engine: its defs with their types are those of the final book
# =================================================================
#
# The same as tab_books.bend, for the map that only our solver reads.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Facts/impl.bend as Fx
import ../../../Compiler/Facts/proofs/both.bend as Fb
import ../../../Compiler/Facts/proofs/links.bend as Li
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../impl.bend as Inc
import ../impl.bend as Eg
import ../spec.bend as Sp
import ./sets.bend as St
import ./moves.bend as Mv
import ./tables.bend as Tb
import ./same.bend as Sm
import ./again.bend as Ag
import ./ops.bend as Op
import ./tab_history.bend as Hi
import ./tab_books.bend as Bo
import ./found_gets.bend as Fg
import ./kept.bend as Ke
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By

# Edits
# -----

def def.here(+d: Bk.Def, +rest: List<&2, Bk.Def>) -> {Nm.Trie.get(Bk.Def, Bd.Def.name(d), Fx.Defs.of(Con{d, rest})) == Some{d} : Maybe<&2, Bk.Def>}:
  match d:
    case Bk.Def{+j, +t, +v, +o}:
      Np.get.same(Bk.Def, j, Some{d}, Fx.Defs.of(rest))

def def.rest(+d: Bk.Def, +rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool}) -> {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, rest})) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(rest)) : Maybe<&2, Bk.Def>}:
  match d:
    case Bk.Def{+j, +t, +v, +o}:
      Np.get.other(Bk.Def, k, j, Some{d}, Fx.Defs.of(rest), Np.name.sym(j, k, n))

def defs.none(ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +o: St.Out(Eg.Defs.names(ds, js), k)) -> {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(rest)), def.rest(d, rest, k, St.or.no.l(Sd.Name.is_eq(Bd.Def.name(d), k), Eg.Names.has(Eg.Defs.names(rest, js), k), o))) : {_ == None{} : Maybe<&2, Bk.Def>}
      defs.none(rest, js, k, St.or.no.r(Sd.Name.is_eq(Bd.Def.name(d), k), Eg.Names.has(Eg.Defs.names(rest, js), k), o))

def edit.out(es: List<&2, Inc.DefDelta>, +t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, +o: St.Out(Eg.Edits.names(es), k)) -> {Nm.Trie.get(Bk.Def, k, Eg.Types.edit(es, t)) == Nm.Trie.get(Bk.Def, k, t) : Maybe<&2, Bk.Def>}:
  match es:
    case Nil{}:
      {==}
    case Con{Inc.DefDelta.upsert{+d}, +rest}:
      +n = St.or.no.l(Sd.Name.is_eq(Bd.Def.name(d), k), Eg.Names.has(Eg.Edits.names(rest), k), o)
      %Np.get.other(Bk.Def, k, Bd.Def.name(d), Some{d}, t, Np.name.sym(Bd.Def.name(d), k, n)) : {Nm.Trie.get(Bk.Def, k, Eg.Types.edit(rest, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t))) == _ : Maybe<&2, Bk.Def>}
      edit.out(rest, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t), k, St.or.no.r(Sd.Name.is_eq(Bd.Def.name(d), k), Eg.Names.has(Eg.Edits.names(rest), k), o))
    case Con{Inc.DefDelta.remove{+j}, +rest}:
      +n = St.or.no.l(Sd.Name.is_eq(j, k), Eg.Names.has(Eg.Edits.names(rest), k), o)
      %Np.get.other(Bk.Def, k, j, None{}, t, Np.name.sym(j, k, n)) : {Nm.Trie.get(Bk.Def, k, Eg.Types.edit(rest, Nm.Trie.set(Bk.Def, j, None{}, t))) == _ : Maybe<&2, Bk.Def>}
      edit.out(rest, Nm.Trie.set(Bk.Def, j, None{}, t), k, St.or.no.r(Sd.Name.is_eq(j, k), Eg.Names.has(Eg.Edits.names(rest), k), o))

def get.con.other(+d: Bk.Def, +rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool}) -> {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, rest})) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(rest)) : Maybe<&2, Bk.Def>}:
  def.rest(d, rest, k, n)

def remove.other(ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +n: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(ds, j))) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Inc.Def.name(d), Bd.Def.name(d), Bo.name.same(d)) : {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove.if(Sd.Name.is_eq(_, j), d, Inc.Book.remove(rest, j)))) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) : Maybe<&2, Bk.Def>}
      By.bool.of(Sd.Name.is_eq(Bd.Def.name(d), j), b => {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove.if(b, d, Inc.Book.remove(rest, j)))) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, rest})) : Maybe<&2, Bk.Def>}, +e => By.bool.of(Sd.Name.is_eq(Bd.Def.name(d), k), c => {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove.if(True{}, d, Inc.Book.remove(rest, j)))) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, rest})) : Maybe<&2, Bk.Def>}, +f => K.ft({Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(rest, j))) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, rest})) : Maybe<&2, Bk.Def>}, Equal.trans(Bool, True{}, Sd.Name.is_eq(Bd.Def.name(d), k), False{}, Equal.sym(Bool, Sd.Name.is_eq(Bd.Def.name(d), k), True{}, f), (%Equal.sym(List<&2, Word(8n)>, Bd.Def.name(d), j, Np.name.eq(Bd.Def.name(d), j, e)) : {Sd.Name.is_eq(_, k) == False{} : Bool}; n : {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool}))), +f => Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(rest, j))), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(rest)), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, rest})), remove.other(rest, j, k, n), Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, rest})), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(rest)), get.con.other(d, rest, k, f)))), +e => By.bool.of(Sd.Name.is_eq(Bd.Def.name(d), k), c => {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove.if(False{}, d, Inc.Book.remove(rest, j)))) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, rest})) : Maybe<&2, Bk.Def>}, +f => (%Np.name.eq(Bd.Def.name(d), k, f) : {Nm.Trie.get(Bk.Def, _, Fx.Defs.of(Con{d, Inc.Book.remove(rest, j)})) == Nm.Trie.get(Bk.Def, _, Fx.Defs.of(Con{d, rest})) : Maybe<&2, Bk.Def>}; Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Fx.Defs.of(Con{d, Inc.Book.remove(rest, j)})), Some{d}, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Fx.Defs.of(Con{d, rest})), def.here(d, Inc.Book.remove(rest, j)), Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Fx.Defs.of(Con{d, rest})), Some{d}, def.here(d, rest)))), +f => Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, Inc.Book.remove(rest, j)})), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(rest, j))), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, rest})), get.con.other(d, Inc.Book.remove(rest, j), k, f), Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(rest, j))), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(rest)), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, rest})), remove.other(rest, j, k, n), Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, rest})), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(rest)), get.con.other(d, rest, k, f))))))

def remove.here(ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>) -> {Nm.Trie.get(Bk.Def, j, Fx.Defs.of(Inc.Book.remove(ds, j))) == None{} : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Inc.Def.name(d), Bd.Def.name(d), Bo.name.same(d)) : {Nm.Trie.get(Bk.Def, j, Fx.Defs.of(Inc.Book.remove.if(Sd.Name.is_eq(_, j), d, Inc.Book.remove(rest, j)))) == None{} : Maybe<&2, Bk.Def>}
      By.bool.of(Sd.Name.is_eq(Bd.Def.name(d), j), b => {Nm.Trie.get(Bk.Def, j, Fx.Defs.of(Inc.Book.remove.if(b, d, Inc.Book.remove(rest, j)))) == None{} : Maybe<&2, Bk.Def>}, +e => remove.here(rest, j), +e => Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Fx.Defs.of(Con{d, Inc.Book.remove(rest, j)})), Nm.Trie.get(Bk.Def, j, Fx.Defs.of(Inc.Book.remove(rest, j))), None{}, get.con.other(d, Inc.Book.remove(rest, j), j, e), remove.here(rest, j)))

def edits.same(es: List<&2, Inc.DefDelta>, +t: Nm.Trie<Bk.Def>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, Eg.Types.edit(es, t)) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.apply_deltas.go(es, ds))) : Maybe<&2, Bk.Def>}:
  match es:
    case Nil{}:
      h
    case Con{Inc.DefDelta.upsert{+d}, +rest}:
      edits.same(rest, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t), Inc.Book.upsert(ds, d), k,
        (%Equal.sym(List<&2, Word(8n)>, Inc.Def.name(d), Bd.Def.name(d), Bo.name.same(d)) : {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t)) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, Inc.Book.remove(ds, _)})) : Maybe<&2, Bk.Def>};
          By.bool.of(Sd.Name.is_eq(Bd.Def.name(d), k), b => {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t)) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})) : Maybe<&2, Bk.Def>}, +e => (%Np.name.eq(Bd.Def.name(d), k, e) : {Nm.Trie.get(Bk.Def, _, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t)) == Nm.Trie.get(Bk.Def, _, Fx.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})) : Maybe<&2, Bk.Def>}; Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t)), Some{d}, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Fx.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), Np.get.same(Bk.Def, Bd.Def.name(d), Some{d}, t), Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Fx.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), Some{d}, def.here(d, Inc.Book.remove(ds, Bd.Def.name(d)))))), +e => Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t)), Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), Np.get.other(Bk.Def, k, Bd.Def.name(d), Some{d}, t, Np.name.sym(Bd.Def.name(d), k, e)), Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), h, Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(ds, Bd.Def.name(d)))), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), get.con.other(d, Inc.Book.remove(ds, Bd.Def.name(d)), k, e), remove.other(ds, Bd.Def.name(d), k, e)))))) : {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t)) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.upsert(ds, d))) : Maybe<&2, Bk.Def>}))
    case Con{Inc.DefDelta.remove{+j}, +rest}:
      edits.same(rest, Nm.Trie.set(Bk.Def, j, None{}, t), Inc.Book.remove(ds, j), k, By.bool.of(Sd.Name.is_eq(j, k), b2 => {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, None{}, t)) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(ds, j))) : Maybe<&2, Bk.Def>}, +e2 => (%Np.name.eq(j, k, e2) : {Nm.Trie.get(Bk.Def, _, Nm.Trie.set(Bk.Def, j, None{}, t)) == Nm.Trie.get(Bk.Def, _, Fx.Defs.of(Inc.Book.remove(ds, j))) : Maybe<&2, Bk.Def>}; Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Nm.Trie.set(Bk.Def, j, None{}, t)), None{}, Nm.Trie.get(Bk.Def, j, Fx.Defs.of(Inc.Book.remove(ds, j))), Np.get.same(Bk.Def, j, None{}, t), Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Fx.Defs.of(Inc.Book.remove(ds, j))), None{}, remove.here(ds, j)))), +e2 => Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, None{}, t)), Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(ds, j))), Np.get.other(Bk.Def, k, j, None{}, t, Np.name.sym(j, k, e2)), Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(ds, j))), h, Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(ds, j))), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), remove.other(ds, j, k, e2))))))

# a request for an object does not change them
def made.facts(+s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine) -> {Eg.Engine.facts(Op.Got.state(Eg.Engine.made(st, s, k))) == Eg.Engine.facts(st) : Eg.Facts}:
  Hi.made.case(x => {Eg.Engine.facts(x) == Eg.Engine.facts(st) : Eg.Facts}, s, k, st, {==}, +o => f => e => (%Equal.sym(Eg.Engine, Eg.Engine.keep(o, s, k, st), Eg.Engine.keep.of(Hi.New(o, k, st), Hi.Wide(Hi.Fits(o, k, st)), o, s, k, st), Hi.keep.is(o, s, k, st)) : {Eg.Engine.facts(_) == Eg.Engine.facts(st) : Eg.Facts}; {==}))

# and neither does the end of a compile
def last.facts(st: Eg.Engine, -pl: Bool, -la: Eg.Last) -> {Eg.Engine.facts(Eg.Engine.linked(Eg.Engine.with(st, la), pl)) == Eg.Engine.facts(st) : Eg.Facts}:
  match st:
    case Eg.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def book.ok(h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(h))) : Maybe<&2, Bk.Def>}:
  match h:
    case Nil{}:
      {==}
    case Con{Op.Op.move{Mv.Move.load{_}}, _}:
      {==}
    case Con{Op.Op.move{Mv.Move.edit{+es}}, +rest}:
      edits.same(es, Eg.Engine.types(Op.run(rest, n)), Op.book(rest), k, book.ok(rest, n, k))
    case Con{Op.Op.made{+s, +j}, +rest}:
      %Equal.sym(Nm.Trie<Bk.Def>, Eg.Engine.types(Op.Got.state(Eg.Engine.made(Op.run(rest, n), s, j))), Eg.Engine.types(Op.run(rest, n)), Equal.cong(Eg.Facts, Nm.Trie<Bk.Def>, x => Eg.Facts.types(x), Eg.Engine.facts(Op.Got.state(Eg.Engine.made(Op.run(rest, n), s, j))), Eg.Engine.facts(Op.run(rest, n)), made.facts(s, j, Op.run(rest, n)))) : {Nm.Trie.get(Bk.Def, k, _) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(rest))) : Maybe<&2, Bk.Def>}
      book.ok(rest, n, k)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      %Equal.sym(Nm.Trie<Bk.Def>, Eg.Engine.types(Eg.Engine.linked(Eg.Engine.with(Op.run(rest, n), la), pl)), Eg.Engine.types(Op.run(rest, n)), Equal.cong(Eg.Facts, Nm.Trie<Bk.Def>, x2 => Eg.Facts.types(x2), Eg.Engine.facts(Eg.Engine.linked(Eg.Engine.with(Op.run(rest, n), la), pl)), Eg.Engine.facts(Op.run(rest, n)), last.facts(Op.run(rest, n), pl, la))) : {Nm.Trie.get(Bk.Def, k, _) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(rest))) : Maybe<&2, Bk.Def>}
      book.ok(rest, n, k)

# Books with the same defs
# ------------------------

def got.core(d: Maybe<Bk.Def>) -> Maybe<&2, Bk.Def>:
  match d:
    case Some{_}:
      d
    case None{}:
      d

def got.ok(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) == got.core(El.Book.get(ds, k)) : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +t, +v, +o}, +rest}:
      By.bool(Sd.Name.is_eq(j, k), b => @+e: {Sd.Name.is_eq(Bd.Def.name(Bk.Def{j, t, v, o}), k) == b : Bool} -> {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{Bk.Def{j, t, v, o}, rest})) == got.core(El.Book.get.if(b, Bk.Def{j, t, v, o}, El.Book.get(rest, k))) : Maybe<&2, Bk.Def>}, +e => (%Np.name.eq(Bd.Def.name(Bk.Def{j, t, v, o}), k, e) : {Nm.Trie.get(Bk.Def, _, Fx.Defs.of(Con{Bk.Def{j, t, v, o}, rest})) == Some{Bk.Def{j, t, v, o}} : Maybe<&2, Bk.Def>}; def.here(Bk.Def{j, t, v, o}, rest)), +e => Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{Bk.Def{j, t, v, o}, rest})), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(rest)), got.core(El.Book.get(rest, k)), get.con.other(Bk.Def{j, t, v, o}, rest, k, e), got.ok(rest, k)))({==})

def none.get(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +o: St.Out(Sp.Book.names(ds, ks), k)) -> {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +t, +v, +b}, +rest}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(rest)), None{}, get.con.other(Bk.Def{j, t, v, b}, rest, k, St.or.no.l(Sd.Name.is_eq(j, k), Eg.Names.has(Sp.Book.names(rest, ks), k), o)),
        none.get(rest, ks, k, St.or.no.r(Sd.Name.is_eq(j, k), Eg.Names.has(Sp.Book.names(rest, ks), k), o)))

# What our solver says
# --------------------

def D() -> Data:
  Maybe<&2, Bk.Def>

# each of the names ks: so the maps are alike
def same.all(ks: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(), +n: Op.Seed, +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h)) -> K.Same(Bk.Def, ks, Eg.Engine.types(Op.run(h, n)), Fx.Defs.of(ds)):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      Tuple{Equal.trans(D(), Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(h))), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), book.ok(h, n, k),
        Equal.sym(D(), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(h))), By.bool.of(Eg.Names.has(Sp.Book.names(ds, Sp.Book.names(Op.book(h), Nil{})), k), b => {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(h))) : Maybe<&2, Bk.Def>}, +e2 => (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), got.core(El.Book.get(ds, k)), got.ok(ds, k)) : {_ == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(h))) : Maybe<&2, Bk.Def>}; %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(h))), got.core(El.Book.get(Op.book(h), k)), got.ok(Op.book(h), k)) : {got.core(El.Book.get(ds, k)) == _ : Maybe<&2, Bk.Def>}; Equal.cong(Maybe<Bk.Def>, Maybe<&2, Bk.Def>, d => got.core(d), El.Book.get(ds, k), El.Book.get(Op.book(h), k), Bo.agree.at(Sp.Book.names(ds, Sp.Book.names(Op.book(h), Nil{})), ds, Op.book(h), k, e2, e))), +e2 => Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), None{}, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(h))), none.get(ds, Sp.Book.names(Op.book(h), Nil{}), k, e2), Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(h))), None{}, none.get(Op.book(h), Nil{}, k, Bo.none.after(ds, Sp.Book.names(Op.book(h), Nil{}), k, e2))))))), same.all(rest, h, n, ds, e)}

# a move changes only the defs of its names
def move.out(m: Mv.Move, +h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>, +o: St.Out(Mv.Move.names(m, Op.run(h, n)), k)) -> {Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))) == Nm.Trie.get(Bk.Def, k, Mv.Move.types(m, Op.run(h, n))) : D()}:
  match m:
    case Mv.Move.load{+ds}:
      +js = Eg.Trie.names(Bk.Def, Eg.Engine.defs(Op.run(h, n)), Nil{})
      Equal.trans(D(), Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))), None{}, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)),
        (+b = Op.book(h); %Equal.sym(D(), Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))), got.core(El.Book.get(b, k)), Equal.trans(D(), Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(b)), got.core(El.Book.get(b, k)), book.ok(h, n, k), got.ok(b, k))) : {_ == None{} : D()}; {\{None: e2 => {==}; \{Some: +d => e2 => K.ft({Some{d} == None{} : D()}, Equal.cong(D(), Bool, x => Maybe.is_some(&2, Bk.Def, x), Some{Bd.Def.core(d)}, None{}, e2)); \{}}} : @m2: Maybe<Bk.Def> -> @e2: {Bo.got.core(m2) == None{} : D()} -> {got.core(m2) == None{} : D()}}(El.Book.get(b, k), Equal.trans(D(), Bo.got.core(El.Book.get(b, k)), Ag.Def.at(Op.run(h, n), k), None{}, Equal.sym(D(), Ag.Def.at(Op.run(h, n), k), Bo.got.core(El.Book.get(b, k)), Equal.trans(D(), Ag.Def.at(Op.run(h, n), k), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(b)), Bo.got.core(El.Book.get(b, k)), Bo.book.ok(h, n, k), Bo.got.ok(b, k))), Tb.trie.none(Bk.Def, Eg.Engine.defs(Op.run(h, n)), Nil{}, k, Tb.names.after(ds, js, k, o))))),
        Equal.sym(D(), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), None{}, defs.none(ds, js, k, o)))
    case Mv.Move.edit{+es}:
      Equal.sym(D(), Nm.Trie.get(Bk.Def, k, Eg.Types.edit(es, Eg.Engine.types(Op.run(h, n)))), Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))), edit.out(es, Eg.Engine.types(Op.run(h, n)), k, o))

def types.in(js: List<&2, List<&2, Word(8n)>>, +t: Fg.Defs(), +u: Fg.Defs(), +k: List<&2, Word(8n)>, i: St.In(js, k), +s: {Eg.Types.same(js, t, u) == True{} : Bool}) -> {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : D()}:
  match js:
    case Nil{}:
      K.ff({Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : D()}, i)
    case Con{+j, +rest}:
      +b = Eg.Def.same(Nm.Trie.get(Bk.Def, j, t), Nm.Trie.get(Bk.Def, j, u))
      Fg.same.con(Bk.Def, Sd.Name.is_eq(j, k), j, rest, t, u, k, {==}, i, Sm.defs.eq(Nm.Trie.get(Bk.Def, j, t), Nm.Trie.get(Bk.Def, j, u), K.and.l(b, Eg.Types.same(rest, t, u), s)),
        x => types.in(rest, t, u, k, x, K.and.r(b, Eg.Types.same(rest, t, u), s)))

def move.all(ks: List<&2, List<&2, Word(8n)>>, +m: Mv.Move, +h: Op.Ops(), +n: Op.Seed, +s: {Eg.Types.same(Mv.Move.names(m, Op.run(h, n)), Eg.Engine.types(Op.run(h, n)), Mv.Move.types(m, Op.run(h, n))) == True{} : Bool}) ->
  K.Same(Bk.Def, ks, Eg.Engine.types(Op.run(h, n)), Mv.Move.types(m, Op.run(h, n))):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      Tuple{By.bool.of(Eg.Names.has(Mv.Move.names(m, Op.run(h, n)), k), b => {Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))) == Nm.Trie.get(Bk.Def, k, Mv.Move.types(m, Op.run(h, n))) : D()}, +e => types.in(Mv.Move.names(m, Op.run(h, n)), Eg.Engine.types(Op.run(h, n)), Mv.Move.types(m, Op.run(h, n)), k, e, s), +e => move.out(m, h, n, k, e)), move.all(rest, m, h, n, s)}

# The links that are kept
# -----------------------

def L() -> Data:
  Maybe<&2, Fx.Link>

def renew.out(js: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +ls: Nm.Trie<Fx.Link>, +k: List<&2, Word(8n)>, +o: St.Out(js, k)) -> {Nm.Trie.get(Fx.Link, k, Eg.Links.renew(js, t, ls)) == Nm.Trie.get(Fx.Link, k, ls) : Maybe<&2, Fx.Link>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Np.get.other(Fx.Link, k, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls, Np.name.sym(j, k, St.or.no.l(Sd.Name.is_eq(j, k), Eg.Names.has(rest, k), o))) :
        {Nm.Trie.get(Fx.Link, k, Eg.Links.renew(rest, t, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls))) == _ : Maybe<&2, Fx.Link>}
      renew.out(rest, t, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls), k, St.or.no.r(Sd.Name.is_eq(j, k), Eg.Names.has(rest, k), o))

def renew.right(js: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +ls: Nm.Trie<Fx.Link>, +k: List<&2, Word(8n)>, h: {Nm.Trie.get(Fx.Link, k, ls) == Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Fx.Link>}) ->
  {Nm.Trie.get(Fx.Link, k, Eg.Links.renew(js, t, ls)) == Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Fx.Link>}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      renew.right(rest, t, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls), k, By.bool.of(Sd.Name.is_eq(j, k), b => {Nm.Trie.get(Fx.Link, k, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls)) == Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Fx.Link>}, +e => (%Np.name.eq(j, k, e) : {Nm.Trie.get(Fx.Link, _, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls)) == Fx.Link.may(Nm.Trie.get(Bk.Def, _, t)) : Maybe<&2, Fx.Link>}; Np.get.same(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls)), +e => (%Equal.sym(Maybe<&2, Fx.Link>, Nm.Trie.get(Fx.Link, k, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls)), Nm.Trie.get(Fx.Link, k, ls), Np.get.other(Fx.Link, k, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls, Np.name.sym(j, k, e))) : {_ == Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Fx.Link>}; h)))

def renew.in(js: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +ls: Nm.Trie<Fx.Link>, +k: List<&2, Word(8n)>, i: St.In(js, k)) -> {Nm.Trie.get(Fx.Link, k, Eg.Links.renew(js, t, ls)) == Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Fx.Link>}:
  match js:
    case Nil{}:
      K.ff({Nm.Trie.get(Fx.Link, k, ls) == Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Fx.Link>}, i)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @i2: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool} -> {Nm.Trie.get(Fx.Link, k, Eg.Links.renew(rest, t, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls))) == Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Fx.Link>}, +e => i2 => renew.right(rest, t, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls), k, (%Np.name.eq(j, k, e) : {Nm.Trie.get(Fx.Link, _, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls)) == Fx.Link.may(Nm.Trie.get(Bk.Def, _, t)) : Maybe<&2, Fx.Link>}; Np.get.same(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls) : {Nm.Trie.get(Fx.Link, k, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls)) == Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Fx.Link>})), +e => i2 => renew.in(rest, t, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls), k, i2))(i)

def links.all(ks: List<&2, List<&2, Word(8n)>>, +m: Mv.Move, +h: Op.Ops(), +n: Op.Seed, +ls: Fg.Links(), +a: Fg.Alike(Fx.Link, ls, Fx.Trie.links(Eg.Engine.types(Op.run(h, n))))) ->
  K.Same(Fx.Link, ks, Eg.Links.renew(Mv.Move.names(m, Op.run(h, n)), Mv.Move.types(m, Op.run(h, n)), ls), Fx.Trie.links(Mv.Move.types(m, Op.run(h, n)))):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      +js = Mv.Move.names(m, Op.run(h, n))
      +u = Mv.Move.types(m, Op.run(h, n))
      Tuple{Equal.trans(L(), Nm.Trie.get(Fx.Link, k, Eg.Links.renew(js, u, ls)), Fx.Link.may(Nm.Trie.get(Bk.Def, k, u)), Nm.Trie.get(Fx.Link, k, Fx.Trie.links(u)), By.bool(Eg.Names.has(js, k), b => @+e: {Eg.Names.has(Mv.Move.names(m, Op.run(h, n)), k) == b : Bool} -> {Nm.Trie.get(Fx.Link, k, Eg.Links.renew(Mv.Move.names(m, Op.run(h, n)), Mv.Move.types(m, Op.run(h, n)), ls)) == Fx.Link.may(Nm.Trie.get(Bk.Def, k, Mv.Move.types(m, Op.run(h, n)))) : L()}, +e => renew.in(Mv.Move.names(m, Op.run(h, n)), Mv.Move.types(m, Op.run(h, n)), ls, k, e), +e => Equal.trans(L(), Nm.Trie.get(Fx.Link, k, Eg.Links.renew(Mv.Move.names(m, Op.run(h, n)), Mv.Move.types(m, Op.run(h, n)), ls)), Nm.Trie.get(Fx.Link, k, ls), Fx.Link.may(Nm.Trie.get(Bk.Def, k, Mv.Move.types(m, Op.run(h, n)))), renew.out(Mv.Move.names(m, Op.run(h, n)), Mv.Move.types(m, Op.run(h, n)), ls, k, e), Equal.trans(L(), Nm.Trie.get(Fx.Link, k, ls), Nm.Trie.get(Fx.Link, k, Fx.Trie.links(Eg.Engine.types(Op.run(h, n)))), Fx.Link.may(Nm.Trie.get(Bk.Def, k, Mv.Move.types(m, Op.run(h, n)))), Fg.alike.at(Fx.Link, ls, Fx.Trie.links(Eg.Engine.types(Op.run(h, n))), a, k), Equal.trans(L(), Nm.Trie.get(Fx.Link, k, Fx.Trie.links(Eg.Engine.types(Op.run(h, n)))), Fx.Link.may(Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n)))), Fx.Link.may(Nm.Trie.get(Bk.Def, k, Mv.Move.types(m, Op.run(h, n)))), Li.get.links(Eg.Engine.types(Op.run(h, n)), k), Equal.cong(D(), L(), d => Fx.Link.may(d), Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))), Nm.Trie.get(Bk.Def, k, Mv.Move.types(m, Op.run(h, n))), move.out(m, h, n, k, e))))))({==}),
        Equal.sym(L(), Nm.Trie.get(Fx.Link, k, Fx.Trie.links(u)), Fx.Link.may(Nm.Trie.get(Bk.Def, k, u)), Li.get.links(u, k))), links.all(rest, m, h, n, ls, a)}

def itself(-V: Data, ks: List<&2, List<&2, Word(8n)>>, -t: Nm.Trie<V>) -> K.Same(V, ks, t, t):
  match ks:
    case Nil{}:
      Unit{}
    case Con{_, rest}:
      ({==}, itself(V, rest, t))

# the links stay when the defs are alike
def turn.all(ks: List<&2, List<&2, Word(8n)>>, +ls: Fg.Links(), +t: Fg.Defs(), +u: Fg.Defs(), +a: Fg.Alike(Fx.Link, ls, Fx.Trie.links(t)), +b: Fg.Alike(Bk.Def, t, u)) -> K.Same(Fx.Link, ks, ls, Fx.Trie.links(u)):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      Tuple{Equal.trans(L(), Nm.Trie.get(Fx.Link, k, ls), Nm.Trie.get(Fx.Link, k, Fx.Trie.links(t)), Nm.Trie.get(Fx.Link, k, Fx.Trie.links(u)), Fg.alike.at(Fx.Link, ls, Fx.Trie.links(t), a, k), Fg.links.at(t, u, b, k)), turn.all(rest, ls, t, u, a, b)}

# The answer that is kept
# -----------------------

# what the engine has of our solver is right: its answer, and what it keeps for the next one
def Facts.Ok(+fs: Eg.Facts, fd: Bool) -> Data:
  K.P2({fd == Fg.Found(Eg.Facts.types(fs)) : Bool}, Ke.Kept.Ok(Eg.Facts.kept(fs), Eg.Facts.types(fs)))

# FACT: the answer that the engine keeps is the one for the defs that it has now
def facts.ok(h: Op.Ops(), +n: Op.Seed) -> Facts.Ok(Eg.Engine.facts(Op.run(h, n)), Bd.Known.found(Eg.Engine.known(Op.run(h, n)))):
  match h:
    case Nil{}:
      ({==}, (Unit{}, Unit{}))
    case Con{Op.Op.move{+m}, +rest}:
      +t = Eg.Engine.types(Op.run(rest, n))
      +fd = Bd.Known.found(Eg.Engine.known(Op.run(rest, n)))
      +ke = Eg.Facts.kept(Eg.Engine.facts(Op.run(rest, n)))
      By.bool(Eg.Types.same(Mv.Move.names(m, Op.run(rest, n)), t, Mv.Move.types(m, Op.run(rest, n))), b => @+e: {Eg.Types.same(Mv.Move.names(m, Op.run(rest, n)), Eg.Engine.types(Op.run(rest, n)), Mv.Move.types(m, Op.run(rest, n))) == b : Bool} -> Ke.Answer.Ok(Eg.Facts.move(b, Mv.Move.names(m, Op.run(rest, n)), Mv.Move.types(m, Op.run(rest, n)), fd, ke), Mv.Move.types(m, Op.run(rest, n)), Fg.Found(Mv.Move.types(m, Op.run(rest, n)))), +e => (+t2 = Eg.Engine.types(Op.run(rest, n)); +u = Mv.Move.types(m, Op.run(rest, n)); +a = move.all(Fg.Names(Bk.Def, t2, u), m, rest, n, e); (Equal.trans(Bool, fd, Fg.Found(t2), Fg.Found(u), K.p2.fst({fd == Fg.Found(t) : Bool}, Ke.Kept.Ok(ke, t), facts.ok(rest, n)), Fg.found.same(t2, u, a)), {\{Eg.Kept: \{True: _ => +ls2 => _ => \{Tuple: a3 => e2 => (turn.all(Fg.Names(Fx.Link, ls2, Fx.Trie.links(u)), ls2, t2, u, a3, a), e2); \{}}; \{False: _ => _ => _ => x3 => x3; \{}}}; \{}} : @ke3: Eg.Kept -> @x3: Ke.Kept.Ok(ke3, t2) -> Ke.Kept.Ok(ke3, u)}(ke, K.p2.snd({fd == Fg.Found(t) : Bool}, Ke.Kept.Ok(ke, t), facts.ok(rest, n))))), +e => (+u = Mv.Move.types(m, Op.run(rest, n)); Ke.kept.move(Bd.Known.work(u), Mv.Move.names(m, Op.run(rest, n)), u, ke, Eg.Engine.types(Op.run(rest, n)), {\{Eg.Kept: \{True: _ => +ls => _ => \{Tuple: a2 => _ => links.all(Fg.Names(Fx.Link, Eg.Links.renew(Mv.Move.names(m, Op.run(rest, n)), Mv.Move.types(m, Op.run(rest, n)), ls), Fx.Trie.links(Mv.Move.types(m, Op.run(rest, n)))), m, rest, n, ls, a2); \{}}; \{False: _ => _ => _ => x2 => itself(Fx.Link, Fg.Names(Fx.Link, Fx.Trie.links(Mv.Move.types(m, Op.run(rest, n))), Fx.Trie.links(Mv.Move.types(m, Op.run(rest, n)))), Fx.Trie.links(Mv.Move.types(m, Op.run(rest, n)))); \{}}}; \{}} : @ke2: Eg.Kept -> @x2: Ke.Kept.Ok(ke2, Eg.Engine.types(Op.run(rest, n))) -> Fg.Alike(Fx.Link, Eg.Kept.links(ke2, Mv.Move.names(m, Op.run(rest, n)), Mv.Move.types(m, Op.run(rest, n))), Fx.Trie.links(Mv.Move.types(m, Op.run(rest, n))))}(ke, K.p2.snd({fd == Fg.Found(t) : Bool}, Ke.Kept.Ok(ke, t), facts.ok(rest, n))), K.p2.snd({fd == Fg.Found(t) : Bool}, Ke.Kept.Ok(ke, t), facts.ok(rest, n)))))({==})
    case Con{Op.Op.made{+s, +j}, +rest}:
      %Equal.sym(Eg.Facts, Eg.Engine.facts(Op.Got.state(Eg.Engine.made(Op.run(rest, n), s, j))), Eg.Engine.facts(Op.run(rest, n)), made.facts(s, j, Op.run(rest, n))) :
        Facts.Ok(_, Bd.Known.found(Eg.Engine.known(Op.Got.state(Eg.Engine.made(Op.run(rest, n), s, j)))))
      +ih = facts.ok(rest, n)
      Hi.made.rest(rt => ds => kn => ws => Facts.Ok(Eg.Engine.facts(Op.run(rest, n)), Bd.Known.found(kn)), s, j, Op.run(rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      %Equal.sym(Eg.Facts, Eg.Engine.facts(Eg.Engine.linked(Eg.Engine.with(Op.run(rest, n), la), pl)), Eg.Engine.facts(Op.run(rest, n)), last.facts(Op.run(rest, n), pl, la)) :
        Facts.Ok(_, Bd.Known.found(Eg.Engine.known(Eg.Engine.linked(Eg.Engine.with(Op.run(rest, n), la), pl))))
      Hi.last.case(rt => ds => kn => es => us => ws => Facts.Ok(Eg.Engine.facts(Op.run(rest, n)), Bd.Known.found(kn)), Op.run(rest, n), pl, la, facts.ok(rest, n))

# FACT: and it is the one of a fresh compile
def found.fresh(+h: Op.Ops(), +n: Op.Seed, +f: Nat, +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h)) -> {Bd.Known.found(Eg.Engine.known(Op.run(h, n))) == Bd.Known.found(Bd.Known.of(f, ds)) : Bool}:
  +t = Eg.Engine.types(Op.run(h, n))
  +u = Fx.Defs.of(ds)
  %Equal.sym(Bool, Fx.Book.is_found_whole(Bd.Known.work(Bd.Defs.of(ds)), ds), Bool.and(Fx.Book.is_found(Bd.Known.work(Bd.Defs.of(ds)), ds), Fx.Book.is_whole(ds)), Fb.book.found_whole.eq(Bd.Known.work(Bd.Defs.of(ds)), ds)) : {Bd.Known.found(Eg.Engine.known(Op.run(h, n))) == _ : Bool}
  %Equal.sym(Nat, Fx.Trie.steps(Bd.Defs.of(ds)), Fx.Trie.steps(u), (+k = Fx.Name.steps(); %Equal.sym(D(), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Bo.got.core(El.Book.get(ds, k)), Bo.got.ok(ds, k)) : {Fx.Steps.of(_) == Fx.Trie.steps(Fx.Defs.of(ds)) : Nat}; %Equal.sym(D(), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), got.core(El.Book.get(ds, k)), got.ok(ds, k)) : {Fx.Steps.of(Bo.got.core(El.Book.get(ds, k))) == Fx.Steps.of(_) : Nat}; {\{None: {==}; \{Some: \{Bk.Def: _ => _ => _ => _ => {==}; \{}}; \{}}} : @m2: Maybe<Bk.Def> -> {Fx.Steps.of(Bo.got.core(m2)) == Fx.Steps.of(got.core(m2)) : Nat}}(El.Book.get(ds, k)))) : {Bd.Known.found(Eg.Engine.known(Op.run(h, n))) == Bool.and(Fx.Book.is_found(Bd.Work.or(_), ds), Fx.Book.is_whole(ds)) : Bool}
  Equal.trans(Bool, Bd.Known.found(Eg.Engine.known(Op.run(h, n))), Fg.Found(t), Fg.Found(u), (+fs = Eg.Engine.facts(Op.run(h, n)); K.p2.fst({Bd.Known.found(Eg.Engine.known(Op.run(h, n))) == Fg.Found(Eg.Facts.types(fs)) : Bool}, Ke.Kept.Ok(Eg.Facts.kept(fs), Eg.Facts.types(fs)), facts.ok(h, n))), Fg.found.same(t, u, same.all(Fg.Names(Bk.Def, t, u), h, n, ds, e)))
