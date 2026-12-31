# The engine: its defs with their types are those of the final book
# =================================================================
#
# The same as tab_books.bend, for the map that only our solver reads.

import Base
import ../../../Shared/proofs/bools.bend as Bop
import ../../../Shared/proofs/kit.bend as Kt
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
import ../core.bend as Co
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
import ../../../Targets/shared/walk.bend as Wk
import ../../../Compiler/shared.bend as Cfg

# Edits
# -----

def def.here(+d: Bk.Def, +rest: List<&2, Bk.Def>) -> {Nm.Trie.get(Bk.Def, Bd.Def.name(d), Fx.Defs.of(Con{d, rest})) == Some{d} : Maybe<&2, Bk.Def>}:
  match d:
    case Bk.Def{+j, +t, +v, +o}:
      Np.get.same(Bk.Def, j, Some{Bk.Def{j, t, v, o}}, Fx.Defs.of(rest))

def def.rest(+d: Bk.Def, +rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool}) -> {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, rest})) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(rest)) : Maybe<&2, Bk.Def>}:
  match d:
    case Bk.Def{+j, +t, +v, +o}:
      Np.get.other(Bk.Def, k, j, Some{Bk.Def{j, t, v, o}}, Fx.Defs.of(rest), Np.name.sym(j, k, n))

def defs.none(ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +o: St.Out(Co.Defs.names(ds, js), k)) -> {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, rest})), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(rest)), def.rest(d, rest, k, Bop.or.f.l(Sd.Name.is_eq(Bd.Def.name(d), k), Co.Names.has(Co.Defs.names(rest, js), k), o))) : {_ == None{} : Maybe<&2, Bk.Def>}
      defs.none(rest, js, k, Bop.or.f.r(Sd.Name.is_eq(Bd.Def.name(d), k), Co.Names.has(Co.Defs.names(rest, js), k), o))

def edit.out(es: List<&2, Inc.DefDelta>, +t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, +o: St.Out(Co.Edits.names(es), k)) -> {Nm.Trie.get(Bk.Def, k, Co.Types.edit(es, t)) == Nm.Trie.get(Bk.Def, k, t) : Maybe<&2, Bk.Def>}:
  match es:
    case Nil{}:
      {==}
    case Con{Inc.DefDelta.upsert{+d}, +rest}:
      +n = Bop.or.f.l(Sd.Name.is_eq(Bd.Def.name(d), k), Co.Names.has(Co.Edits.names(rest), k), o)
      %Np.get.other(Bk.Def, k, Bd.Def.name(d), Some{d}, t, Np.name.sym(Bd.Def.name(d), k, n)) : {Nm.Trie.get(Bk.Def, k, Co.Types.edit(rest, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t))) == _ : Maybe<&2, Bk.Def>}
      edit.out(rest, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t), k, Bop.or.f.r(Sd.Name.is_eq(Bd.Def.name(d), k), Co.Names.has(Co.Edits.names(rest), k), o))
    case Con{Inc.DefDelta.remove{+j}, +rest}:
      +n = Bop.or.f.l(Sd.Name.is_eq(j, k), Co.Names.has(Co.Edits.names(rest), k), o)
      %Np.get.other(Bk.Def, k, j, None{}, t, Np.name.sym(j, k, n)) : {Nm.Trie.get(Bk.Def, k, Co.Types.edit(rest, Nm.Trie.set(Bk.Def, j, None{}, t))) == _ : Maybe<&2, Bk.Def>}
      edit.out(rest, Nm.Trie.set(Bk.Def, j, None{}, t), k, Bop.or.f.r(Sd.Name.is_eq(j, k), Co.Names.has(Co.Edits.names(rest), k), o))

def edits.same(es: List<&2, Inc.DefDelta>, +t: Nm.Trie<Bk.Def>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, Co.Types.edit(es, t)) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.apply_deltas.go(es, ds))) : Maybe<&2, Bk.Def>}:
  match es:
    case Nil{}: h
    case Con{Inc.DefDelta.upsert{+d}, +rest}:
      edits.same(rest, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t), Inc.Book.upsert(ds, d), k, (%Equal.sym(List<&2, Word(8n)>, Inc.Def.name(d), Bd.Def.name(d), Bo.name.same(d)) : {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t)) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, Inc.Book.remove(ds, _)})) : Maybe<&2, Bk.Def>};
          Bo.map.upsert.if(~(d0 => d0), ~(rs => Fx.Defs.of(rs)), ~(+d0 => +rs => def.here(d0, rs)), ~(+d0 => +rs => +k0 => n => def.rest(d0, rs, k0, n)), Sd.Name.is_eq(Bd.Def.name(d), k), d, t, ds, k, {==}, h) : {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t)) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.upsert(ds, d))) : Maybe<&2, Bk.Def>}))
    case Con{Inc.DefDelta.remove{+j}, +rest}:
      edits.same(rest, Nm.Trie.set(Bk.Def, j, None{}, t), Inc.Book.remove(ds, j), k, Bo.map.remove.if(~(d0 => d0), ~(rs => Fx.Defs.of(rs)), ~(+k0 => {==}), ~(+d0 => +rs => def.here(d0, rs)), ~(+d0 => +rs => +k0 => n => def.rest(d0, rs, k0, n)), Sd.Name.is_eq(j, k), j, t, ds, k, {==}, h))

# The book of a history
# ---------------------

def keep.facts(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>) -> {Co.Engine.facts(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st)) == Co.Engine.facts(TR, TO, TL, st) : Co.Facts}:
  %Equal.sym(Co.Engine<TR, TO, TL>, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), Co.Engine.keep.of(TR, TO, TL, Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st), Hi.Wide(Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st)), o, s, j, st), Hi.keep.is(~TR, ~TO, ~TL, ~hom, o, s, j, st)) : {Co.Engine.facts(TR, TO, TL, _) == Co.Engine.facts(TR, TO, TL, st) : Co.Facts}
  {==}

def made.facts(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>) -> {Co.Engine.facts(TR, TO, TL, Op.Got.state(TR, TO, TL, Co.Engine.made(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, s, k))) == Co.Engine.facts(TR, TO, TL, st) : Co.Facts}:
  Hi.made.case(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, x => {Co.Engine.facts(TR, TO, TL, x) == Co.Engine.facts(TR, TO, TL, st) : Co.Facts}, s, k, st, {==}, +o => f => e => keep.facts(~TR, ~TO, ~TL, ~hom, o, s, k, st))

def made.types(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>) -> {Co.Engine.types(TR, TO, TL, Op.Got.state(TR, TO, TL, Co.Engine.made(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, s, k))) == Co.Engine.types(TR, TO, TL, st) : Nm.Trie<Bk.Def>}:
  Equal.cong(Co.Facts, Nm.Trie<Bk.Def>, x => Co.Facts.types(x), Co.Engine.facts(TR, TO, TL, Op.Got.state(TR, TO, TL, Co.Engine.made(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, s, k))), Co.Engine.facts(TR, TO, TL, st), made.facts(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, k, st))

def last.facts(-R: Data, -O: Data, -TL: Data, st: Co.Engine<R, O, TL>, -pl: Bool, -la: Co.Last<O, TL>) -> {Co.Engine.facts(R, O, TL, Co.Engine.linked(R, O, TL, Co.Engine.with(R, O, TL, st, la), pl)) == Co.Engine.facts(R, O, TL, st) : Co.Facts}:
  match st:
    case Co.Engine{_, _, _, _, _, _, _, _, _}: {==}

def last.types(-R: Data, -O: Data, -TL: Data, +st: Co.Engine<R, O, TL>, +pl: Bool, +la: Co.Last<O, TL>) -> {Co.Engine.types(R, O, TL, Co.Engine.linked(R, O, TL, Co.Engine.with(R, O, TL, st, la), pl)) == Co.Engine.types(R, O, TL, st) : Nm.Trie<Bk.Def>}:
  Equal.cong(Co.Facts, Nm.Trie<Bk.Def>, x => Co.Facts.types(x), Co.Engine.facts(R, O, TL, Co.Engine.linked(R, O, TL, Co.Engine.with(R, O, TL, st, la), pl)), Co.Engine.facts(R, O, TL, st), last.facts(R, O, TL, st, pl, la))

def book.ok(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Bk.Def, k, Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(TO, TL, h))) : Maybe<&2, Bk.Def>}:
  match h:
    case Nil{}: {==}
    case Con{Op.Op.move{Mv.Move.load{+ds}}, +rest}: {==}
    case Con{Op.Op.move{Mv.Move.edit{+es}}, +rest}: edits.same(es, Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)), Op.book(TO, TL, rest), k, book.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k))
    case Con{Op.Op.made{+s, +j}, +rest}:
      %Equal.sym(Nm.Trie<Bk.Def>, Co.Engine.types(TR, TO, TL, Op.Got.state(TR, TO, TL, Co.Engine.made(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), s, j))), Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)), made.types(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n))) : {Nm.Trie.get(Bk.Def, k, _) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(TO, TL, rest))) : Maybe<&2, Bk.Def>}
      book.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      %Equal.sym(Nm.Trie<Bk.Def>, Co.Engine.types(TR, TO, TL, Co.Engine.linked(TR, TO, TL, Co.Engine.with(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), la), pl)), Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)), last.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), pl, la)) : {Nm.Trie.get(Bk.Def, k, _) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(TO, TL, rest))) : Maybe<&2, Bk.Def>}
      book.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k)

# Books with the same defs
# ------------------------

def got.core(d: Maybe<Bk.Def>) -> Maybe<&2, Bk.Def>: Bo.got.val(~(d0 => d0), d)

def got.ok(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) == got.core(El.Book.get(ds, k)) : Maybe<&2, Bk.Def>}:
  Bo.map.got.ok(~(d0 => d0), ~(rs => Fx.Defs.of(rs)), ~(+k0 => {==}), ~(+d0 => +rs => def.here(d0, rs)), ~(+d0 => +rs => +k0 => n => def.rest(d0, rs, k0, n)), ds, k)

def same.get(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, a: Sp.Books.same(ds, es)) -> {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(es)) : Maybe<&2, Bk.Def>}:
  Bo.map.same.get(~(d0 => d0), ~(rs => Fx.Defs.of(rs)), ~(+k0 => {==}), ~(+d0 => +rs => def.here(d0, rs)), ~(+d0 => +rs => +k0 => n => def.rest(d0, rs, k0, n)), ds, es, k, a)

# What our solver says
# --------------------

def D() -> Data:
  Maybe<&2, Bk.Def>

# each of the names ks: so the maps are alike
def same.all(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, ks: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ds: List<&2, Bk.Def>, +e: Op.Same(TO, TL, ds, h)) -> K.Same(Bk.Def, ks, Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Fx.Defs.of(ds)):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      Tuple{Equal.trans(D(), Nm.Trie.get(Bk.Def, k, Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(TO, TL, h))), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), book.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k),
        Equal.sym(D(), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(TO, TL, h))), same.get(ds, Op.book(TO, TL, h), k, e))), same.all(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, h, n, ds, e)}

def core.none(m: Maybe<Bk.Def>, e: {Bo.got.core(m) == None{} : D()}) -> {got.core(m) == None{} : D()}:
  match m:
    case None{}:
      {==}
    case Some{+d}:
      K.ft({Some{d} == None{} : D()}, Equal.cong(D(), Bool, x => Maybe.is_some(&2, Bk.Def, x), Some{Bd.Def.core(d)}, None{}, e))

# a name that has no def without its type has none with it
def none.types(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +k: List<&2, Word(8n)>, e: {Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k) == None{} : D()}) -> {Nm.Trie.get(Bk.Def, k, Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == None{} : D()}:
  +b = Op.book(TO, TL, h)
  %Equal.sym(D(), Nm.Trie.get(Bk.Def, k, Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), got.core(El.Book.get(b, k)), Equal.trans(D(), Nm.Trie.get(Bk.Def, k, Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(b)), got.core(El.Book.get(b, k)), book.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k), got.ok(b, k))) : {_ == None{} : D()}
  core.none(El.Book.get(b, k), Equal.trans(D(), Bo.got.core(El.Book.get(b, k)), Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), None{},
      Equal.sym(D(), Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Bo.got.core(El.Book.get(b, k)), Equal.trans(D(), Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(b)), Bo.got.core(El.Book.get(b, k)), Bo.book.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k), Bo.got.ok(b, k))), e))

# a move changes only the defs of its names
def move.out(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, m: Mv.Move, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +k: List<&2, Word(8n)>, +o: St.Out(Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k)) -> {Nm.Trie.get(Bk.Def, k, Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == Nm.Trie.get(Bk.Def, k, Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) : D()}:
  match m:
    case Mv.Move.load{+ds}:
      +js = Co.Trie.names(Bk.Def, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Nil{})
      Equal.trans(D(), Nm.Trie.get(Bk.Def, k, Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), None{}, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)),
        none.types(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k, Tb.trie.none(Bk.Def, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Nil{}, k, Tb.names.after(ds, js, k, o))),
        Equal.sym(D(), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), None{}, defs.none(ds, js, k, o)))
    case Mv.Move.edit{+es}:
      Equal.sym(D(), Nm.Trie.get(Bk.Def, k, Co.Types.edit(es, Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), Nm.Trie.get(Bk.Def, k, Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), edit.out(es, Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k, o))

def types.in(js: List<&2, List<&2, Word(8n)>>, +t: Fg.Defs(), +u: Fg.Defs(), +k: List<&2, Word(8n)>, i: St.In(js, k), +s: {Co.Types.same(js, t, u) == True{} : Bool}) -> {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : D()}:
  match js:
    case Nil{}:
      K.ff({Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : D()}, i)
    case Con{+j, +rest}:
      +b = Co.Def.same(Nm.Trie.get(Bk.Def, j, t), Nm.Trie.get(Bk.Def, j, u))
      Fg.same.con(Bk.Def, Sd.Name.is_eq(j, k), j, rest, t, u, k, {==}, i, Sm.defs.eq(Nm.Trie.get(Bk.Def, j, t), Nm.Trie.get(Bk.Def, j, u), Kt.and.l(b, Co.Types.same(rest, t, u), s)), x => types.in(rest, t, u, k, x, K.and.r(b, Co.Types.same(rest, t, u), s)))

def move.if(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, b: Bool, +m: Mv.Move, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +k: List<&2, Word(8n)>, +e: {Co.Names.has(Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k) == b : Bool}, +s: {Co.Types.same(Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == True{} : Bool}) ->
  {Nm.Trie.get(Bk.Def, k, Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == Nm.Trie.get(Bk.Def, k, Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) : D()}:
  match b:
    case True{}:
      types.in(Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k, e, s)
    case False{}:
      move.out(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, m, h, n, k, e)

def move.all(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, ks: List<&2, List<&2, Word(8n)>>, +m: Mv.Move, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +s: {Co.Types.same(Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == True{} : Bool}) ->
  K.Same(Bk.Def, ks, Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      Tuple{move.if(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Co.Names.has(Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), m, h, n, k, {==}, s), move.all(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, m, h, n, s)}

# The links that are kept
# -----------------------

def L() -> Data:
  Maybe<&2, Fx.Link>

def renew.out(js: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +ls: Nm.Trie<Fx.Link>, +k: List<&2, Word(8n)>, +o: St.Out(js, k)) -> {Nm.Trie.get(Fx.Link, k, Co.Links.renew(js, t, ls)) == Nm.Trie.get(Fx.Link, k, ls) : Maybe<&2, Fx.Link>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Np.get.other(Fx.Link, k, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls, Np.name.sym(j, k, Bop.or.f.l(Sd.Name.is_eq(j, k), Co.Names.has(rest, k), o))) :
        {Nm.Trie.get(Fx.Link, k, Co.Links.renew(rest, t, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls))) == _ : Maybe<&2, Fx.Link>}
      renew.out(rest, t, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls), k, Bop.or.f.r(Sd.Name.is_eq(j, k), Co.Names.has(rest, k), o))

# once the link of k is right, it stays right
def renew.right.if(b: Bool, +j: List<&2, Word(8n)>, +t: Nm.Trie<Bk.Def>, +ls: Nm.Trie<Fx.Link>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, h: {Nm.Trie.get(Fx.Link, k, ls) == Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Fx.Link>}) ->
  {Nm.Trie.get(Fx.Link, k, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls)) == Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Fx.Link>}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Nm.Trie.get(Fx.Link, _, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls)) == Fx.Link.may(Nm.Trie.get(Bk.Def, _, t)) : Maybe<&2, Fx.Link>}
      Np.get.same(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls)
    case False{}:
      %Equal.sym(Maybe<&2, Fx.Link>, Nm.Trie.get(Fx.Link, k, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls)), Nm.Trie.get(Fx.Link, k, ls), Np.get.other(Fx.Link, k, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls, Np.name.sym(j, k, e))) :
        {_ == Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Fx.Link>}
      h

def renew.right(js: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +ls: Nm.Trie<Fx.Link>, +k: List<&2, Word(8n)>, h: {Nm.Trie.get(Fx.Link, k, ls) == Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Fx.Link>}) ->
  {Nm.Trie.get(Fx.Link, k, Co.Links.renew(js, t, ls)) == Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Fx.Link>}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      renew.right(rest, t, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls), k, renew.right.if(Sd.Name.is_eq(j, k), j, t, ls, k, {==}, h))

def renew.in.if(b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +ls: Nm.Trie<Fx.Link>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, i: {Bool.or(b, Co.Names.has(rest, k)) == True{} : Bool},
  next: St.In(rest, k) -> {Nm.Trie.get(Fx.Link, k, Co.Links.renew(rest, t, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls))) == Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Fx.Link>}) ->
  {Nm.Trie.get(Fx.Link, k, Co.Links.renew(rest, t, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls))) == Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Fx.Link>}:
  match b:
    case True{}:
      renew.right(rest, t, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls), k, (%Np.name.eq(j, k, e) : {Nm.Trie.get(Fx.Link, _, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls)) == Fx.Link.may(Nm.Trie.get(Bk.Def, _, t)) : Maybe<&2, Fx.Link>};
          Np.get.same(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls) : {Nm.Trie.get(Fx.Link, k, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls)) == Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Fx.Link>}))
    case False{}:
      next(i)

def renew.in(js: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +ls: Nm.Trie<Fx.Link>, +k: List<&2, Word(8n)>, i: St.In(js, k)) -> {Nm.Trie.get(Fx.Link, k, Co.Links.renew(js, t, ls)) == Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Fx.Link>}:
  match js:
    case Nil{}:
      K.ff({Nm.Trie.get(Fx.Link, k, ls) == Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Fx.Link>}, i)
    case Con{+j, +rest}:
      renew.in.if(Sd.Name.is_eq(j, k), j, rest, t, ls, k, {==}, i, x => renew.in(rest, t, Nm.Trie.set(Fx.Link, j, Fx.Link.may(Nm.Trie.get(Bk.Def, j, t)), ls), k, x))

# the links of the defs before a move, with those of its names again, are the links of the defs after it
def links.at(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, b: Bool, +m: Mv.Move, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ls: Fg.Links(), +a: Fg.Alike(Fx.Link, ls, Fx.Trie.links(Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), +k: List<&2, Word(8n)>, +e: {Co.Names.has(Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k) == b : Bool}) ->
  {Nm.Trie.get(Fx.Link, k, Co.Links.renew(Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), ls)) == Fx.Link.may(Nm.Trie.get(Bk.Def, k, Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))) : L()}:
  match b:
    case True{}:
      renew.in(Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), ls, k, e)
    case False{}:
      Equal.trans(L(), Nm.Trie.get(Fx.Link, k, Co.Links.renew(Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), ls)), Nm.Trie.get(Fx.Link, k, ls), Fx.Link.may(Nm.Trie.get(Bk.Def, k, Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), renew.out(Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), ls, k, e),
        Equal.trans(L(), Nm.Trie.get(Fx.Link, k, ls), Nm.Trie.get(Fx.Link, k, Fx.Trie.links(Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), Fx.Link.may(Nm.Trie.get(Bk.Def, k, Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), Fg.alike.at(Fx.Link, ls, Fx.Trie.links(Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), a, k),
          Equal.trans(L(), Nm.Trie.get(Fx.Link, k, Fx.Trie.links(Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), Fx.Link.may(Nm.Trie.get(Bk.Def, k, Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), Fx.Link.may(Nm.Trie.get(Bk.Def, k, Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), Li.get.links(Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k),
            Equal.cong(D(), L(), d => Fx.Link.may(d), Nm.Trie.get(Bk.Def, k, Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Nm.Trie.get(Bk.Def, k, Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), move.out(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, m, h, n, k, e)))))

def links.all(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, ks: List<&2, List<&2, Word(8n)>>, +m: Mv.Move, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ls: Fg.Links(), +a: Fg.Alike(Fx.Link, ls, Fx.Trie.links(Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))))) ->
  K.Same(Fx.Link, ks, Co.Links.renew(Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), ls), Fx.Trie.links(Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      +js = Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))
      +u = Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))
      Tuple{Equal.trans(L(), Nm.Trie.get(Fx.Link, k, Co.Links.renew(js, u, ls)), Fx.Link.may(Nm.Trie.get(Bk.Def, k, u)), Nm.Trie.get(Fx.Link, k, Fx.Trie.links(u)), links.at(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Co.Names.has(js, k), m, h, n, ls, a, k, {==}),
        Equal.sym(L(), Nm.Trie.get(Fx.Link, k, Fx.Trie.links(u)), Fx.Link.may(Nm.Trie.get(Bk.Def, k, u)), Li.get.links(u, k))), links.all(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, m, h, n, ls, a)}

def itself(-V: Data, ks: List<&2, List<&2, Word(8n)>>, -t: Nm.Trie<V>) -> K.Same(V, ks, t, t):
  match ks:
    case Nil{}:
      Unit{}
    case Con{k, rest}:
      ({==}, itself(V, rest, t))

def kept.links(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, ke: Co.Kept, +m: Mv.Move, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, x: Ke.Kept.Ok(ke, Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))) ->
  Fg.Alike(Fx.Link, Co.Kept.links(ke, Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Fx.Trie.links(Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))):
  match ke:
    case Co.Kept{True{}, _, +ls, _}:
      (a, _) = x
      links.all(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Fg.Names(Fx.Link, Co.Links.renew(Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), ls), Fx.Trie.links(Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), m, h, n, ls, a)
    case Co.Kept{False{}, _, _, _}:
      itself(Fx.Link, Fg.Names(Fx.Link, Fx.Trie.links(Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Fx.Trie.links(Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), Fx.Trie.links(Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))))

# the links stay when the defs are alike
def turn.all(ks: List<&2, List<&2, Word(8n)>>, +ls: Fg.Links(), +t: Fg.Defs(), +u: Fg.Defs(), +a: Fg.Alike(Fx.Link, ls, Fx.Trie.links(t)), +b: Fg.Alike(Bk.Def, t, u)) -> K.Same(Fx.Link, ks, ls, Fx.Trie.links(u)):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      Tuple{Equal.trans(L(), Nm.Trie.get(Fx.Link, k, ls), Nm.Trie.get(Fx.Link, k, Fx.Trie.links(t)), Nm.Trie.get(Fx.Link, k, Fx.Trie.links(u)), Fg.alike.at(Fx.Link, ls, Fx.Trie.links(t), a, k), Fg.links.at(t, u, b, k)), turn.all(rest, ls, t, u, a, b)}

def turn.kept(ke: Co.Kept, +t: Fg.Defs(), +u: Fg.Defs(), +b: Fg.Alike(Bk.Def, t, u), x: Ke.Kept.Ok(ke, t)) -> Ke.Kept.Ok(ke, u):
  match ke:
    case Co.Kept{True{}, _, +ls, _}:
      (a, e) = x
      (turn.all(Fg.Names(Fx.Link, ls, Fx.Trie.links(u)), ls, t, u, a, b), e)
    case Co.Kept{False{}, _, _, _}:
      x

# The answer that is kept
# -----------------------

# what the engine has of our solver is right: its answer, and what it keeps for the next one
def Facts.Ok(+fs: Co.Facts, fd: Bool) -> Data:
  K.P2({fd == Fg.Found(Co.Facts.types(fs)) : Bool}, Ke.Kept.Ok(Co.Facts.kept(fs), Co.Facts.types(fs)))

def move.answer(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, b: Bool, +m: Mv.Move, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +e: {Co.Types.same(Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == b : Bool}, +fd: Bool, +ke: Co.Kept, o: {fd == Fg.Found(Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) : Bool}, +x: Ke.Kept.Ok(ke, Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))) ->
  Ke.Answer.Ok(Co.Facts.move(b, Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), fd, ke), Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Fg.Found(Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))):
  match b:
    case True{}:
      +t = Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))
      +u = Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))
      +a = move.all(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Fg.Names(Bk.Def, t, u), m, h, n, e)
      (Equal.trans(Bool, fd, Fg.Found(t), Fg.Found(u), o, Fg.found.same(t, u, a)), turn.kept(ke, t, u, a, x))
    case False{}:
      +u = Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))
      Ke.kept.move(Bd.Known.work(u), Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), u, ke, Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), kept.links(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, ke, m, h, n, x), x)

def move.found(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +m: Mv.Move, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ih: Facts.Ok(Co.Engine.facts(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))))) ->
  Ke.Answer.Ok(Co.Facts.move(Co.Types.same(Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Co.Facts.kept(Co.Engine.facts(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Fg.Found(Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))):
  +t = Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))
  +fd = Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))
  +ke = Co.Facts.kept(Co.Engine.facts(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))
  move.answer(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Co.Types.same(Mv.Move.names(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), t, Mv.Move.types(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), m, h, n, {==}, fd, ke, K.p2.fst({fd == Fg.Found(t) : Bool}, Ke.Kept.Ok(ke, t), ih), K.p2.snd({fd == Fg.Found(t) : Bool}, Ke.Kept.Ok(ke, t), ih))

# FACT: the answer that the engine keeps is the one for the defs that it has now
def facts.ok(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, h: Op.Ops(TO, TL), +n: Op.Seed<TR>) -> Facts.Ok(Co.Engine.facts(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))):
  match h:
    case Nil{}:
      ({==}, (Unit{}, Unit{}))
    case Con{Op.Op.move{+m}, +rest}:
      move.found(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, m, rest, n, facts.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n))
    case Con{Op.Op.made{+s, +j}, +rest}:
      %Equal.sym(Co.Facts, Co.Engine.facts(TR, TO, TL, Op.Got.state(TR, TO, TL, Co.Engine.made(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), s, j))), Co.Engine.facts(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)), made.facts(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n))) :
        Facts.Ok(_, Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.Got.state(TR, TO, TL, Co.Engine.made(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), s, j)))))
      +ih = facts.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)
      Hi.made.rest(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, rt => ds => kn => ws => Facts.Ok(Co.Engine.facts(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)), Bd.Known.found(kn)), s, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      %Equal.sym(Co.Facts, Co.Engine.facts(TR, TO, TL, Co.Engine.linked(TR, TO, TL, Co.Engine.with(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), la), pl)), Co.Engine.facts(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)), last.facts(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), pl, la)) :
        Facts.Ok(_, Bd.Known.found(Co.Engine.known(TR, TO, TL, Co.Engine.linked(TR, TO, TL, Co.Engine.with(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), la), pl))))
      Hi.last.case(TR, TO, TL, rt => ds => kn => es => us => ws => Facts.Ok(Co.Engine.facts(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)), Bd.Known.found(kn)), Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), pl, la, facts.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n))

def found.ok(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>) -> {Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == Fg.Found(Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) : Bool}:
  +fs = Co.Engine.facts(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))
  K.p2.fst({Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == Fg.Found(Co.Facts.types(fs)) : Bool}, Ke.Kept.Ok(Co.Facts.kept(fs), Co.Facts.types(fs)), facts.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))

# the work that a book allows is in a body, so its types do not count
def steps.core(m: Maybe<Bk.Def>) -> {Fx.Steps.of(Bo.got.core(m)) == Fx.Steps.of(got.core(m)) : Nat}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{_, _, _, _}}:
      {==}

def steps.same(+ds: List<&2, Bk.Def>) -> {Fx.Trie.steps(Bd.Defs.of(ds)) == Fx.Trie.steps(Fx.Defs.of(ds)) : Nat}:
  +k = Fx.Name.steps()
  %Equal.sym(D(), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Bo.got.core(El.Book.get(ds, k)), Bo.got.ok(ds, k)) : {Fx.Steps.of(_) == Fx.Trie.steps(Fx.Defs.of(ds)) : Nat}
  %Equal.sym(D(), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), got.core(El.Book.get(ds, k)), got.ok(ds, k)) : {Fx.Steps.of(Bo.got.core(El.Book.get(ds, k))) == Fx.Steps.of(_) : Nat}
  steps.core(El.Book.get(ds, k))

# FACT: and it is the one of a fresh compile
def found.fresh(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +f: Nat, +ds: List<&2, Bk.Def>, +e: Op.Same(TO, TL, ds, h)) -> {Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == Bd.Known.found(Bd.Known.of(~lim, f, ds)) : Bool}:
  +t = Co.Engine.types(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))
  +u = Fx.Defs.of(ds)
  %Equal.sym(Bool, Fx.Book.is_found_whole(Bd.Known.work(Bd.Defs.of(ds)), ds), Bool.and(Fx.Book.is_found(Bd.Known.work(Bd.Defs.of(ds)), ds), Fx.Book.is_whole(ds)), Fb.book.found_whole.eq(Bd.Known.work(Bd.Defs.of(ds)), ds)) : {Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == _ : Bool}
  %Equal.sym(Nat, Fx.Trie.steps(Bd.Defs.of(ds)), Fx.Trie.steps(u), steps.same(ds)) : {Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == Bool.and(Fx.Book.is_found(Bd.Work.or(_), ds), Fx.Book.is_whole(ds)) : Bool}
  Equal.trans(Bool, Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Fg.Found(t), Fg.Found(u), found.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), Fg.found.same(t, u, same.all(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Fg.Names(Bk.Def, t, u), h, n, ds, e)))
