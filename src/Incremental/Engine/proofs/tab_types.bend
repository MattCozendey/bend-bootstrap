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
import ../../../Shared/proofs/bools.bend as Bo1
import ../../../Shared/proofs/kit.bend as K1
import ../../../Compiler/Drive/proofs/terms.bend as Te
import ./terms.bend as Te2

# Edits
# -----

def set.name(+d: Bk.Def, t: Nm.Trie<(Bk.Def)>) -> Nm.Trie<(Bk.Def)>:
  Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t)

def types.run(m: Mv.Move, h: Op.Ops(), n: Op.Seed) -> Nm.Trie<Bk.Def>:
  Mv.Move.types(m, Op.run(h, n))

def def.here(+d: Bk.Def, +rest: List<&2, Bk.Def>) -> {Nm.Trie.get(Bk.Def, Bd.Def.name(d), Fx.Defs.of(Con{d, rest})) == Some{d} : Maybe<&2, Bk.Def>}:
  match d:
    case Bk.Def{+j, +t, +v, +o}:
      Np.get.same(Bk.Def, j, Some{d}, Fx.Defs.of(rest))

def def.rest(+d: Bk.Def, +rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, n: K1.No(Te2.is_eq.name(d, k))) -> {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, rest})) == Te2.get.of(k, rest) : Maybe<&2, Bk.Def>}:
  match d:
    case Bk.Def{+j, +t, +v, +o}:
      Np.get.other(Bk.Def, k, j, Some{d}, Fx.Defs.of(rest), Np.name.sym(j, k, n))

def defs.none(ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +o: St.Out(Eg.Defs.names(ds, js), k)) -> {Te2.get.of(k, ds) == None{} : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(Maybe<&2, Bk.Def>, Te2.get.of(k, ds), Te2.get.of(k, rest), def.rest(d, rest, k, K1.or.l(Te2.is_eq.name(d, k), Sd.Names.has(Eg.Defs.names(rest, js), k), o))) : {_ == None{} : Maybe<&2, Bk.Def>}
      defs.none(rest, js, k, K1.or.r(Te2.is_eq.name(d, k), Sd.Names.has(Eg.Defs.names(rest, js), k), o))

def edit.out(es: List<&2, Inc.DefDelta>, +t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, +o: St.Out(Eg.Edits.names(es), k)) -> {Nm.Trie.get(Bk.Def, k, Eg.Types.edit(es, t)) == Nm.Trie.get(Bk.Def, k, t) : Maybe<&2, Bk.Def>}:
  match es:
    case Nil{}:
      {==}
    case Con{Inc.DefDelta.upsert{+d}, +rest}:
      +n = K1.or.l(Te2.is_eq.name(d, k), Sd.Names.has(Eg.Edits.names(rest), k), o)
      %Np.get.other(Bk.Def, k, Bd.Def.name(d), Some{d}, t, Np.name.sym(Bd.Def.name(d), k, n)) : {Nm.Trie.get(Bk.Def, k, Eg.Types.edit(rest, set.name(d, t))) == _ : Maybe<&2, Bk.Def>}
      edit.out(rest, set.name(d, t), k, K1.or.r(Te2.is_eq.name(d, k), Sd.Names.has(Eg.Edits.names(rest), k), o))
    case Con{Inc.DefDelta.remove{+j}, +rest}:
      +n = K1.or.l(Sd.Name.is_eq(j, k), Sd.Names.has(Eg.Edits.names(rest), k), o)
      %Np.get.other(Bk.Def, k, j, None{}, t, Np.name.sym(j, k, n)) : {Nm.Trie.get(Bk.Def, k, Eg.Types.edit(rest, Te2.set.of2(j, t))) == _ : Maybe<&2, Bk.Def>}
      edit.out(rest, Te2.set.of2(j, t), k, K1.or.r(Sd.Name.is_eq(j, k), Sd.Names.has(Eg.Edits.names(rest), k), o))

def remove.other(ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +n: K1.No(Sd.Name.is_eq(j, k))) -> {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(ds, j))) == Te2.get.of(k, ds) : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      -t5 = Fx.Defs.of(Con{d, rest})
      +t4 = Bd.Def.name(d)
      -t2 = Nm.Trie.get(Bk.Def, k, t5)
      +t1 = Inc.Book.remove(rest, j)
      -t3 = Fx.Defs.of(Con{d, t1})
      %Equal.sym(List<&2, Word(8n)>, Inc.Def.name(d), t4, Bo.name.same(d)) : {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove.if(Sd.Name.is_eq(_, j), d, t1))) == Te2.get.of(k, ds) : Maybe<&2, Bk.Def>}
      By.bool.of(Te2.is_eq.name(d, j), b => {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove.if(b, d, t1))) == t2 : Maybe<&2, Bk.Def>}, +e => By.bool.of(Te2.is_eq.name(d, k), c => {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove.if(True{}, d, t1))) == t2 : Maybe<&2, Bk.Def>}, +f => K1.ft({Nm.Trie.get(Bk.Def, k, Fx.Defs.of(t1)) == t2 : Maybe<&2, Bk.Def>}, (%f : {_ == False{} : Bool}; (%Equal.sym(List<&2, Word(8n)>, t4, j, Np.name.eq(t4, j, e)) : K1.No(Sd.Name.is_eq(_, k)); n : K1.No(Te2.is_eq.name(d, k))))), f => (%Equal.sym(Maybe<&2, Bk.Def>, t2, Te2.get.of(k, rest), def.rest(d, rest, k, f)) : {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(t1)) == _ : Maybe<&2, Bk.Def>}; remove.other(rest, j, k, n))), e => By.bool.of(Te2.is_eq.name(d, k), c => {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove.if(False{}, d, t1))) == t2 : Maybe<&2, Bk.Def>}, +f => (%Np.name.eq(t4, k, f) : {Nm.Trie.get(Bk.Def, _, t3) == Nm.Trie.get(Bk.Def, _, t5) : Maybe<&2, Bk.Def>}; (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, t4, t5), Some{d}, def.here(d, rest)) : {Nm.Trie.get(Bk.Def, t4, t3) == _ : Maybe<&2, Bk.Def>}; def.here(d, t1))), +f => (%Equal.sym(Maybe<&2, Bk.Def>, t2, Te2.get.of(k, rest), def.rest(d, rest, k, f)) : {Nm.Trie.get(Bk.Def, k, t3) == _ : Maybe<&2, Bk.Def>}; %remove.other(rest, j, k, n) : {Nm.Trie.get(Bk.Def, k, t3) == _ : Maybe<&2, Bk.Def>}; def.rest(d, t1, k, f))))

def remove.here(ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>) -> {Nm.Trie.get(Bk.Def, j, Fx.Defs.of(Inc.Book.remove(ds, j))) == None{} : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      +t1 = Inc.Book.remove(rest, j)
      %Equal.sym(List<&2, Word(8n)>, Inc.Def.name(d), Bd.Def.name(d), Bo.name.same(d)) : {Nm.Trie.get(Bk.Def, j, Fx.Defs.of(Inc.Book.remove.if(Sd.Name.is_eq(_, j), d, t1))) == None{} : Maybe<&2, Bk.Def>}
      By.bool.of(Te2.is_eq.name(d, j), b => {Nm.Trie.get(Bk.Def, j, Fx.Defs.of(Inc.Book.remove.if(b, d, t1))) == None{} : Maybe<&2, Bk.Def>}, +e => remove.here(rest, j), e => (%remove.here(rest, j) : {Nm.Trie.get(Bk.Def, j, Fx.Defs.of(Con{d, t1})) == _ : Maybe<&2, Bk.Def>}; def.rest(d, t1, j, e)))

def edits.same(es: List<&2, Inc.DefDelta>, +t: Nm.Trie<Bk.Def>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: {Nm.Trie.get(Bk.Def, k, t) == Te2.get.of(k, ds) : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, Eg.Types.edit(es, t)) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.apply_deltas.go(es, ds))) : Maybe<&2, Bk.Def>}:
  match es:
    case Nil{}:
      h
    case Con{Inc.DefDelta.upsert{+d}, +rest}:
      +t3 = Bd.Def.name(d)
      +t5 = Inc.Book.remove(ds, t3)
      -t2 = Nm.Trie.get(Bk.Def, k, set.name(d, t))
      -t1 = Fx.Defs.of(Con{d, t5})
      -t4 = Nm.Trie.get(Bk.Def, k, t1)
      edits.same(rest, set.name(d, t), Inc.Book.upsert(ds, d), k,
        (%Equal.sym(List<&2, Word(8n)>, Inc.Def.name(d), t3, Bo.name.same(d)) : {t2 == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, Inc.Book.remove(ds, _)})) : Maybe<&2, Bk.Def>};
          By.bool.of(Te2.is_eq.name(d, k), b => {t2 == t4 : Maybe<&2, Bk.Def>}, +e => (%Np.name.eq(t3, k, e) : {Nm.Trie.get(Bk.Def, _, set.name(d, t)) == Nm.Trie.get(Bk.Def, _, t1) : Maybe<&2, Bk.Def>}; (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, t3, t1), Some{d}, def.here(d, t5)) : {Nm.Trie.get(Bk.Def, t3, set.name(d, t)) == _ : Maybe<&2, Bk.Def>}; Np.get.same(Bk.Def, t3, Some{d}, t))), +e => (%Equal.sym(Maybe<&2, Bk.Def>, t4, Te2.get.of(k, ds), (%remove.other(ds, t3, k, e) : {t4 == _ : Maybe<&2, Bk.Def>}; def.rest(d, t5, k, e))) : {t2 == _ : Maybe<&2, Bk.Def>}; %h : {t2 == _ : Maybe<&2, Bk.Def>}; Np.get.other(Bk.Def, k, t3, Some{d}, t, Np.name.sym(t3, k, e)))) : {t2 == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.upsert(ds, d))) : Maybe<&2, Bk.Def>}))
    case Con{Inc.DefDelta.remove{+j}, +rest}:
      +t8 = Te2.set.of2(j, t)
      -t7 = Nm.Trie.get(Bk.Def, k, t8)
      -t6 = Fx.Defs.of(Inc.Book.remove(ds, j))
      edits.same(rest, t8, Inc.Book.remove(ds, j), k, By.bool.of(Sd.Name.is_eq(j, k), b2 => {t7 == Nm.Trie.get(Bk.Def, k, t6) : Maybe<&2, Bk.Def>}, +e2 => (%Np.name.eq(j, k, e2) : {Nm.Trie.get(Bk.Def, _, t8) == Nm.Trie.get(Bk.Def, _, t6) : Maybe<&2, Bk.Def>}; (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, t6), None{}, remove.here(ds, j)) : {Nm.Trie.get(Bk.Def, j, t8) == _ : Maybe<&2, Bk.Def>}; Np.get.same(Bk.Def, j, None{}, t))), +e2 => (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, t6), Te2.get.of(k, ds), remove.other(ds, j, k, e2)) : {t7 == _ : Maybe<&2, Bk.Def>}; %h : {t7 == _ : Maybe<&2, Bk.Def>}; Np.get.other(Bk.Def, k, j, None{}, t, Np.name.sym(j, k, e2)))))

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
      -t1 = Op.Got.state(Eg.Engine.made(Op.run(rest, n), s, j))
      %Equal.sym(Nm.Trie<Bk.Def>, Eg.Engine.types(t1), Eg.Engine.types(Op.run(rest, n)), (%made.facts(s, j, Op.run(rest, n)) : {Eg.Facts.types(Eg.Engine.facts(t1)) == Eg.Facts.types(_) : Nm.Trie<Bk.Def>}; {==})) : {Nm.Trie.get(Bk.Def, k, _) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(rest))) : Maybe<&2, Bk.Def>}
      book.ok(rest, n, k)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      -t2 = Eg.Engine.linked(Op.with.run(rest, n, la), pl)
      %Equal.sym(Nm.Trie<Bk.Def>, Eg.Engine.types(t2), Eg.Engine.types(Op.run(rest, n)), (%last.facts(Op.run(rest, n), pl, la) : {Eg.Facts.types(Eg.Engine.facts(t2)) == Eg.Facts.types(_) : Nm.Trie<Bk.Def>}; {==})) : {Nm.Trie.get(Bk.Def, k, _) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(rest))) : Maybe<&2, Bk.Def>}
      book.ok(rest, n, k)

# Books with the same defs
# ------------------------

def got.core(d: Maybe<Bk.Def>) -> Maybe<&2, Bk.Def>:
  match d:
    case Some{_}:
      d
    case None{}:
      d

def got.ok(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Te2.get.of(k, ds) == got.core(El.Book.get(ds, k)) : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +t, +v, +o}, +rest}:
      +t1: Bk.Def = Bk.Def{j, t, v, o}
      -t2 = Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{t1, rest}))
      By.bool(Sd.Name.is_eq(j, k), b => @+e: {Sd.Name.is_eq(Bd.Def.name(t1), k) == b : Bool} -> {t2 == got.core(El.Book.get.if(b, t1, El.Book.get(rest, k))) : Maybe<&2, Bk.Def>}, +e => (%Np.name.eq(Bd.Def.name(t1), k, e) : {Nm.Trie.get(Bk.Def, _, Fx.Defs.of(Con{t1, rest})) == Some{t1} : Maybe<&2, Bk.Def>}; def.here(t1, rest)), e => (%got.ok(rest, k) : {t2 == _ : Maybe<&2, Bk.Def>}; def.rest(t1, rest, k, e)))({==})

def none.get(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +o: St.Out(Sp.Book.names(ds, ks), k)) -> {Te2.get.of(k, ds) == None{} : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +t, +v, +b}, +rest}:
      %none.get(rest, ks, k, K1.or.r(Sd.Name.is_eq(j, k), Sd.Names.has(Sp.Book.names(rest, ks), k), o)) : {Te2.get.of(k, ds) == _ : Maybe<&2, Bk.Def>}
      def.rest(Bk.Def{j, t, v, b}, rest, k, K1.or.l(Sd.Name.is_eq(j, k), Sd.Names.has(Sp.Book.names(rest, ks), k), o))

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
      -t4 = got.core(El.Book.get(ds, k))
      -t3 = Te2.get.of(k, ds)
      +t2 = Sp.Book.names(Op.book(h), Nil{})
      -t1 = Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(h)))
      Tuple{Equal.trans(D(), Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))), t1, t3, book.ok(h, n, k),
        Equal.sym(D(), t3, t1, By.bool.of(Sd.Names.has(Sp.Book.names(ds, t2), k), b => {t3 == t1 : Maybe<&2, Bk.Def>}, +e2 => (%Equal.sym(Maybe<&2, Bk.Def>, t3, t4, got.ok(ds, k)) : {_ == t1 : Maybe<&2, Bk.Def>}; %Equal.sym(Maybe<&2, Bk.Def>, t1, got.core(El.Book.get(Op.book(h), k)), got.ok(Op.book(h), k)) : {t4 == _ : Maybe<&2, Bk.Def>}; (%Bo.agree.at(Sp.Book.names(ds, t2), ds, Op.book(h), k, e2, e) : {t4 == got.core(_) : Maybe<&2, Bk.Def>}; {==})), +e2 => (%Equal.sym(Maybe<&2, Bk.Def>, t1, None{}, none.get(Op.book(h), Nil{}, k, Bo.none.after(ds, t2, k, e2))) : {t3 == _ : Maybe<&2, Bk.Def>}; none.get(ds, t2, k, e2))))), same.all(rest, h, n, ds, e)}

# a move changes only the defs of its names
def move.out(m: Mv.Move, +h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>, +o: St.Out(Mv.Move.names(m, Op.run(h, n)), k)) -> {Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))) == Nm.Trie.get(Bk.Def, k, types.run(m, h, n)) : D()}:
  match m:
    case Mv.Move.load{+ds}:
      -t1 = Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n)))
      +js = Eg.Trie.names(Bk.Def, Eg.Engine.defs(Op.run(h, n)), Nil{})
      %Equal.sym(D(), Te2.get.of(k, ds), None{}, defs.none(ds, js, k, o)) : {t1 == _ : D()}
      (+b = Op.book(h); %Equal.sym(D(), t1, got.core(El.Book.get(b, k)), (%got.ok(b, k) : {t1 == _ : D()}; book.ok(h, n, k))) : {_ == None{} : D()}; {\{None: e2 => {==}; \{Some: +d => e2 => K1.ft({Some{d} == None{} : D()}, Equal.cong(D(), Bool, x => Maybe.is_some(&2, Bk.Def, x), Some{Bd.Def.core(d)}, None{}, e2)); \{}}} : @m2: Maybe<Bk.Def> -> @e2: {Bo.got.core(m2) == None{} : D()} -> {got.core(m2) == None{} : D()}}(El.Book.get(b, k), (%Bo.got.ok(b, k) : {_ == None{} : D()}; %Bo.book.ok(h, n, k) : {_ == None{} : D()}; Tb.trie.none(Bk.Def, Eg.Engine.defs(Op.run(h, n)), Nil{}, k, Tb.names.after(ds, js, k, o)))))
    case Mv.Move.edit{+es}:
      +t2 = Eg.Engine.types(Op.run(h, n))
      Equal.sym(D(), Nm.Trie.get(Bk.Def, k, Eg.Types.edit(es, t2)), Nm.Trie.get(Bk.Def, k, t2), edit.out(es, t2, k, o))

def types.in(js: List<&2, List<&2, Word(8n)>>, +t: Fg.Defs(), +u: Fg.Defs(), +k: List<&2, Word(8n)>, i: St.In(js, k), +s: K1.Yes(Eg.Types.same(js, t, u))) -> {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : D()}:
  match js:
    case Nil{}:
      K1.ff({Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : D()}, i)
    case Con{+j, +rest}:
      +b = Te2.same.get(j, t, u)
      Fg.same.con(Bk.Def, Sd.Name.is_eq(j, k), j, rest, t, u, k, {==}, i, Sm.defs.eq(Nm.Trie.get(Bk.Def, j, t), Nm.Trie.get(Bk.Def, j, u), K1.and.l(b, Eg.Types.same(rest, t, u), s)),
        x => types.in(rest, t, u, k, x, K1.and.r(b, Eg.Types.same(rest, t, u), s)))

def move.all(ks: List<&2, List<&2, Word(8n)>>, +m: Mv.Move, +h: Op.Ops(), +n: Op.Seed, +s: K1.Yes(Eg.Types.same(Mv.Move.names(m, Op.run(h, n)), Eg.Engine.types(Op.run(h, n)), types.run(m, h, n)))) ->
  K.Same(Bk.Def, ks, Eg.Engine.types(Op.run(h, n)), types.run(m, h, n)):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      Tuple{By.bool.of(Sd.Names.has(Mv.Move.names(m, Op.run(h, n)), k), b => {Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))) == Nm.Trie.get(Bk.Def, k, types.run(m, h, n)) : D()}, +e => types.in(Mv.Move.names(m, Op.run(h, n)), Eg.Engine.types(Op.run(h, n)), types.run(m, h, n), k, e, s), e => move.out(m, h, n, k, e)), move.all(rest, m, h, n, s)}

# The links that are kept
# -----------------------

def L() -> Data:
  Maybe<&2, Fx.Link>

def renew.out(js: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +ls: Nm.Trie<Fx.Link>, +k: List<&2, Word(8n)>, +o: St.Out(js, k)) -> {Nm.Trie.get(Fx.Link, k, Eg.Links.renew(js, t, ls)) == Nm.Trie.get(Fx.Link, k, ls) : Maybe<&2, Fx.Link>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +t1 = Nm.Trie.set(Fx.Link, j, Te2.may.get(j, t), ls)
      %Np.get.other(Fx.Link, k, j, Te2.may.get(j, t), ls, Np.name.sym(j, k, K1.or.l(Sd.Name.is_eq(j, k), Sd.Names.has(rest, k), o))) :
        {Nm.Trie.get(Fx.Link, k, Eg.Links.renew(rest, t, t1)) == _ : Maybe<&2, Fx.Link>}
      renew.out(rest, t, t1, k, K1.or.r(Sd.Name.is_eq(j, k), Sd.Names.has(rest, k), o))

def renew.right(js: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +ls: Nm.Trie<Fx.Link>, +k: List<&2, Word(8n)>, h: {Nm.Trie.get(Fx.Link, k, ls) == Te2.may.get(k, t) : Maybe<&2, Fx.Link>}) ->
  {Nm.Trie.get(Fx.Link, k, Eg.Links.renew(js, t, ls)) == Te2.may.get(k, t) : Maybe<&2, Fx.Link>}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      +t1 = Nm.Trie.set(Fx.Link, j, Te2.may.get(j, t), ls)
      renew.right(rest, t, t1, k, By.bool.of(Sd.Name.is_eq(j, k), b => {Nm.Trie.get(Fx.Link, k, t1) == Te2.may.get(k, t) : Maybe<&2, Fx.Link>}, +e => (%Np.name.eq(j, k, e) : {Nm.Trie.get(Fx.Link, _, t1) == Fx.Link.may(Nm.Trie.get(Bk.Def, _, t)) : Maybe<&2, Fx.Link>}; Np.get.same(Fx.Link, j, Te2.may.get(j, t), ls)), e => (%Equal.sym(Maybe<&2, Fx.Link>, Nm.Trie.get(Fx.Link, k, t1), Nm.Trie.get(Fx.Link, k, ls), Np.get.other(Fx.Link, k, j, Te2.may.get(j, t), ls, Np.name.sym(j, k, e))) : {_ == Te2.may.get(k, t) : Maybe<&2, Fx.Link>}; h)))

def renew.in(js: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +ls: Nm.Trie<Fx.Link>, +k: List<&2, Word(8n)>, i: St.In(js, k)) -> {Nm.Trie.get(Fx.Link, k, Eg.Links.renew(js, t, ls)) == Te2.may.get(k, t) : Maybe<&2, Fx.Link>}:
  match js:
    case Nil{}:
      K1.ff({Nm.Trie.get(Fx.Link, k, ls) == Te2.may.get(k, t) : Maybe<&2, Fx.Link>}, i)
    case Con{+j, +rest}:
      +t1 = Nm.Trie.set(Fx.Link, j, Te2.may.get(j, t), ls)
      By.bool.of(Sd.Name.is_eq(j, k), b => @i2: K1.Yes(Bool.or(b, Sd.Names.has(rest, k))) -> {Nm.Trie.get(Fx.Link, k, Eg.Links.renew(rest, t, t1)) == Te2.may.get(k, t) : Maybe<&2, Fx.Link>}, +e => i2 => renew.right(rest, t, t1, k, (%Np.name.eq(j, k, e) : {Nm.Trie.get(Fx.Link, _, t1) == Fx.Link.may(Nm.Trie.get(Bk.Def, _, t)) : Maybe<&2, Fx.Link>}; Np.get.same(Fx.Link, j, Te2.may.get(j, t), ls) : {Nm.Trie.get(Fx.Link, k, t1) == Te2.may.get(k, t) : Maybe<&2, Fx.Link>})), e => i2 => renew.in(rest, t, t1, k, i2))(i)

def links.all(ks: List<&2, List<&2, Word(8n)>>, +m: Mv.Move, +h: Op.Ops(), +n: Op.Seed, +ls: Fg.Links(), +a: Fg.Alike(Fx.Link, ls, Fx.Trie.links(Eg.Engine.types(Op.run(h, n))))) ->
  K.Same(Fx.Link, ks, Eg.Links.renew(Mv.Move.names(m, Op.run(h, n)), types.run(m, h, n), ls), Fx.Trie.links(types.run(m, h, n))):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      +t3 = types.run(m, h, n)
      +t2 = Mv.Move.names(m, Op.run(h, n))
      -t1 = Nm.Trie.get(Fx.Link, k, Eg.Links.renew(t2, t3, ls))
      +js = t2
      +u = t3
      -t4 = Nm.Trie.get(Fx.Link, k, Fx.Trie.links(u))
      Tuple{Equal.trans(L(), Nm.Trie.get(Fx.Link, k, Eg.Links.renew(js, u, ls)), Te2.may.get(k, u), t4, By.bool(Sd.Names.has(js, k), b => @+e: {Sd.Names.has(t2, k) == b : Bool} -> {t1 == Fx.Link.may(Nm.Trie.get(Bk.Def, k, t3)) : L()}, +e => renew.in(t2, t3, ls, k, e), +e => (%move.out(m, h, n, k, e) : {t1 == Fx.Link.may(_) : L()}; %Li.get.links(Eg.Engine.types(Op.run(h, n)), k) : {t1 == _ : L()}; %Fg.alike.at(Fx.Link, ls, Fx.Trie.links(Eg.Engine.types(Op.run(h, n))), a, k) : {t1 == _ : L()}; renew.out(t2, t3, ls, k, e)))({==}),
        Equal.sym(L(), t4, Te2.may.get(k, u), Li.get.links(u, k))), links.all(rest, m, h, n, ls, a)}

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
  K1.P2({fd == Fg.Found(Eg.Facts.types(fs)) : Bool}, Ke.Kept.Ok(Eg.Facts.kept(fs), Eg.Facts.types(fs)))

# FACT: the answer that the engine keeps is the one for the defs that it has now
def facts.ok(h: Op.Ops(), +n: Op.Seed) -> Facts.Ok(Eg.Engine.facts(Op.run(h, n)), Op.found.known(h, n)):
  match h:
    case Nil{}:
      ({==}, (Unit{}, Unit{}))
    case Con{Op.Op.move{+m}, +rest}:
      +t7 = facts.ok(rest, n)
      +t4 = Eg.Engine.types(Op.run(rest, n))
      +t3 = Mv.Move.names(m, Op.run(rest, n))
      +t1 = types.run(m, rest, n)
      +t5 = Fx.Trie.links(t1)
      +t = t4
      +fd = Op.found.known(rest, n)
      +ke = Eg.Facts.kept(Eg.Engine.facts(Op.run(rest, n)))
      -t6 = Ke.Kept.Ok(ke, t)
      By.bool(Eg.Types.same(t3, t, t1), b => @+e: {Eg.Types.same(t3, t4, t1) == b : Bool} -> Ke.Answer.Ok(Eg.Facts.move(b, t3, t1, fd, ke), t1, Fg.Found(t1)), +e => (+t2 = t4; +u = t1; +a = move.all(Fg.Names(Bk.Def, t2, u), m, rest, n, e); (Equal.trans(Bool, fd, Fg.Found(t2), Fg.Found(u), K1.p2.fst({fd == Fg.Found(t) : Bool}, t6, t7), Fg.found.same(t2, u, a)), {\{Eg.Kept: \{True: _ => +ls2 => _ => \{Tuple: a3 => e2 => (turn.all(Fg.Names(Fx.Link, ls2, Fx.Trie.links(u)), ls2, t2, u, a3, a), e2); \{}}; \{False: _ => _ => _ => x3 => x3; \{}}}; \{}} : @ke3: Eg.Kept -> @x3: Ke.Kept.Ok(ke3, t2) -> Ke.Kept.Ok(ke3, u)}(ke, K1.p2.snd({fd == Fg.Found(t) : Bool}, t6, t7)))), e => (+u = t1; Ke.kept.move(Bd.Known.work(u), t3, u, ke, t4, {\{Eg.Kept: \{True: _ => +ls => _ => \{Tuple: a2 => _ => links.all(Fg.Names(Fx.Link, Eg.Links.renew(t3, t1, ls), t5), m, rest, n, ls, a2); \{}}; \{False: _ => _ => _ => x2 => itself(Fx.Link, Fg.Names(Fx.Link, t5, t5), t5); \{}}}; \{}} : @ke2: Eg.Kept -> @x2: Ke.Kept.Ok(ke2, t4) -> Fg.Alike(Fx.Link, Eg.Kept.links(ke2, t3, t1), t5)}(ke, K1.p2.snd({fd == Fg.Found(t) : Bool}, t6, t7)), K1.p2.snd({fd == Fg.Found(t) : Bool}, t6, t7))))({==})
    case Con{Op.Op.made{+s, +j}, +rest}:
      +t8 = Op.run(rest, n)
      %Equal.sym(Eg.Facts, Eg.Engine.facts(Op.Got.state(Eg.Engine.made(t8, s, j))), Eg.Engine.facts(t8), made.facts(s, j, t8)) :
        Facts.Ok(_, Bd.Known.found(Eg.Engine.known(Op.Got.state(Eg.Engine.made(t8, s, j)))))
      +ih = facts.ok(rest, n)
      Hi.made.rest(rt => ds => kn => ws => Facts.Ok(Eg.Engine.facts(t8), Bd.Known.found(kn)), s, j, t8, ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      -t9 = Eg.Engine.linked(Op.with.run(rest, n, la), pl)
      %Equal.sym(Eg.Facts, Eg.Engine.facts(t9), Eg.Engine.facts(Op.run(rest, n)), last.facts(Op.run(rest, n), pl, la)) :
        Facts.Ok(_, Bd.Known.found(Eg.Engine.known(t9)))
      Hi.last.case(rt => ds => kn => es => us => ws => Facts.Ok(Eg.Engine.facts(Op.run(rest, n)), Bd.Known.found(kn)), Op.run(rest, n), pl, la, facts.ok(rest, n))

# FACT: and it is the one of a fresh compile
def found.fresh(+h: Op.Ops(), +n: Op.Seed, +f: Nat, +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h)) -> {Op.found.known(h, n) == Bd.Known.found(Bd.Known.of(f, ds)) : Bool}:
  -t1 = Op.found.known(h, n)
  +t = Eg.Engine.types(Op.run(h, n))
  +u = Fx.Defs.of(ds)
  %Equal.sym(Bool, Fx.Book.is_found_whole(Bd.Known.work(Bd.Defs.of(ds)), ds), Bool.and(Fx.Book.is_found(Bd.Known.work(Bd.Defs.of(ds)), ds), Fx.Book.is_whole(ds)), Fb.book.found_whole.eq(Bd.Known.work(Bd.Defs.of(ds)), ds)) : {t1 == _ : Bool}
  %Equal.sym(Nat, Fx.Trie.steps(Bd.Defs.of(ds)), Fx.Trie.steps(u), (+k = Fx.Name.steps(); %Equal.sym(D(), Te.get.of(k, ds), Bo.got.core(El.Book.get(ds, k)), Bo.got.ok(ds, k)) : {Fx.Steps.of(_) == Fx.Trie.steps(Fx.Defs.of(ds)) : Nat}; %Equal.sym(D(), Te2.get.of(k, ds), got.core(El.Book.get(ds, k)), got.ok(ds, k)) : {Fx.Steps.of(Bo.got.core(El.Book.get(ds, k))) == Fx.Steps.of(_) : Nat}; {\{None: {==}; \{Some: \{Bk.Def: _ => _ => _ => _ => {==}; \{}}; \{}}} : @m2: Maybe<Bk.Def> -> {Fx.Steps.of(Bo.got.core(m2)) == Fx.Steps.of(got.core(m2)) : Nat}}(El.Book.get(ds, k)))) : {t1 == Bool.and(Fx.Book.is_found(Bd.Work.or(_), ds), Fx.Book.is_whole(ds)) : Bool}
  %Fg.found.same(t, u, same.all(Fg.Names(Bk.Def, t, u), h, n, ds, e)) : {t1 == _ : Bool}
  (+fs = Eg.Engine.facts(Op.run(h, n)); K1.p2.fst({t1 == Fg.Found(Eg.Facts.types(fs)) : Bool}, Ke.Kept.Ok(Eg.Facts.kept(fs), Eg.Facts.types(fs)), facts.ok(h, n)))
