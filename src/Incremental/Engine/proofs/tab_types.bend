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

def defs.none(ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +o: St.Out(Eg.Defs.names(ds, js), k)) -> {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, rest})), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(rest)), def.rest(d, rest, k, St.or.no.l(Sd.Name.is_eq(Bd.Def.name(d), k), Eg.Names.has(Eg.Defs.names(rest, js), k), o))) : {_ == None{} : Maybe<&2, Bk.Def>}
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

def remove.con(b: Bool, c: Bool, +d: Bk.Def, +ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(Bd.Def.name(d), j) == b : Bool}, +f: {Sd.Name.is_eq(Bd.Def.name(d), k) == c : Bool}, +n: {Sd.Name.is_eq(j, k) == False{} : Bool},
  ih: {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(ds, j))) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove.if(b, d, Inc.Book.remove(ds, j)))) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, ds})) : Maybe<&2, Bk.Def>}:
  match b c:
    case True{} True{}:
      K.ft({Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(ds, j))) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, ds})) : Maybe<&2, Bk.Def>},
        Equal.trans(Bool, True{}, Sd.Name.is_eq(Bd.Def.name(d), k), False{}, Equal.sym(Bool, Sd.Name.is_eq(Bd.Def.name(d), k), True{}, f),
          (%Equal.sym(List<&2, Word(8n)>, Bd.Def.name(d), j, Np.name.eq(Bd.Def.name(d), j, e)) : {Sd.Name.is_eq(_, k) == False{} : Bool}; n : {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool})))
    case True{} False{}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(ds, j))), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, ds})), ih,
        Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, ds})), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), get.con.other(d, ds, k, f)))
    case False{} True{}:
      %Np.name.eq(Bd.Def.name(d), k, f) : {Nm.Trie.get(Bk.Def, _, Fx.Defs.of(Con{d, Inc.Book.remove(ds, j)})) == Nm.Trie.get(Bk.Def, _, Fx.Defs.of(Con{d, ds})) : Maybe<&2, Bk.Def>}
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Fx.Defs.of(Con{d, Inc.Book.remove(ds, j)})), Some{d}, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Fx.Defs.of(Con{d, ds})), def.here(d, Inc.Book.remove(ds, j)),
        Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Fx.Defs.of(Con{d, ds})), Some{d}, def.here(d, ds)))
    case False{} False{}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, Inc.Book.remove(ds, j)})), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(ds, j))), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, ds})), get.con.other(d, Inc.Book.remove(ds, j), k, f),
        Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(ds, j))), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, ds})), ih,
          Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, ds})), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), get.con.other(d, ds, k, f))))

def remove.other(ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +n: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(ds, j))) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Inc.Def.name(d), Bd.Def.name(d), Bo.name.same(d)) : {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove.if(Sd.Name.is_eq(_, j), d, Inc.Book.remove(rest, j)))) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, rest})) : Maybe<&2, Bk.Def>}
      remove.con(Sd.Name.is_eq(Bd.Def.name(d), j), Sd.Name.is_eq(Bd.Def.name(d), k), d, rest, j, k, {==}, {==}, n, remove.other(rest, j, k, n))

def remove.here.if(b: Bool, +d: Bk.Def, +ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(Bd.Def.name(d), j) == b : Bool}, ih: {Nm.Trie.get(Bk.Def, j, Fx.Defs.of(Inc.Book.remove(ds, j))) == None{} : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, j, Fx.Defs.of(Inc.Book.remove.if(b, d, Inc.Book.remove(ds, j)))) == None{} : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      ih
    case False{}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Fx.Defs.of(Con{d, Inc.Book.remove(ds, j)})), Nm.Trie.get(Bk.Def, j, Fx.Defs.of(Inc.Book.remove(ds, j))), None{}, get.con.other(d, Inc.Book.remove(ds, j), j, e), ih)

def remove.here(ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>) -> {Nm.Trie.get(Bk.Def, j, Fx.Defs.of(Inc.Book.remove(ds, j))) == None{} : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Inc.Def.name(d), Bd.Def.name(d), Bo.name.same(d)) : {Nm.Trie.get(Bk.Def, j, Fx.Defs.of(Inc.Book.remove.if(Sd.Name.is_eq(_, j), d, Inc.Book.remove(rest, j)))) == None{} : Maybe<&2, Bk.Def>}
      remove.here.if(Sd.Name.is_eq(Bd.Def.name(d), j), d, rest, j, {==}, remove.here(rest, j))

def upsert.if(b: Bool, +d: Bk.Def, +t: Nm.Trie<Bk.Def>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(Bd.Def.name(d), k) == b : Bool}, h: {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t)) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})) : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      %Np.name.eq(Bd.Def.name(d), k, e) : {Nm.Trie.get(Bk.Def, _, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t)) == Nm.Trie.get(Bk.Def, _, Fx.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})) : Maybe<&2, Bk.Def>}
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t)), Some{d}, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Fx.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})),
        Np.get.same(Bk.Def, Bd.Def.name(d), Some{d}, t),
        Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d), Fx.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), Some{d}, def.here(d, Inc.Book.remove(ds, Bd.Def.name(d)))))
    case False{}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t)), Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})),
        Np.get.other(Bk.Def, k, Bd.Def.name(d), Some{d}, t, Np.name.sym(Bd.Def.name(d), k, e)),
        Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), h,
          Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)),
            Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(ds, Bd.Def.name(d)))), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)),
              get.con.other(d, Inc.Book.remove(ds, Bd.Def.name(d)), k, e), remove.other(ds, Bd.Def.name(d), k, e)))))

def remove.if(b: Bool, +j: List<&2, Word(8n)>, +t: Nm.Trie<Bk.Def>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, h: {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, None{}, t)) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(ds, j))) : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Nm.Trie.get(Bk.Def, _, Nm.Trie.set(Bk.Def, j, None{}, t)) == Nm.Trie.get(Bk.Def, _, Fx.Defs.of(Inc.Book.remove(ds, j))) : Maybe<&2, Bk.Def>}
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Nm.Trie.set(Bk.Def, j, None{}, t)), None{}, Nm.Trie.get(Bk.Def, j, Fx.Defs.of(Inc.Book.remove(ds, j))), Np.get.same(Bk.Def, j, None{}, t),
        Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Fx.Defs.of(Inc.Book.remove(ds, j))), None{}, remove.here(ds, j)))
    case False{}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, None{}, t)), Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(ds, j))), Np.get.other(Bk.Def, k, j, None{}, t, Np.name.sym(j, k, e)),
        Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(ds, j))), h,
          Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.remove(ds, j))), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), remove.other(ds, j, k, e))))

def edits.same(es: List<&2, Inc.DefDelta>, +t: Nm.Trie<Bk.Def>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, Eg.Types.edit(es, t)) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.apply_deltas.go(es, ds))) : Maybe<&2, Bk.Def>}:
  match es:
    case Nil{}:
      h
    case Con{Inc.DefDelta.upsert{+d}, +rest}:
      edits.same(rest, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t), Inc.Book.upsert(ds, d), k,
        (%Equal.sym(List<&2, Word(8n)>, Inc.Def.name(d), Bd.Def.name(d), Bo.name.same(d)) : {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t)) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, Inc.Book.remove(ds, _)})) : Maybe<&2, Bk.Def>};
          upsert.if(Sd.Name.is_eq(Bd.Def.name(d), k), d, t, ds, k, {==}, h) : {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{d}, t)) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Inc.Book.upsert(ds, d))) : Maybe<&2, Bk.Def>}))
    case Con{Inc.DefDelta.remove{+j}, +rest}:
      edits.same(rest, Nm.Trie.set(Bk.Def, j, None{}, t), Inc.Book.remove(ds, j), k, remove.if(Sd.Name.is_eq(j, k), j, t, ds, k, {==}, h))

# The book of a history
# ---------------------

def keep.types(+o: Bd.Out, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> {Eg.Engine.types(Eg.Engine.keep(o, s, j, st)) == Eg.Engine.types(st) : Nm.Trie<Bk.Def>}:
  %Equal.sym(Eg.Engine, Eg.Engine.keep(o, s, j, st), Eg.Engine.keep.of(Hi.New(o, j, st), Hi.Wide(Hi.Fits(o, j, st)), o, s, j, st), Hi.keep.is(o, s, j, st)) : {Eg.Engine.types(_) == Eg.Engine.types(st) : Nm.Trie<Bk.Def>}
  {==}

# a request for an object does not change them
def made.types(+s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine) -> {Eg.Engine.types(Op.Got.state(Eg.Engine.made(st, s, k))) == Eg.Engine.types(st) : Nm.Trie<Bk.Def>}:
  Hi.made.case(x => {Eg.Engine.types(x) == Eg.Engine.types(st) : Nm.Trie<Bk.Def>}, s, k, st, {==}, +o => f => e => keep.types(o, s, k, st))

# and neither does the end of a compile
def last.types(st: Eg.Engine, -pl: Bool, -la: Eg.Last) -> {Eg.Engine.types(Eg.Engine.linked(Eg.Engine.with(st, la), pl)) == Eg.Engine.types(st) : Nm.Trie<Bk.Def>}:
  match st:
    case Eg.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def book.ok(h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(h))) : Maybe<&2, Bk.Def>}:
  match h:
    case Nil{}:
      {==}
    case Con{Op.Op.move{Mv.Move.load{+ds}}, +rest}:
      {==}
    case Con{Op.Op.move{Mv.Move.edit{+es}}, +rest}:
      edits.same(es, Eg.Engine.types(Op.run(rest, n)), Op.book(rest), k, book.ok(rest, n, k))
    case Con{Op.Op.made{+s, +j}, +rest}:
      %Equal.sym(Nm.Trie<Bk.Def>, Eg.Engine.types(Op.Got.state(Eg.Engine.made(Op.run(rest, n), s, j))), Eg.Engine.types(Op.run(rest, n)), made.types(s, j, Op.run(rest, n))) : {Nm.Trie.get(Bk.Def, k, _) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(rest))) : Maybe<&2, Bk.Def>}
      book.ok(rest, n, k)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      %Equal.sym(Nm.Trie<Bk.Def>, Eg.Engine.types(Eg.Engine.linked(Eg.Engine.with(Op.run(rest, n), la), pl)), Eg.Engine.types(Op.run(rest, n)), last.types(Op.run(rest, n), pl, la)) : {Nm.Trie.get(Bk.Def, k, _) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(rest))) : Maybe<&2, Bk.Def>}
      book.ok(rest, n, k)

# Books with the same defs
# ------------------------

def got.core(d: Maybe<Bk.Def>) -> Maybe<&2, Bk.Def>:
  match d:
    case Some{d0}:
      Some{d0}
    case None{}:
      None{}

def got.if(b: Bool, +d: Bk.Def, +rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(Bd.Def.name(d), k) == b : Bool}, ih: {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(rest)) == got.core(El.Book.get(rest, k)) : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, rest})) == got.core(El.Book.get.if(b, d, El.Book.get(rest, k))) : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      %Np.name.eq(Bd.Def.name(d), k, e) : {Nm.Trie.get(Bk.Def, _, Fx.Defs.of(Con{d, rest})) == Some{d} : Maybe<&2, Bk.Def>}
      def.here(d, rest)
    case False{}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{d, rest})), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(rest)), got.core(El.Book.get(rest, k)), get.con.other(d, rest, k, e), ih)

def got.ok(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) == got.core(El.Book.get(ds, k)) : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +t, +v, +o}, +rest}:
      got.if(Sd.Name.is_eq(j, k), Bk.Def{j, t, v, o}, rest, k, {==}, got.ok(rest, k))

def none.get(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +o: St.Out(Sp.Book.names(ds, ks), k)) -> {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +t, +v, +b}, +rest}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Con{Bk.Def{j, t, v, b}, rest})), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(rest)), None{}, get.con.other(Bk.Def{j, t, v, b}, rest, k, St.or.no.l(Sd.Name.is_eq(j, k), Eg.Names.has(Sp.Book.names(rest, ks), k), o)),
        none.get(rest, ks, k, St.or.no.r(Sd.Name.is_eq(j, k), Eg.Names.has(Sp.Book.names(rest, ks), k), o)))

def same.if(b: Bool, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +e: {Eg.Names.has(Sp.Book.names(ds, Sp.Book.names(es, Nil{})), k) == b : Bool}, a: Sp.Books.same(ds, es)) -> {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(es)) : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), got.core(El.Book.get(ds, k)), got.ok(ds, k)) : {_ == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(es)) : Maybe<&2, Bk.Def>}
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(es)), got.core(El.Book.get(es, k)), got.ok(es, k)) : {got.core(El.Book.get(ds, k)) == _ : Maybe<&2, Bk.Def>}
      Equal.cong(Maybe<Bk.Def>, Maybe<&2, Bk.Def>, d => got.core(d), El.Book.get(ds, k), El.Book.get(es, k), Bo.agree.at(Sp.Book.names(ds, Sp.Book.names(es, Nil{})), ds, es, k, e, a))
    case False{}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), None{}, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(es)), none.get(ds, Sp.Book.names(es, Nil{}), k, e),
        Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(es)), None{}, none.get(es, Nil{}, k, Bo.none.after(ds, Sp.Book.names(es, Nil{}), k, e))))

def same.get(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, a: Sp.Books.same(ds, es)) -> {Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)) == Nm.Trie.get(Bk.Def, k, Fx.Defs.of(es)) : Maybe<&2, Bk.Def>}:
  same.if(Eg.Names.has(Sp.Book.names(ds, Sp.Book.names(es, Nil{})), k), ds, es, k, {==}, a)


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
        Equal.sym(D(), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(Op.book(h))), same.get(ds, Op.book(h), k, e))), same.all(rest, h, n, ds, e)}

def core.none(m: Maybe<Bk.Def>, e: {Bo.got.core(m) == None{} : D()}) -> {got.core(m) == None{} : D()}:
  match m:
    case None{}:
      {==}
    case Some{+d}:
      K.ft({Some{d} == None{} : D()}, Equal.cong(D(), Bool, x => Maybe.is_some(&2, Bk.Def, x), Some{Bd.Def.core(d)}, None{}, e))

# a name that has no def without its type has none with it
def none.types(+h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>, e: {Ag.Def.at(Op.run(h, n), k) == None{} : D()}) -> {Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))) == None{} : D()}:
  +b = Op.book(h)
  %Equal.sym(D(), Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))), got.core(El.Book.get(b, k)), Equal.trans(D(), Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(b)), got.core(El.Book.get(b, k)), book.ok(h, n, k), got.ok(b, k))) : {_ == None{} : D()}
  core.none(El.Book.get(b, k),
    Equal.trans(D(), Bo.got.core(El.Book.get(b, k)), Ag.Def.at(Op.run(h, n), k), None{},
      Equal.sym(D(), Ag.Def.at(Op.run(h, n), k), Bo.got.core(El.Book.get(b, k)), Equal.trans(D(), Ag.Def.at(Op.run(h, n), k), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(b)), Bo.got.core(El.Book.get(b, k)), Bo.book.ok(h, n, k), Bo.got.ok(b, k))), e))

# a move changes only the defs of its names
def move.out(m: Mv.Move, +h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>, +o: St.Out(Mv.Move.names(m, Op.run(h, n)), k)) -> {Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))) == Nm.Trie.get(Bk.Def, k, Mv.Move.types(m, Op.run(h, n))) : D()}:
  match m:
    case Mv.Move.load{+ds}:
      +js = Eg.Trie.names(Bk.Def, Eg.Engine.defs(Op.run(h, n)), Nil{})
      Equal.trans(D(), Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))), None{}, Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)),
        none.types(h, n, k, Tb.trie.none(Bk.Def, Eg.Engine.defs(Op.run(h, n)), Nil{}, k, Tb.names.after(ds, js, k, o))),
        Equal.sym(D(), Nm.Trie.get(Bk.Def, k, Fx.Defs.of(ds)), None{}, defs.none(ds, js, k, o)))
    case Mv.Move.edit{+es}:
      Equal.sym(D(), Nm.Trie.get(Bk.Def, k, Eg.Types.edit(es, Eg.Engine.types(Op.run(h, n)))), Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))), edit.out(es, Eg.Engine.types(Op.run(h, n)), k, o))

def types.in(js: List<&2, List<&2, Word(8n)>>, +t: Fg.Defs(), +u: Fg.Defs(), +k: List<&2, Word(8n)>, i: St.In(js, k), +s: {Eg.Types.same(js, t, u) == True{} : Bool}) -> {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : D()}:
  match js:
    case Nil{}:
      K.ff({Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : D()}, i)
    case Con{+j, +rest}:
      +b = Eg.Def.same(Nm.Trie.get(Bk.Def, j, t), Nm.Trie.get(Bk.Def, j, u))
      Fg.same.con(Sd.Name.is_eq(j, k), j, rest, t, u, k, {==}, i, Sm.defs.eq(Nm.Trie.get(Bk.Def, j, t), Nm.Trie.get(Bk.Def, j, u), K.and.l(b, Eg.Types.same(rest, t, u), s)),
        x => types.in(rest, t, u, k, x, K.and.r(b, Eg.Types.same(rest, t, u), s)))

def move.if(b: Bool, +m: Mv.Move, +h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>, +e: {Eg.Names.has(Mv.Move.names(m, Op.run(h, n)), k) == b : Bool}, +s: {Eg.Types.same(Mv.Move.names(m, Op.run(h, n)), Eg.Engine.types(Op.run(h, n)), Mv.Move.types(m, Op.run(h, n))) == True{} : Bool}) ->
  {Nm.Trie.get(Bk.Def, k, Eg.Engine.types(Op.run(h, n))) == Nm.Trie.get(Bk.Def, k, Mv.Move.types(m, Op.run(h, n))) : D()}:
  match b:
    case True{}:
      types.in(Mv.Move.names(m, Op.run(h, n)), Eg.Engine.types(Op.run(h, n)), Mv.Move.types(m, Op.run(h, n)), k, e, s)
    case False{}:
      move.out(m, h, n, k, e)

def move.all(ks: List<&2, List<&2, Word(8n)>>, +m: Mv.Move, +h: Op.Ops(), +n: Op.Seed, +s: {Eg.Types.same(Mv.Move.names(m, Op.run(h, n)), Eg.Engine.types(Op.run(h, n)), Mv.Move.types(m, Op.run(h, n))) == True{} : Bool}) ->
  K.Same(Bk.Def, ks, Eg.Engine.types(Op.run(h, n)), Mv.Move.types(m, Op.run(h, n))):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      Tuple{move.if(Eg.Names.has(Mv.Move.names(m, Op.run(h, n)), k), m, h, n, k, {==}, s), move.all(rest, m, h, n, s)}

def move.found(b: Bool, +m: Mv.Move, +h: Op.Ops(), +n: Op.Seed, +e: {Eg.Types.same(Mv.Move.names(m, Op.run(h, n)), Eg.Engine.types(Op.run(h, n)), Mv.Move.types(m, Op.run(h, n))) == b : Bool},
  ih: {Bd.Known.found(Eg.Engine.known(Op.run(h, n))) == Fx.Trie.found(Eg.Engine.types(Op.run(h, n))) : Bool}) ->
  {Eg.Types.found(b, Bd.Known.found(Eg.Engine.known(Op.run(h, n))), Mv.Move.types(m, Op.run(h, n))) == Fx.Trie.found(Mv.Move.types(m, Op.run(h, n))) : Bool}:
  match b:
    case True{}:
      +t = Eg.Engine.types(Op.run(h, n))
      +u = Mv.Move.types(m, Op.run(h, n))
      Equal.trans(Bool, Bd.Known.found(Eg.Engine.known(Op.run(h, n))), Fx.Trie.found(t), Fx.Trie.found(u), ih, Fg.found.same(t, u, move.all(Fg.Names(t, u), m, h, n, e)))
    case False{}:
      {==}

# FACT: the answer that the engine keeps is the one for the defs that it has now
def found.ok(h: Op.Ops(), +n: Op.Seed) -> {Bd.Known.found(Eg.Engine.known(Op.run(h, n))) == Fx.Trie.found(Eg.Engine.types(Op.run(h, n))) : Bool}:
  match h:
    case Nil{}:
      {==}
    case Con{Op.Op.move{+m}, +rest}:
      move.found(Eg.Types.same(Mv.Move.names(m, Op.run(rest, n)), Eg.Engine.types(Op.run(rest, n)), Mv.Move.types(m, Op.run(rest, n))), m, rest, n, {==}, found.ok(rest, n))
    case Con{Op.Op.made{+s, +j}, +rest}:
      %Equal.sym(Nm.Trie<Bk.Def>, Eg.Engine.types(Op.Got.state(Eg.Engine.made(Op.run(rest, n), s, j))), Eg.Engine.types(Op.run(rest, n)), made.types(s, j, Op.run(rest, n))) :
        {Bd.Known.found(Eg.Engine.known(Op.Got.state(Eg.Engine.made(Op.run(rest, n), s, j)))) == Fx.Trie.found(_) : Bool}
      +ih = found.ok(rest, n)
      Hi.made.rest(rt => ds => kn => ws => {Bd.Known.found(kn) == Fx.Trie.found(Eg.Engine.types(Op.run(rest, n))) : Bool}, s, j, Op.run(rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      %Equal.sym(Nm.Trie<Bk.Def>, Eg.Engine.types(Eg.Engine.linked(Eg.Engine.with(Op.run(rest, n), la), pl)), Eg.Engine.types(Op.run(rest, n)), last.types(Op.run(rest, n), pl, la)) :
        {Bd.Known.found(Eg.Engine.known(Eg.Engine.linked(Eg.Engine.with(Op.run(rest, n), la), pl))) == Fx.Trie.found(_) : Bool}
      Hi.last.case(rt => ds => kn => es => us => ws => {Bd.Known.found(kn) == Fx.Trie.found(Eg.Engine.types(Op.run(rest, n))) : Bool}, Op.run(rest, n), pl, la, found.ok(rest, n))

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
def found.fresh(+h: Op.Ops(), +n: Op.Seed, +f: Nat, +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h)) -> {Bd.Known.found(Eg.Engine.known(Op.run(h, n))) == Bd.Known.found(Bd.Known.of(f, ds)) : Bool}:
  +t = Eg.Engine.types(Op.run(h, n))
  +u = Fx.Defs.of(ds)
  %Equal.sym(Nat, Fx.Trie.steps(Bd.Defs.of(ds)), Fx.Trie.steps(u), steps.same(ds)) : {Bd.Known.found(Eg.Engine.known(Op.run(h, n))) == Fx.Book.is_found(_, ds) : Bool}
  Equal.trans(Bool, Bd.Known.found(Eg.Engine.known(Op.run(h, n))), Fx.Trie.found(t), Fx.Trie.found(u), found.ok(h, n), Fg.found.same(t, u, same.all(Fg.Names(t, u), h, n, ds, e)))
