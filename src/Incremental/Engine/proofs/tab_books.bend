# The engine: its defs are those of the final book
# ================================================

import Base
import ../../../Shared/proofs/bools.bend as Bo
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
import ../core.bend as Co
import ../../../Targets/Wasm/Object/impl.bend as Ob2
import ../../../Targets/Wasm/Link/impl.bend as Lk2
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Targets/Wasm/Build/impl.bend as Bui

def Name() -> Data: List<&2, Word(8n)>
def M() -> Data: Maybe<&2, Bk.Def>

# Generic def-map lemmas (shared by Bd.Defs.of and Fx.Defs.of)
# ------------------------------------------------------------

def name.same(d: Bk.Def) -> {Inc.Def.name(d) == Bd.Def.name(d) : Name()}:
  match d:
    case Bk.Def{_, _, _, _}: {==}

def map.remove.con(~val: Bk.Def -> Bk.Def, ~of: List<&2, Bk.Def> -> Nm.Trie<Bk.Def>,
  ~here: @+d: Bk.Def -> @+rs: List<&2, Bk.Def> -> {Nm.Trie.get(Bk.Def, Bd.Def.name(d), of(Con{d, rs})) == Some{val(d)} : M()},
  ~other: @+d: Bk.Def -> @+rs: List<&2, Bk.Def> -> @+k: Name() -> {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool} -> {Nm.Trie.get(Bk.Def, k, of(Con{d, rs})) == Nm.Trie.get(Bk.Def, k, of(rs)) : M()},
  b: Bool, c: Bool, +d: Bk.Def, +ds: List<&2, Bk.Def>, +j: Name(), +k: Name(), +e: {Sd.Name.is_eq(Bd.Def.name(d), j) == b : Bool}, +f: {Sd.Name.is_eq(Bd.Def.name(d), k) == c : Bool}, +n: {Sd.Name.is_eq(j, k) == False{} : Bool},
  ih: {Nm.Trie.get(Bk.Def, k, of(Inc.Book.remove(ds, j))) == Nm.Trie.get(Bk.Def, k, of(ds)) : M()}) ->
  {Nm.Trie.get(Bk.Def, k, of(Inc.Book.remove.if(b, d, Inc.Book.remove(ds, j)))) == Nm.Trie.get(Bk.Def, k, of(Con{d, ds})) : M()}:
  match b c:
    case True{} True{}:
      K.ft({Nm.Trie.get(Bk.Def, k, of(Inc.Book.remove(ds, j))) == Nm.Trie.get(Bk.Def, k, of(Con{d, ds})) : M()}, Equal.trans(Bool, True{}, Sd.Name.is_eq(Bd.Def.name(d), k), False{}, Equal.sym(Bool, Sd.Name.is_eq(Bd.Def.name(d), k), True{}, f),
          (%Equal.sym(Name(), Bd.Def.name(d), j, Np.name.eq(Bd.Def.name(d), j, e)) : {Sd.Name.is_eq(_, k) == False{} : Bool}; n : {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool})))
    case True{} False{}:
      Equal.trans(M(), Nm.Trie.get(Bk.Def, k, of(Inc.Book.remove(ds, j))), Nm.Trie.get(Bk.Def, k, of(ds)), Nm.Trie.get(Bk.Def, k, of(Con{d, ds})), ih,
        Equal.sym(M(), Nm.Trie.get(Bk.Def, k, of(Con{d, ds})), Nm.Trie.get(Bk.Def, k, of(ds)), other(d, ds, k, f)))
    case False{} True{}:
      %Np.name.eq(Bd.Def.name(d), k, f) : {Nm.Trie.get(Bk.Def, _, of(Con{d, Inc.Book.remove(ds, j)})) == Nm.Trie.get(Bk.Def, _, of(Con{d, ds})) : M()}
      Equal.trans(M(), Nm.Trie.get(Bk.Def, Bd.Def.name(d), of(Con{d, Inc.Book.remove(ds, j)})), Some{val(d)}, Nm.Trie.get(Bk.Def, Bd.Def.name(d), of(Con{d, ds})), here(d, Inc.Book.remove(ds, j)),
        Equal.sym(M(), Nm.Trie.get(Bk.Def, Bd.Def.name(d), of(Con{d, ds})), Some{val(d)}, here(d, ds)))
    case False{} False{}:
      Equal.trans(M(), Nm.Trie.get(Bk.Def, k, of(Con{d, Inc.Book.remove(ds, j)})), Nm.Trie.get(Bk.Def, k, of(Inc.Book.remove(ds, j))), Nm.Trie.get(Bk.Def, k, of(Con{d, ds})), other(d, Inc.Book.remove(ds, j), k, f),
        Equal.trans(M(), Nm.Trie.get(Bk.Def, k, of(Inc.Book.remove(ds, j))), Nm.Trie.get(Bk.Def, k, of(ds)), Nm.Trie.get(Bk.Def, k, of(Con{d, ds})), ih,
          Equal.sym(M(), Nm.Trie.get(Bk.Def, k, of(Con{d, ds})), Nm.Trie.get(Bk.Def, k, of(ds)), other(d, ds, k, f))))

def map.remove.other(~val: Bk.Def -> Bk.Def, ~of: List<&2, Bk.Def> -> Nm.Trie<Bk.Def>,
  ~here: @+d: Bk.Def -> @+rs: List<&2, Bk.Def> -> {Nm.Trie.get(Bk.Def, Bd.Def.name(d), of(Con{d, rs})) == Some{val(d)} : M()},
  ~other: @+d: Bk.Def -> @+rs: List<&2, Bk.Def> -> @+k: Name() -> {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool} -> {Nm.Trie.get(Bk.Def, k, of(Con{d, rs})) == Nm.Trie.get(Bk.Def, k, of(rs)) : M()},
  ds: List<&2, Bk.Def>, +j: Name(), +k: Name(), +n: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {Nm.Trie.get(Bk.Def, k, of(Inc.Book.remove(ds, j))) == Nm.Trie.get(Bk.Def, k, of(ds)) : M()}:
  match ds:
    case Nil{}: {==}
    case Con{+d, +rest}:
      %Equal.sym(Name(), Inc.Def.name(d), Bd.Def.name(d), name.same(d)) : {Nm.Trie.get(Bk.Def, k, of(Inc.Book.remove.if(Sd.Name.is_eq(_, j), d, Inc.Book.remove(rest, j)))) == Nm.Trie.get(Bk.Def, k, of(Con{d, rest})) : M()}
      map.remove.con(~val, ~of, ~here, ~other, Sd.Name.is_eq(Bd.Def.name(d), j), Sd.Name.is_eq(Bd.Def.name(d), k), d, rest, j, k, {==}, {==}, n, map.remove.other(~val, ~of, ~here, ~other, rest, j, k, n))

def map.remove.here.if(~of: List<&2, Bk.Def> -> Nm.Trie<Bk.Def>,
  ~other: @+d: Bk.Def -> @+rs: List<&2, Bk.Def> -> @+k: Name() -> {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool} -> {Nm.Trie.get(Bk.Def, k, of(Con{d, rs})) == Nm.Trie.get(Bk.Def, k, of(rs)) : M()},
  b: Bool, +d: Bk.Def, +ds: List<&2, Bk.Def>, +j: Name(), +e: {Sd.Name.is_eq(Bd.Def.name(d), j) == b : Bool}, ih: {Nm.Trie.get(Bk.Def, j, of(Inc.Book.remove(ds, j))) == None{} : M()}) ->
  {Nm.Trie.get(Bk.Def, j, of(Inc.Book.remove.if(b, d, Inc.Book.remove(ds, j)))) == None{} : M()}:
  match b:
    case True{}: ih
    case False{}: Equal.trans(M(), Nm.Trie.get(Bk.Def, j, of(Con{d, Inc.Book.remove(ds, j)})), Nm.Trie.get(Bk.Def, j, of(Inc.Book.remove(ds, j))), None{}, other(d, Inc.Book.remove(ds, j), j, e), ih)

def map.remove.here(~of: List<&2, Bk.Def> -> Nm.Trie<Bk.Def>,
  ~nil: @+k: Name() -> {Nm.Trie.get(Bk.Def, k, of(Nil{})) == None{} : M()},
  ~other: @+d: Bk.Def -> @+rs: List<&2, Bk.Def> -> @+k: Name() -> {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool} -> {Nm.Trie.get(Bk.Def, k, of(Con{d, rs})) == Nm.Trie.get(Bk.Def, k, of(rs)) : M()},
  ds: List<&2, Bk.Def>, +j: Name()) -> {Nm.Trie.get(Bk.Def, j, of(Inc.Book.remove(ds, j))) == None{} : M()}:
  match ds:
    case Nil{}: nil(j)
    case Con{+d, +rest}:
      %Equal.sym(Name(), Inc.Def.name(d), Bd.Def.name(d), name.same(d)) : {Nm.Trie.get(Bk.Def, j, of(Inc.Book.remove.if(Sd.Name.is_eq(_, j), d, Inc.Book.remove(rest, j)))) == None{} : M()}
      map.remove.here.if(~of, ~other, Sd.Name.is_eq(Bd.Def.name(d), j), d, rest, j, {==}, map.remove.here(~of, ~nil, ~other, rest, j))

def map.upsert.if(~val: Bk.Def -> Bk.Def, ~of: List<&2, Bk.Def> -> Nm.Trie<Bk.Def>,
  ~here: @+d: Bk.Def -> @+rs: List<&2, Bk.Def> -> {Nm.Trie.get(Bk.Def, Bd.Def.name(d), of(Con{d, rs})) == Some{val(d)} : M()},
  ~other: @+d: Bk.Def -> @+rs: List<&2, Bk.Def> -> @+k: Name() -> {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool} -> {Nm.Trie.get(Bk.Def, k, of(Con{d, rs})) == Nm.Trie.get(Bk.Def, k, of(rs)) : M()},
  b: Bool, +d: Bk.Def, +t: Nm.Trie<Bk.Def>, +ds: List<&2, Bk.Def>, +k: Name(), +e: {Sd.Name.is_eq(Bd.Def.name(d), k) == b : Bool}, h: {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, of(ds)) : M()}) ->
  {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{val(d)}, t)) == Nm.Trie.get(Bk.Def, k, of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})) : M()}:
  match b:
    case True{}:
      %Np.name.eq(Bd.Def.name(d), k, e) : {Nm.Trie.get(Bk.Def, _, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{val(d)}, t)) == Nm.Trie.get(Bk.Def, _, of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})) : M()}
      Equal.trans(M(), Nm.Trie.get(Bk.Def, Bd.Def.name(d), Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{val(d)}, t)), Some{val(d)}, Nm.Trie.get(Bk.Def, Bd.Def.name(d), of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})),
        Np.get.same(Bk.Def, Bd.Def.name(d), Some{val(d)}, t),
        Equal.sym(M(), Nm.Trie.get(Bk.Def, Bd.Def.name(d), of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), Some{val(d)}, here(d, Inc.Book.remove(ds, Bd.Def.name(d)))))
    case False{}:
      Equal.trans(M(), Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{val(d)}, t)), Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})),
        Np.get.other(Bk.Def, k, Bd.Def.name(d), Some{val(d)}, t, Np.name.sym(Bd.Def.name(d), k, e)),
        Equal.trans(M(), Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, of(ds)), Nm.Trie.get(Bk.Def, k, of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), h,
          Equal.sym(M(), Nm.Trie.get(Bk.Def, k, of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), Nm.Trie.get(Bk.Def, k, of(ds)),
            Equal.trans(M(), Nm.Trie.get(Bk.Def, k, of(Con{d, Inc.Book.remove(ds, Bd.Def.name(d))})), Nm.Trie.get(Bk.Def, k, of(Inc.Book.remove(ds, Bd.Def.name(d)))), Nm.Trie.get(Bk.Def, k, of(ds)),
              other(d, Inc.Book.remove(ds, Bd.Def.name(d)), k, e), map.remove.other(~val, ~of, ~here, ~other, ds, Bd.Def.name(d), k, e)))))

def map.remove.if(~val: Bk.Def -> Bk.Def, ~of: List<&2, Bk.Def> -> Nm.Trie<Bk.Def>,
  ~nil: @+k: Name() -> {Nm.Trie.get(Bk.Def, k, of(Nil{})) == None{} : M()},
  ~here: @+d: Bk.Def -> @+rs: List<&2, Bk.Def> -> {Nm.Trie.get(Bk.Def, Bd.Def.name(d), of(Con{d, rs})) == Some{val(d)} : M()},
  ~other: @+d: Bk.Def -> @+rs: List<&2, Bk.Def> -> @+k: Name() -> {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool} -> {Nm.Trie.get(Bk.Def, k, of(Con{d, rs})) == Nm.Trie.get(Bk.Def, k, of(rs)) : M()},
  b: Bool, +j: Name(), +t: Nm.Trie<Bk.Def>, +ds: List<&2, Bk.Def>, +k: Name(), +e: {Sd.Name.is_eq(j, k) == b : Bool}, h: {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, of(ds)) : M()}) ->
  {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, None{}, t)) == Nm.Trie.get(Bk.Def, k, of(Inc.Book.remove(ds, j))) : M()}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Nm.Trie.get(Bk.Def, _, Nm.Trie.set(Bk.Def, j, None{}, t)) == Nm.Trie.get(Bk.Def, _, of(Inc.Book.remove(ds, j))) : M()}
      Equal.trans(M(), Nm.Trie.get(Bk.Def, j, Nm.Trie.set(Bk.Def, j, None{}, t)), None{}, Nm.Trie.get(Bk.Def, j, of(Inc.Book.remove(ds, j))), Np.get.same(Bk.Def, j, None{}, t),
        Equal.sym(M(), Nm.Trie.get(Bk.Def, j, of(Inc.Book.remove(ds, j))), None{}, map.remove.here(~of, ~nil, ~other, ds, j)))
    case False{}:
      Equal.trans(M(), Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, None{}, t)), Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, of(Inc.Book.remove(ds, j))), Np.get.other(Bk.Def, k, j, None{}, t, Np.name.sym(j, k, e)),
        Equal.trans(M(), Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, of(ds)), Nm.Trie.get(Bk.Def, k, of(Inc.Book.remove(ds, j))), h,
          Equal.sym(M(), Nm.Trie.get(Bk.Def, k, of(Inc.Book.remove(ds, j))), Nm.Trie.get(Bk.Def, k, of(ds)), map.remove.other(~val, ~of, ~here, ~other, ds, j, k, e))))

def got.val(~val: Bk.Def -> Bk.Def, d: Maybe<Bk.Def>) -> M():
  match d:
    case Some{d0}: Some{val(d0)}
    case None{}: None{}

def map.got.if(~val: Bk.Def -> Bk.Def, ~of: List<&2, Bk.Def> -> Nm.Trie<Bk.Def>,
  ~here: @+d: Bk.Def -> @+rs: List<&2, Bk.Def> -> {Nm.Trie.get(Bk.Def, Bd.Def.name(d), of(Con{d, rs})) == Some{val(d)} : M()},
  ~other: @+d: Bk.Def -> @+rs: List<&2, Bk.Def> -> @+k: Name() -> {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool} -> {Nm.Trie.get(Bk.Def, k, of(Con{d, rs})) == Nm.Trie.get(Bk.Def, k, of(rs)) : M()},
  b: Bool, +d: Bk.Def, +rest: List<&2, Bk.Def>, +k: Name(), +e: {Sd.Name.is_eq(Bd.Def.name(d), k) == b : Bool}, ih: {Nm.Trie.get(Bk.Def, k, of(rest)) == got.val(~val, El.Book.get(rest, k)) : M()}) ->
  {Nm.Trie.get(Bk.Def, k, of(Con{d, rest})) == got.val(~val, El.Book.get.if(b, d, El.Book.get(rest, k))) : M()}:
  match b:
    case True{}:
      %Np.name.eq(Bd.Def.name(d), k, e) : {Nm.Trie.get(Bk.Def, _, of(Con{d, rest})) == Some{val(d)} : M()}
      here(d, rest)
    case False{}:
      Equal.trans(M(), Nm.Trie.get(Bk.Def, k, of(Con{d, rest})), Nm.Trie.get(Bk.Def, k, of(rest)), got.val(~val, El.Book.get(rest, k)), other(d, rest, k, e), ih)

def map.got.ok(~val: Bk.Def -> Bk.Def, ~of: List<&2, Bk.Def> -> Nm.Trie<Bk.Def>,
  ~nil: @+k: Name() -> {Nm.Trie.get(Bk.Def, k, of(Nil{})) == None{} : M()},
  ~here: @+d: Bk.Def -> @+rs: List<&2, Bk.Def> -> {Nm.Trie.get(Bk.Def, Bd.Def.name(d), of(Con{d, rs})) == Some{val(d)} : M()},
  ~other: @+d: Bk.Def -> @+rs: List<&2, Bk.Def> -> @+k: Name() -> {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool} -> {Nm.Trie.get(Bk.Def, k, of(Con{d, rs})) == Nm.Trie.get(Bk.Def, k, of(rs)) : M()},
  ds: List<&2, Bk.Def>, +k: Name()) -> {Nm.Trie.get(Bk.Def, k, of(ds)) == got.val(~val, El.Book.get(ds, k)) : M()}:
  match ds:
    case Nil{}: nil(k)
    case Con{Bk.Def{+j, +t, +v, +o}, +rest}:
      map.got.if(~val, ~of, ~here, ~other, Sd.Name.is_eq(j, k), Bk.Def{j, t, v, o}, rest, k, {==}, map.got.ok(~val, ~of, ~nil, ~here, ~other, rest, k))

def none.after(ds: List<&2, Bk.Def>, +ks: List<&2, Name()>, +k: Name(), o: St.Out(Sp.Book.names(ds, ks), k)) -> St.Out(ks, k):
  match ds:
    case Nil{}: o
    case Con{Bk.Def{+j, _, _, _}, +rest}: none.after(rest, ks, k, Bo.or.f.r(Sd.Name.is_eq(j, k), Co.Names.has(Sp.Book.names(rest, ks), k), o))

def map.none.get(~of: List<&2, Bk.Def> -> Nm.Trie<Bk.Def>,
  ~nil: @+k: Name() -> {Nm.Trie.get(Bk.Def, k, of(Nil{})) == None{} : M()},
  ~other: @+d: Bk.Def -> @+rs: List<&2, Bk.Def> -> @+k: Name() -> {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool} -> {Nm.Trie.get(Bk.Def, k, of(Con{d, rs})) == Nm.Trie.get(Bk.Def, k, of(rs)) : M()},
  ds: List<&2, Bk.Def>, +ks: List<&2, Name()>, +k: Name(), +o: St.Out(Sp.Book.names(ds, ks), k)) -> {Nm.Trie.get(Bk.Def, k, of(ds)) == None{} : M()}:
  match ds:
    case Nil{}: nil(k)
    case Con{Bk.Def{+j, +t, +v, +b}, +rest}:
      Equal.trans(M(), Nm.Trie.get(Bk.Def, k, of(Con{Bk.Def{j, t, v, b}, rest})), Nm.Trie.get(Bk.Def, k, of(rest)), None{},
        other(Bk.Def{j, t, v, b}, rest, k, Bo.or.f.l(Sd.Name.is_eq(j, k), Co.Names.has(Sp.Book.names(rest, ks), k), o)),
        map.none.get(~of, ~nil, ~other, rest, ks, k, Bo.or.f.r(Sd.Name.is_eq(j, k), Co.Names.has(Sp.Book.names(rest, ks), k), o)))

def agree.if(b: Bool, +j: Name(), +rest: List<&2, Name()>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +k: Name(), e: {Sd.Name.is_eq(j, k) == b : Bool}, i: {Bool.or(b, Co.Names.has(rest, k)) == True{} : Bool}, a: Sp.Books.agree(Con{j, rest}, ds, es),
  next: St.In(rest, k) -> Sp.Books.agree(rest, ds, es) -> {El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}) -> {El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}:
  match b:
    case True{}:
      (x, _) = a
      %Np.name.eq(j, k, e) : {El.Book.get(ds, _) == El.Book.get(es, _) : Maybe<Bk.Def>}
      x
    case False{}:
      (_, y) = a
      next(i, y)

def agree.at(ks: List<&2, Name()>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +k: Name(), i: St.In(ks, k), a: Sp.Books.agree(ks, ds, es)) -> {El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}:
  match ks:
    case Nil{}: K.ff({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, i)
    case Con{+j, +rest}: agree.if(Sd.Name.is_eq(j, k), j, rest, ds, es, k, {==}, i, a, x => y => agree.at(rest, ds, es, k, x, y))

def map.same.if(~val: Bk.Def -> Bk.Def, ~of: List<&2, Bk.Def> -> Nm.Trie<Bk.Def>,
  ~nil: @+k: Name() -> {Nm.Trie.get(Bk.Def, k, of(Nil{})) == None{} : M()},
  ~here: @+d: Bk.Def -> @+rs: List<&2, Bk.Def> -> {Nm.Trie.get(Bk.Def, Bd.Def.name(d), of(Con{d, rs})) == Some{val(d)} : M()},
  ~other: @+d: Bk.Def -> @+rs: List<&2, Bk.Def> -> @+k: Name() -> {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool} -> {Nm.Trie.get(Bk.Def, k, of(Con{d, rs})) == Nm.Trie.get(Bk.Def, k, of(rs)) : M()},
  b: Bool, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +k: Name(), +e: {Co.Names.has(Sp.Book.names(ds, Sp.Book.names(es, Nil{})), k) == b : Bool}, a: Sp.Books.same(ds, es)) -> {Nm.Trie.get(Bk.Def, k, of(ds)) == Nm.Trie.get(Bk.Def, k, of(es)) : M()}:
  match b:
    case True{}:
      %Equal.sym(M(), Nm.Trie.get(Bk.Def, k, of(ds)), got.val(~val, El.Book.get(ds, k)), map.got.ok(~val, ~of, ~nil, ~here, ~other, ds, k)) : {_ == Nm.Trie.get(Bk.Def, k, of(es)) : M()}
      %Equal.sym(M(), Nm.Trie.get(Bk.Def, k, of(es)), got.val(~val, El.Book.get(es, k)), map.got.ok(~val, ~of, ~nil, ~here, ~other, es, k)) : {got.val(~val, El.Book.get(ds, k)) == _ : M()}
      Equal.cong(Maybe<Bk.Def>, M(), d => got.val(~val, d), El.Book.get(ds, k), El.Book.get(es, k), agree.at(Sp.Book.names(ds, Sp.Book.names(es, Nil{})), ds, es, k, e, a))
    case False{}:
      Equal.trans(M(), Nm.Trie.get(Bk.Def, k, of(ds)), None{}, Nm.Trie.get(Bk.Def, k, of(es)), map.none.get(~of, ~nil, ~other, ds, Sp.Book.names(es, Nil{}), k, e),
        Equal.sym(M(), Nm.Trie.get(Bk.Def, k, of(es)), None{}, map.none.get(~of, ~nil, ~other, es, Nil{}, k, none.after(ds, Sp.Book.names(es, Nil{}), k, e))))

def map.same.get(~val: Bk.Def -> Bk.Def, ~of: List<&2, Bk.Def> -> Nm.Trie<Bk.Def>,
  ~nil: @+k: Name() -> {Nm.Trie.get(Bk.Def, k, of(Nil{})) == None{} : M()},
  ~here: @+d: Bk.Def -> @+rs: List<&2, Bk.Def> -> {Nm.Trie.get(Bk.Def, Bd.Def.name(d), of(Con{d, rs})) == Some{val(d)} : M()},
  ~other: @+d: Bk.Def -> @+rs: List<&2, Bk.Def> -> @+k: Name() -> {Sd.Name.is_eq(Bd.Def.name(d), k) == False{} : Bool} -> {Nm.Trie.get(Bk.Def, k, of(Con{d, rs})) == Nm.Trie.get(Bk.Def, k, of(rs)) : M()},
  +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +k: Name(), a: Sp.Books.same(ds, es)) -> {Nm.Trie.get(Bk.Def, k, of(ds)) == Nm.Trie.get(Bk.Def, k, of(es)) : M()}:
  map.same.if(~val, ~of, ~nil, ~here, ~other, Co.Names.has(Sp.Book.names(ds, Sp.Book.names(es, Nil{})), k), ds, es, k, {==}, a)

# Core defs map (Bd.Defs.of / Eg.Defs.edit)
# -----------------------------------------

def edits.same(es: List<&2, Inc.DefDelta>, +t: Nm.Trie<Bk.Def>, +ds: List<&2, Bk.Def>, +k: Name(), h: {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) : M()}) ->
  {Nm.Trie.get(Bk.Def, k, Co.Defs.edit(es, t)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.apply_deltas.go(es, ds))) : M()}:
  match es:
    case Nil{}: h
    case Con{Inc.DefDelta.upsert{+d}, +rest}:
      edits.same(rest, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t), Inc.Book.upsert(ds, d), k, (%Equal.sym(Name(), Inc.Def.name(d), Bd.Def.name(d), name.same(d)) : {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Con{d, Inc.Book.remove(ds, _)})) : M()};
          map.upsert.if(~Bd.Def.core, ~Bd.Defs.of, ~Tb.def.here, ~Tb.def.rest, Sd.Name.is_eq(Bd.Def.name(d), k), d, t, ds, k, {==}, h) : {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d), Some{Bd.Def.core(d)}, t)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Inc.Book.upsert(ds, d))) : M()}))
    case Con{Inc.DefDelta.remove{+j}, +rest}:
      edits.same(rest, Nm.Trie.set(Bk.Def, j, None{}, t), Inc.Book.remove(ds, j), k, map.remove.if(~Bd.Def.core, ~Bd.Defs.of, ~(+k0 => {==}), ~Tb.def.here, ~Tb.def.rest, Sd.Name.is_eq(j, k), j, t, ds, k, {==}, h))

# FACT: the engine has the defs of this book
def book.ok(h: Op.Ops(Ob2.Obj, Lk2.Linked), +n: Op.Seed<Ob2.Obj>, +k: Name()) -> {Ag.Def.at(Ob2.Obj, Ob2.Obj, Lk2.Linked, Op.run(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk2.Linked, ~Ob2.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, h, n), k) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Op.book(Ob2.Obj, Lk2.Linked, h))) : M()}:
  match h:
    case Nil{}: {==}
    case Con{Op.Op.move{Mv.Move.load{+ds}}, +rest}: {==}
    case Con{Op.Op.move{Mv.Move.edit{+es}}, +rest}: edits.same(es, Eg.Engine.defs(Op.run(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk2.Linked, ~Ob2.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, rest, n)), Op.book(Ob2.Obj, Lk2.Linked, rest), k, book.ok(rest, n, k))
    case Con{Op.Op.made{+s, +j}, +rest}:
      Hi.made.rest(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk2.Linked, ~Ob2.Obj.of, ~Bui.Obj.homes, rt => ds => kn => ws => {Nm.Trie.get(Bk.Def, k, ds) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Op.book(Ob2.Obj, Lk2.Linked, rest))) : M()}, s, j, Op.run(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk2.Linked, ~Ob2.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, rest, n), book.ok(rest, n, k))
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(Ob2.Obj, Ob2.Obj, Lk2.Linked, rt => ds => kn => es => us => ws => {Nm.Trie.get(Bk.Def, k, ds) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Op.book(Ob2.Obj, Lk2.Linked, rest))) : M()}, Op.run(~Tune.limits(), ~Ob2.Obj, ~Ob2.Obj, ~Lk2.Linked, ~Ob2.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, rest, n), pl, la, book.ok(rest, n, k))

def got.core(d: Maybe<Bk.Def>) -> M(): got.val(~Bd.Def.core, d)

# Build's map has the first def of each name, as Eval's
def got.ok(+ds: List<&2, Bk.Def>, +k: Name()) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == got.core(El.Book.get(ds, k)) : M()}:
  map.got.ok(~Bd.Def.core, ~Bd.Defs.of, ~(+k0 => {==}), ~Tb.def.here, ~Tb.def.rest, ds, k)

# FACT: books with the same defs give Build the same map, name by name
def same.get(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +k: Name(), a: Sp.Books.same(ds, es)) -> {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(es)) : M()}:
  map.same.get(~Bd.Def.core, ~Bd.Defs.of, ~(+k0 => {==}), ~Tb.def.here, ~Tb.def.rest, ds, es, k, a)
