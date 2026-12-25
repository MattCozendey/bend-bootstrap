import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../../Solver/spec.bend as D
import ../impl.bend as Th
import ../live.bend as Lv
import ./part_book.bend as Pb

# A part, as long as the book
# ===========================
#
# D.Defs.keep(ds, ks) has other indexes than ds. filled(ds, ks) gives the same def for each name, and its defs
# are as far from the end as in ds: the outside defs before the first kept def F go, and each later one gives
# its place to one more F.

def put(h: Bool, d: Bk.Def, F: Bk.Def) -> Bk.Def:
  match h:
    case True{}:
      d
    case False{}:
      F

def fill(ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, +F: Bk.Def) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      Con{put(Th.Names.has(ks, k), Bk.Def{k, T, v, o}, F), fill(rest, ks, F)}

def filled.if(h: Bool, a: List<&2, Bk.Def>, b: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match h:
    case True{}:
      a
    case False{}:
      b

def filled(ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      filled.if(Th.Names.has(ks, k), Con{Bk.Def{k, T, v, o}, fill(rest, ks, Bk.Def{k, T, v, o})}, filled(rest, ks))

# the index j of ds, in filled(ds, ks)
def shift.if(h: Bool, +j: Nat, p: Nat) -> Nat:
  match h:
    case True{}:
      j
    case False{}:
      p

def shift(ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, j: Nat) -> Nat:
  match ds j:
    case Nil{} j:
      j
    case Con{_, _} 0n:
      0n
    case Con{Bk.Def{k, _, _, _}, rest} 1n++i:
      shift.if(Th.Names.has(ks, k), 1n+i, shift(rest, ks, i))

# The def of a name
# -----------------

def get_put(h: Bool, +n: Pb.Name(), +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +f: Pb.Name(), +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, +hf: {Sd.Name.is_eq(f, k) == False{} : Bool}, -x: List<&2, Bk.Def>, -y: List<&2, Bk.Def>,
  ih: {Ev.Book.get(x, k) == Ev.Book.get(y, k) : Maybe<Bk.Def>})
  -> {Ev.Book.get(Con{put(h, Bk.Def{n, T, v, o}, Bk.Def{f, T0, v0, o0}), x}, k) == Ev.Book.get(D.Defs.keep.if(h, Bk.Def{n, T, v, o}, y), k) : Maybe<Bk.Def>}:
  match h:
    case True{}:
      %ih : {Ev.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(x, k)) == Ev.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, _) : Maybe<Bk.Def>}
      {==}
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(f, k), False{}, hf) : {Ev.Book.get.if(_, Bk.Def{f, T0, v0, o0}, Ev.Book.get(x, k)) == Ev.Book.get(y, k) : Maybe<Bk.Def>}
      ih

def get_fill(ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, +f: Pb.Name(), +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, +k: Pb.Name(), +hf: {Sd.Name.is_eq(f, k) == False{} : Bool})
  -> {Ev.Book.get(fill(ds, ks, Bk.Def{f, T0, v0, o0}), k) == Ev.Book.get(D.Defs.keep(ds, ks), k) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      get_put(Th.Names.has(ks, n), n, k, T, v, o, f, T0, v0, o0, hf, fill(rest, ks, Bk.Def{f, T0, v0, o0}), D.Defs.keep(rest, ks), get_fill(rest, ks, f, T0, v0, o0, k, hf))

def get_first(b: Bool, +rest: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, +f: Pb.Name(), +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, +k: Pb.Name(), eb: {Sd.Name.is_eq(f, k) == b : Bool})
  -> {Ev.Book.get.if(b, Bk.Def{f, T0, v0, o0}, Ev.Book.get(fill(rest, ks, Bk.Def{f, T0, v0, o0}), k)) == Ev.Book.get.if(b, Bk.Def{f, T0, v0, o0}, Ev.Book.get(D.Defs.keep(rest, ks), k)) : Maybe<Bk.Def>}:
  match b:
    case True{}:
      {==}
    case False{}:
      get_fill(rest, ks, f, T0, v0, o0, k, eb)

def get_if(h: Bool, +rest: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, +f: Pb.Name(), +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, +k: Pb.Name(), ih: {Ev.Book.get(filled(rest, ks), k) == Ev.Book.get(D.Defs.keep(rest, ks), k) : Maybe<Bk.Def>})
  -> {Ev.Book.get(filled.if(h, Con{Bk.Def{f, T0, v0, o0}, fill(rest, ks, Bk.Def{f, T0, v0, o0})}, filled(rest, ks)), k) == Ev.Book.get(D.Defs.keep.if(h, Bk.Def{f, T0, v0, o0}, D.Defs.keep(rest, ks)), k) : Maybe<Bk.Def>}:
  match h:
    case True{}:
      get_first(Sd.Name.is_eq(f, k), rest, ks, f, T0, v0, o0, k, {==})
    case False{}:
      ih

# each name has the def that it has in the part
def get_filled(ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, +k: Pb.Name()) -> {Ev.Book.get(filled(ds, ks), k) == Ev.Book.get(D.Defs.keep(ds, ks), k) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      get_if(Th.Names.has(ks, n), rest, ks, n, T, v, o, k, get_filled(rest, ks, k))

# Its index
# ---------

def index_put(h: Bool, -ks: List<&2, Pb.Name()>, +n: Pb.Name(), +k: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +f: Pb.Name(), -T0: Bk.Term, -v0: Bk.Term, -o0: Bool, +eh: {Th.Names.has(ks, n) == h : Bool}, +hk: {Th.Names.has(ks, k) == True{} : Bool},
  +hf: {Sd.Name.is_eq(f, k) == False{} : Bool}, -x: List<&2, Bk.Def>, +rest: List<&2, Bk.Def>, ih: {Lv.Book.index(x, k) == Lv.Book.index(rest, k) : Maybe<&2, Nat>})
  -> {Lv.Book.index(Con{put(h, Bk.Def{n, T, v, o}, Bk.Def{f, T0, v0, o0}), x}, k) == Lv.Book.index.if(Sd.Name.is_eq(n, k), Lv.Book.index(rest, k)) : Maybe<&2, Nat>}:
  match h:
    case True{}:
      %ih : {Lv.Book.index.if(Sd.Name.is_eq(n, k), Lv.Book.index(x, k)) == Lv.Book.index.if(Sd.Name.is_eq(n, k), _) : Maybe<&2, Nat>}
      {==}
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(f, k), False{}, hf) : {Lv.Book.index.if(_, Lv.Book.index(x, k)) == Lv.Book.index.if(Sd.Name.is_eq(n, k), Lv.Book.index(rest, k)) : Maybe<&2, Nat>}
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, Pb.name_ne(ks, n, k, eh, hk)) : {Lv.Book.index.if(False{}, Lv.Book.index(x, k)) == Lv.Book.index.if(_, Lv.Book.index(rest, k)) : Maybe<&2, Nat>}
      %ih : {Lv.Book.index.if(False{}, Lv.Book.index(x, k)) == Lv.Book.index.if(False{}, _) : Maybe<&2, Nat>}
      {==}

def index_fill(ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, +f: Pb.Name(), +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, +k: Pb.Name(), +hf: {Sd.Name.is_eq(f, k) == False{} : Bool}, +hk: {Th.Names.has(ks, k) == True{} : Bool})
  -> {Lv.Book.index(fill(ds, ks, Bk.Def{f, T0, v0, o0}), k) == Lv.Book.index(ds, k) : Maybe<&2, Nat>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      index_put(Th.Names.has(ks, n), ks, n, k, T, v, o, f, T0, v0, o0, {==}, hk, hf, fill(rest, ks, Bk.Def{f, T0, v0, o0}), rest, index_fill(rest, ks, f, T0, v0, o0, k, hf, hk))

def index_first(b: Bool, +rest: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, +f: Pb.Name(), +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, +k: Pb.Name(), +hk: {Th.Names.has(ks, k) == True{} : Bool}, eb: {Sd.Name.is_eq(f, k) == b : Bool})
  -> {Lv.Book.index.if(b, Lv.Book.index(fill(rest, ks, Bk.Def{f, T0, v0, o0}), k)) == Lv.Book.index.if(b, Lv.Book.index(rest, k)) : Maybe<&2, Nat>}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, z => Lv.Book.index.if(False{}, z), Lv.Book.index(fill(rest, ks, Bk.Def{f, T0, v0, o0}), k), Lv.Book.index(rest, k), index_fill(rest, ks, f, T0, v0, o0, k, eb, hk))

def Maybe.pred(m: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match m:
    case Some{1n+i}:
      Some{i}
    case _:
      None{}

def some_not(-P: Type, m: Maybe<&2, Nat>, e: {Lv.Book.index.if(False{}, m) == Some{0n} : Maybe<&2, Nat>}) -> P:
  match m:
    case None{}:
      K.ff(P, Equal.cong(Maybe<&2, Nat>, Bool, z => Maybe.is_some(&2, Nat, z), None{}, Some{0n}, e))
    case Some{+i}:
      K.zero.succ(P, i, Equal.sym(Nat, 1n+i, 0n, K.some.inj(Nat, 1n+i, 0n, e)))

def pred_if(m: Maybe<&2, Nat>) -> {Maybe.pred(Lv.Book.index.if(False{}, m)) == m : Maybe<&2, Nat>}:
  match m:
    case None{}:
      {==}
    case Some{i}:
      {==}

def index_skip(+m: Maybe<&2, Nat>, +i: Nat, e: {Lv.Book.index.if(False{}, m) == Some{1n+i} : Maybe<&2, Nat>}) -> {m == Some{i} : Maybe<&2, Nat>}:
  Equal.trans(Maybe<&2, Nat>, m, Maybe.pred(Lv.Book.index.if(False{}, m)), Some{i}, Equal.sym(Maybe<&2, Nat>, Maybe.pred(Lv.Book.index.if(False{}, m)), m, pred_if(m)),
    Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, z => Maybe.pred(z), Lv.Book.index.if(False{}, m), Some{1n+i}, e))

def index_zero(h: Bool, -ks: List<&2, Pb.Name()>, +rest: List<&2, Bk.Def>, +f: Pb.Name(), +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, +k: Pb.Name(), +js: List<&2, Pb.Name()>, ej: {js == ks : List<&2, Pb.Name()>}, +eh: {Th.Names.has(js, f) == h : Bool}, +hk: {Th.Names.has(js, k) == True{} : Bool},
  e: {Lv.Book.index.if(Sd.Name.is_eq(f, k), Lv.Book.index(rest, k)) == Some{0n} : Maybe<&2, Nat>})
  -> {Lv.Book.index(filled.if(h, Con{Bk.Def{f, T0, v0, o0}, fill(rest, js, Bk.Def{f, T0, v0, o0})}, filled(rest, js)), k) == Some{0n} : Maybe<&2, Nat>}:
  match h:
    case True{}:
      Equal.trans(Maybe<&2, Nat>, Lv.Book.index.if(Sd.Name.is_eq(f, k), Lv.Book.index(fill(rest, js, Bk.Def{f, T0, v0, o0}), k)), Lv.Book.index.if(Sd.Name.is_eq(f, k), Lv.Book.index(rest, k)), Some{0n},
        index_first(Sd.Name.is_eq(f, k), rest, js, f, T0, v0, o0, k, hk, {==}), e)
    case False{}:
      some_not({Lv.Book.index(filled(rest, js), k) == Some{0n} : Maybe<&2, Nat>}, Lv.Book.index(rest, k),
        (%Pb.name_ne(js, f, k, eh, hk) : {Lv.Book.index.if(_, Lv.Book.index(rest, k)) == Some{0n} : Maybe<&2, Nat>}; e))

def index_next(h: Bool, +ks: List<&2, Pb.Name()>, +rest: List<&2, Bk.Def>, +f: Pb.Name(), +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, +k: Pb.Name(), +i: Nat, +eh: {Th.Names.has(ks, f) == h : Bool}, +hk: {Th.Names.has(ks, k) == True{} : Bool},
  later: @e: {Lv.Book.index(rest, k) == Some{i} : Maybe<&2, Nat>} -> {Lv.Book.index(filled(rest, ks), k) == Some{shift(rest, ks, i)} : Maybe<&2, Nat>},
  e: {Lv.Book.index.if(Sd.Name.is_eq(f, k), Lv.Book.index(rest, k)) == Some{1n+i} : Maybe<&2, Nat>})
  -> {Lv.Book.index(filled.if(h, Con{Bk.Def{f, T0, v0, o0}, fill(rest, ks, Bk.Def{f, T0, v0, o0})}, filled(rest, ks)), k) == Some{shift.if(h, 1n+i, shift(rest, ks, i))} : Maybe<&2, Nat>}:
  match h:
    case True{}:
      Equal.trans(Maybe<&2, Nat>, Lv.Book.index.if(Sd.Name.is_eq(f, k), Lv.Book.index(fill(rest, ks, Bk.Def{f, T0, v0, o0}), k)), Lv.Book.index.if(Sd.Name.is_eq(f, k), Lv.Book.index(rest, k)), Some{1n+i},
        index_first(Sd.Name.is_eq(f, k), rest, ks, f, T0, v0, o0, k, hk, {==}), e)
    case False{}:
      later(index_skip(Lv.Book.index(rest, k), i, (%Pb.name_ne(ks, f, k, eh, hk) : {Lv.Book.index.if(_, Lv.Book.index(rest, k)) == Some{1n+i} : Maybe<&2, Nat>}; e)))

# the first def of a name of the part
def index_filled(ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, j: Nat, +k: Pb.Name(), +hk: {Th.Names.has(ks, k) == True{} : Bool}, e: {Lv.Book.index(ds, k) == Some{j} : Maybe<&2, Nat>})
  -> {Lv.Book.index(filled(ds, ks), k) == Some{shift(ds, ks, j)} : Maybe<&2, Nat>}:
  match ds j:
    case Nil{} j:
      e
    case Con{Bk.Def{+n, +T, +v, +o}, +rest} 0n:
      index_zero(Th.Names.has(ks, n), ks, rest, n, T, v, o, k, ks, {==}, {==}, hk, e)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest} 1n++i:
      index_next(Th.Names.has(ks, n), ks, rest, n, T, v, o, k, i, {==}, hk, e2 => index_filled(rest, ks, i, k, hk, e2), e)

# The def at an index
# -------------------

def Got.name(m: Maybe<&2, Bk.Def>) -> Pb.Name():
  match m:
    case None{}:
      Nil{}
    case Some{Bk.Def{k, _, _, _}}:
      k

# the def at the index is one of the part
def not_out(-P: Type, -ks: List<&2, Pb.Name()>, -n: Pb.Name(), -T0: Bk.Term, -v0: Bk.Term, -o0: Bool, -k: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, eh: {Th.Names.has(ks, n) == False{} : Bool}, hk: {Th.Names.has(ks, k) == True{} : Bool},
  e: {Some{Bk.Def{n, T0, v0, o0}} == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}) -> P:
  K.ff(P, Equal.trans(Bool, False{}, Th.Names.has(ks, n), True{}, Equal.sym(Bool, Th.Names.has(ks, n), False{}, eh),
    (%Equal.sym(Pb.Name(), n, k, Equal.cong(Maybe<&2, Bk.Def>, Pb.Name(), z => Got.name(z), Some{Bk.Def{n, T0, v0, o0}}, Some{Bk.Def{k, T, v, o}}, e)) : {Th.Names.has(ks, _) == True{} : Bool}; hk)))

def at_put(h: Bool, -ks: List<&2, Pb.Name()>, -n: Pb.Name(), -T0: Bk.Term, -v0: Bk.Term, -o0: Bool, -F: Bk.Def, -k: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, eh: {Th.Names.has(ks, n) == h : Bool}, hk: {Th.Names.has(ks, k) == True{} : Bool},
  e: {Some{Bk.Def{n, T0, v0, o0}} == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}) -> {Some{put(h, Bk.Def{n, T0, v0, o0}, F)} == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}:
  match h:
    case True{}:
      e
    case False{}:
      not_out({Some{F} == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, ks, n, T0, v0, o0, k, T, v, o, eh, hk, e)

def at_fill(ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, +F: Bk.Def, j: Nat, -k: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +hk: {Th.Names.has(ks, k) == True{} : Bool}, e: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>})
  -> {List.get(&2, Bk.Def, fill(ds, ks, F), j) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}:
  match ds j:
    case Nil{} j:
      e
    case Con{Bk.Def{+n, +T0, +v0, +o0}, +rest} 0n:
      at_put(Th.Names.has(ks, n), ks, n, T0, v0, o0, F, k, T, v, o, {==}, hk, e)
    case Con{Bk.Def{+n, +T0, +v0, +o0}, +rest} 1n+i:
      at_fill(rest, ks, F, i, k, T, v, o, hk, e)

def at_zero(h: Bool, -ks: List<&2, Pb.Name()>, -x: List<&2, Bk.Def>, -y: List<&2, Bk.Def>, -n: Pb.Name(), -T0: Bk.Term, -v0: Bk.Term, -o0: Bool, -k: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, eh: {Th.Names.has(ks, n) == h : Bool}, hk: {Th.Names.has(ks, k) == True{} : Bool},
  e: {Some{Bk.Def{n, T0, v0, o0}} == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}) -> {List.get(&2, Bk.Def, filled.if(h, Con{Bk.Def{n, T0, v0, o0}, x}, y), 0n) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}:
  match h:
    case True{}:
      e
    case False{}:
      not_out({List.get(&2, Bk.Def, y, 0n) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, ks, n, T0, v0, o0, k, T, v, o, eh, hk, e)

def at_next(h: Bool, -d: Bk.Def, -x: List<&2, Bk.Def>, -y: List<&2, Bk.Def>, -i: Nat, -p: Nat, -r: Maybe<&2, Bk.Def>, a: {List.get(&2, Bk.Def, x, i) == r : Maybe<&2, Bk.Def>}, b: {List.get(&2, Bk.Def, y, p) == r : Maybe<&2, Bk.Def>})
  -> {List.get(&2, Bk.Def, filled.if(h, Con{d, x}, y), shift.if(h, 1n+i, p)) == r : Maybe<&2, Bk.Def>}:
  match h:
    case True{}:
      a
    case False{}:
      b

def at_filled(ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, j: Nat, -k: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +hk: {Th.Names.has(ks, k) == True{} : Bool}, +e: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>})
  -> {List.get(&2, Bk.Def, filled(ds, ks), shift(ds, ks, j)) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}:
  match ds j:
    case Nil{} j:
      e
    case Con{Bk.Def{+n, +T0, +v0, +o0}, +rest} 0n:
      at_zero(Th.Names.has(ks, n), ks, fill(rest, ks, Bk.Def{n, T0, v0, o0}), filled(rest, ks), n, T0, v0, o0, k, T, v, o, {==}, hk, e)
    case Con{Bk.Def{+n, +T0, +v0, +o0}, +rest} 1n++i:
      at_next(Th.Names.has(ks, n), Bk.Def{n, T0, v0, o0}, fill(rest, ks, Bk.Def{n, T0, v0, o0}), filled(rest, ks), i, shift(rest, ks, i), Some{Bk.Def{k, T, v, o}},
        at_fill(rest, ks, Bk.Def{n, T0, v0, o0}, i, k, T, v, o, hk, e), at_filled(rest, ks, i, k, T, v, o, hk, e))

def len_fill(ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, +F: Bk.Def) -> {List.length(&2, Bk.Def, fill(ds, ks, F)) == List.length(&2, Bk.Def, ds) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T0, +v0, +o0}, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bk.Def, fill(rest, ks, F)), List.length(&2, Bk.Def, rest), len_fill(rest, ks, F))
