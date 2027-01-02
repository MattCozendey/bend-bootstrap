import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../../Solver/spec.bend as D
import ../impl.bend as Th
import ../live.bend as Lv
import ./part_book.bend as Pb
import ../../Shared/proofs/split.bend as By
import ../../Solver/Core/proofs/terms.bend as Te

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
      ds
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
      ds
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      filled.if(Th.Names.has(ks, k), Con{Bk.Def{k, T, v, o}, fill(rest, ks, Bk.Def{k, T, v, o})}, filled(rest, ks))

def shift(ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, j: Nat) -> Nat:
  match ds j:
    case Nil{} j:
      j
    case Con{_, _} 0n:
      0n
    case Con{Bk.Def{k, _, _, _}, rest} 1n++i:
      Sd.Nat.if(Th.Names.has(ks, k), 1n+i, shift(rest, ks, i))

def get_fill(ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, +f: Pb.Name(), +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, +k: Pb.Name(), +hf: K.No(Sd.Name.is_eq(f, k)))
  -> {Ev.Book.get(fill(ds, ks, Bk.Def{f, T0, v0, o0}), k) == Ev.Book.get(D.Defs.keep(ds, ks), k) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      -t1 = fill(rest, ks, Bk.Def{f, T0, v0, o0})
      By.bool(Th.Names.has(ks, n), h => {Ev.Book.get(Con{put(h, Bk.Def{n, T, v, o}, Bk.Def{f, T0, v0, o0}), t1}, k) == Ev.Book.get(Te.if.Def(h, n, T, v, o, rest, ks), k) : Maybe<Bk.Def>}, (%get_fill(rest, ks, f, T0, v0, o0, k, hf) : {Ev.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(t1, k)) == Ev.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, _) : Maybe<Bk.Def>}; {==}), (%Equal.sym(Bool, Sd.Name.is_eq(f, k), False{}, hf) : {Ev.Book.get.if(_, Bk.Def{f, T0, v0, o0}, Ev.Book.get(t1, k)) == Ev.Book.get(D.Defs.keep(rest, ks), k) : Maybe<Bk.Def>}; get_fill(rest, ks, f, T0, v0, o0, k, hf)))

# each name has the def that it has in the part
def get_filled(ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, +k: Pb.Name()) -> {Ev.Book.get(filled(ds, ks), k) == Ev.Book.get(D.Defs.keep(ds, ks), k) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      -t1: Bk.Def = Bk.Def{n, T, v, o}
      By.bool(Th.Names.has(ks, n), h => {Ev.Book.get(filled.if(h, Con{t1, fill(rest, ks, t1)}, filled(rest, ks)), k) == Ev.Book.get(Te.if.Def(h, n, T, v, o, rest, ks), k) : Maybe<Bk.Def>}, By.bool.of(Sd.Name.is_eq(n, k), b => {Ev.Book.get.if(b, t1, Ev.Book.get(fill(rest, ks, t1), k)) == Ev.Book.get.if(b, t1, Ev.Book.get(D.Defs.keep(rest, ks), k)) : Maybe<Bk.Def>}, eb => {==}, eb => get_fill(rest, ks, n, T, v, o, k, eb)), get_filled(rest, ks, k))

def index_fill(ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, +f: Pb.Name(), +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, +k: Pb.Name(), +hf: K.No(Sd.Name.is_eq(f, k)), +hk: K.Yes(Th.Names.has(ks, k)))
  -> {Lv.Book.index(fill(ds, ks, Bk.Def{f, T0, v0, o0}), k) == Lv.Book.index(ds, k) : Maybe<&2, Nat>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      +t4 = index_fill(rest, ks, f, T0, v0, o0, k, hf, hk)
      -t2 = Sd.Name.is_eq(n, k)
      -t3 = Lv.Book.index.if(t2, Lv.Book.index(rest, k))
      -t1 = Lv.Book.index(fill(rest, ks, Bk.Def{f, T0, v0, o0}), k)
      By.bool.of(Th.Names.has(ks, n), h => {Lv.Book.index(Con{put(h, Bk.Def{n, T, v, o}, Bk.Def{f, T0, v0, o0}), fill(rest, ks, Bk.Def{f, T0, v0, o0})}, k) == t3 : Maybe<&2, Nat>}, +eh => (%t4 : {Lv.Book.index.if(t2, t1) == Lv.Book.index.if(t2, _) : Maybe<&2, Nat>}; {==}), eh => (%Equal.sym(Bool, Sd.Name.is_eq(f, k), False{}, hf) : {Lv.Book.index.if(_, t1) == t3 : Maybe<&2, Nat>}; %Equal.sym(Bool, t2, False{}, Pb.name_ne(ks, n, k, eh, hk)) : {Lv.Book.index.if(False{}, t1) == Lv.Book.index.if(_, Lv.Book.index(rest, k)) : Maybe<&2, Nat>}; %t4 : {Lv.Book.index.if(False{}, t1) == Lv.Book.index.if(False{}, _) : Maybe<&2, Nat>}; {==}))

def index_first(b: Bool, +rest: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, +f: Pb.Name(), +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, +k: Pb.Name(), +hk: K.Yes(Th.Names.has(ks, k)), eb: {Sd.Name.is_eq(f, k) == b : Bool})
  -> {Lv.Book.index.if(b, Lv.Book.index(fill(rest, ks, Bk.Def{f, T0, v0, o0}), k)) == Lv.Book.index.if(b, Lv.Book.index(rest, k)) : Maybe<&2, Nat>}:
  match b:
    case True{}:
      {==}
    case False{}:
      %index_fill(rest, ks, f, T0, v0, o0, k, eb, hk) : {Lv.Book.index.if(b, Lv.Book.index(fill(rest, ks, Bk.Def{f, T0, v0, o0}), k)) == Lv.Book.index.if(b, _) : Maybe<&2, Nat>}
      {==}

def Maybe.pred(m: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match m:
    case Some{1n+i}:
      Some{i}
    case _:
      None{}

def some_not(-P: Type, m: Maybe<&2, Nat>, e: {Lv.Book.index.if(False{}, m) == Some{0n} : Maybe<&2, Nat>}) -> P:
  match m:
    case None{}:
      K.ff(P, (%e : {Maybe.is_some(&2, Nat, m) == Maybe.is_some(&2, Nat, _) : Bool}; {==}))
    case Some{+i}:
      K.zero.succ(P, i, Equal.sym(Nat, 1n+i, 0n, K.some.inj(Nat, 1n+i, 0n, e)))

# the first def of a name of the part
def index_filled(ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, j: Nat, +k: Pb.Name(), +hk: K.Yes(Th.Names.has(ks, k)), +e: {Lv.Book.index(ds, k) == Some{j} : Maybe<&2, Nat>})
  -> {Lv.Book.index(filled(ds, ks), k) == Some{shift(ds, ks, j)} : Maybe<&2, Nat>}:
  match ds j:
    case Nil{} j:
      e
    case Con{Bk.Def{+n, +T, +v, +o}, +rest} 0n:
      By.bool.of(Th.Names.has(ks, n), h => {Lv.Book.index(filled.if(h, Con{Bk.Def{n, T, v, o}, fill(rest, ks, Bk.Def{n, T, v, o})}, filled(rest, ks)), k) == Some{0n} : Maybe<&2, Nat>}, +eh => (%e : {Lv.Book.index.if(Sd.Name.is_eq(n, k), Lv.Book.index(fill(rest, ks, Bk.Def{n, T, v, o}), k)) == _ : Maybe<&2, Nat>}; index_first(Sd.Name.is_eq(n, k), rest, ks, n, T, v, o, k, hk, {==})), eh => some_not({Lv.Book.index(filled(rest, ks), k) == Some{0n} : Maybe<&2, Nat>}, Lv.Book.index(rest, k), (%Pb.name_ne(ks, n, k, eh, hk) : {Lv.Book.index.if(_, Lv.Book.index(rest, k)) == Some{0n} : Maybe<&2, Nat>}; e)))
    case Con{Bk.Def{+n, +T, +v, +o}, +rest} 1n++i:
      By.bool.of(Th.Names.has(ks, n), h2 => {Lv.Book.index(filled.if(h2, Con{Bk.Def{n, T, v, o}, fill(rest, ks, Bk.Def{n, T, v, o})}, filled(rest, ks)), k) == Some{Sd.Nat.if(h2, 1n+i, shift(rest, ks, i))} : Maybe<&2, Nat>}, +eh2 => (%e : {Lv.Book.index.if(Sd.Name.is_eq(n, k), Lv.Book.index(fill(rest, ks, Bk.Def{n, T, v, o}), k)) == _ : Maybe<&2, Nat>}; index_first(Sd.Name.is_eq(n, k), rest, ks, n, T, v, o, k, hk, {==})), eh2 => index_filled(rest, ks, i, k, hk, (%By.maybe(Nat, Lv.Book.index(rest, k), m2 => {Maybe.pred(Lv.Book.index.if(False{}, m2)) == m2 : Maybe<&2, Nat>}, {==}, _ => {==}) : {_ == Some{i} : Maybe<&2, Nat>}; Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, z => Maybe.pred(z), Lv.Book.index.if(False{}, Lv.Book.index(rest, k)), Some{1n+i}, (%Pb.name_ne(ks, n, k, eh2, hk) : {Lv.Book.index.if(_, Lv.Book.index(rest, k)) == Some{1n+i} : Maybe<&2, Nat>}; e)))))

# The def at an index
# -------------------

def Got.name(m: Maybe<&2, Bk.Def>) -> Pb.Name():
  match m:
    case None{}:
      Nil{}
    case Some{Bk.Def{k, _, _, _}}:
      k

# the def at the index is one of the part
def not_out(-P: Type, -ks: List<&2, Pb.Name()>, -n: Pb.Name(), -T0: Bk.Term, -v0: Bk.Term, -o0: Bool, -k: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, eh: K.No(Th.Names.has(ks, n)), hk: K.Yes(Th.Names.has(ks, k)),
  e: {Some{Bk.Def{n, T0, v0, o0}} == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}) -> P:
  K.ff(P, (%eh : {_ == True{} : Bool}; (%Equal.sym(Pb.Name(), n, k, (%e : {Got.name(Some{Bk.Def{n, T0, v0, o0}}) == Got.name(_) : Pb.Name()}; {==})) : K.Yes(Th.Names.has(ks, _)); hk)))

def at_fill(ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, +F: Bk.Def, j: Nat, -k: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +hk: K.Yes(Th.Names.has(ks, k)), +e: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>})
  -> {List.get(&2, Bk.Def, fill(ds, ks, F), j) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}:
  match ds j:
    case Nil{} j:
      e
    case Con{Bk.Def{+n, +T0, +v0, +o0}, _} 0n:
      By.bool.of(Th.Names.has(ks, n), h => {Some{put(h, Bk.Def{n, T0, v0, o0}, F)} == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, eh => e, eh => not_out({Some{F} == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, ks, n, T0, v0, o0, k, T, v, o, eh, hk, e))
    case Con{Bk.Def{_, +T0, _, _}, +rest} 1n+i:
      at_fill(rest, ks, F, i, k, T, v, o, hk, e)

def at_filled(ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, j: Nat, -k: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +hk: K.Yes(Th.Names.has(ks, k)), +e: {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>})
  -> {List.get(&2, Bk.Def, filled(ds, ks), shift(ds, ks, j)) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}:
  match ds j:
    case Nil{} j:
      e
    case Con{Bk.Def{+n, +T0, +v0, +o0}, +rest} 0n:
      By.bool.of(Th.Names.has(ks, n), h => {List.get(&2, Bk.Def, filled.if(h, Con{Bk.Def{n, T0, v0, o0}, fill(rest, ks, Bk.Def{n, T0, v0, o0})}, filled(rest, ks)), 0n) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, eh => e, eh => not_out({List.get(&2, Bk.Def, filled(rest, ks), 0n) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, ks, n, T0, v0, o0, k, T, v, o, eh, hk, e))
    case Con{Bk.Def{+n, +T0, +v0, +o0}, +rest} 1n++i:
      By.bool(Th.Names.has(ks, n), h2 => {List.get(&2, Bk.Def, filled.if(h2, Con{Bk.Def{n, T0, v0, o0}, fill(rest, ks, Bk.Def{n, T0, v0, o0})}, filled(rest, ks)), Sd.Nat.if(h2, 1n+i, shift(rest, ks, i))) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, at_fill(rest, ks, Bk.Def{n, T0, v0, o0}, i, k, T, v, o, hk, e), at_filled(rest, ks, i, k, T, v, o, hk, e))

def len_fill(ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, +F: Bk.Def) -> {List.length(&2, Bk.Def, fill(ds, ks, F)) == List.length(&2, Bk.Def, ds) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, +T0, _, _}, +rest}:
      %len_fill(rest, ks, F) : {1n+List.length(&2, Bk.Def, fill(rest, ks, F)) == 1n+_ : Nat}
      {==}
