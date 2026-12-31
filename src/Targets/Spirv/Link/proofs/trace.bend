# What the linker did since its last pack
# =======================================
#
# After a pack the store is the row of its cells. From then on each function is put at the end, taken out, put in a free cell,
# or written again in its own cell. A trace says so, and each fact about the names and the callers goes by it.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./cell_table.bend as Ce
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./first_slots.bend as S
import ./pieces.bend as P
import ./pieces_tree.bend as T

def Bw(b: Cd.Body) -> P.Ws():
  match b:
    case Cd.Body{_, _, _, ws}:
      ws

# the callers after the function b was written from the index j on
def Added(b: Cd.Body, +j: Nat, cl: Rl.Callers()) -> Rl.Callers():
  T.Writes.callers(Rl.Writes.words(Bw(b), Nil{}, j, 0n, 0n, 0n, 0n, Rl.Writes{cl, Bt.BitTree.none{}}))

def Dropped(b: Cd.Body, +j: Nat, +cl: Rl.Callers()) -> Rl.Callers():
  Rl.Callers.drop(Bw(b), j, cl)

def Held(j: Nat, w: Nat, p: Nat, b: Cd.Body) -> Rl.Cell:
  Rl.Cell{j, w, p, Some{b}}

def Hollow(j: Nat, w: Nat, p: Nat) -> Rl.Cell:
  Rl.Cell{j, w, p, None{}}

type Trace<-names: R.Names(), -cl: Rl.Callers(), -cs: R.Cells()> is Data:
  Trace.none{a: {Nm.Trie.empty{} == names : R.Names()}, c: {Nm.Trie.empty{} == cl : Rl.Callers()}, e: {Nil{} == cs : R.Cells()}}
  Trace.end{m: R.Names(), l: Rl.Callers(), ds: R.Cells(), j: Nat, w: Nat, p: Nat, b: Cd.Body, n: Nat, small: P.Small(n), row: R.Row(K.app(Rl.Cell, ds, [Held(j, w, p, b)]), 0n, n), prev: Trace<m, l, ds>,
    new: {Nm.Trie.get(Nat, Lk.Body.key(b), m) == None{} : Maybe<&2, Nat>},
    a: {Nm.Trie.set(Nat, Lk.Body.key(b), Some{j}, m) == names : R.Names()}, c: {Added(b, j, l) == cl : Rl.Callers()}, e: {K.app(Rl.Cell, ds, [Held(j, w, p, b)]) == cs : R.Cells()}}
  Trace.free{m: R.Names(), l: Rl.Callers(), as: R.Cells(), bs: R.Cells(), j: Nat, w: Nat, p: Nat, b: Cd.Body, n: Nat, small: P.Small(n), row: R.Row(Ce.Mid(as, Held(j, w, p, b), bs), 0n, n), prev: Trace<m, l, Ce.Mid(as, Held(j, w, p, b), bs)>,
    a: {Nm.Trie.set(Nat, Lk.Body.key(b), None{}, m) == names : R.Names()}, c: {Dropped(b, j, l) == cl : Rl.Callers()}, e: {Ce.Mid(as, Hollow(j, w, p), bs) == cs : R.Cells()}}
  Trace.fill{m: R.Names(), l: Rl.Callers(), as: R.Cells(), bs: R.Cells(), j: Nat, w: Nat, p: Nat, b: Cd.Body, n: Nat, small: P.Small(n), row: R.Row(Ce.Mid(as, Held(j, w, p, b), bs), 0n, n), prev: Trace<m, l, Ce.Mid(as, Hollow(j, w, p), bs)>,
    new: {Nm.Trie.get(Nat, Lk.Body.key(b), m) == None{} : Maybe<&2, Nat>},
    a: {Nm.Trie.set(Nat, Lk.Body.key(b), Some{j}, m) == names : R.Names()}, c: {Added(b, j, l) == cl : Rl.Callers()}, e: {Ce.Mid(as, Held(j, w, p, b), bs) == cs : R.Cells()}}
  Trace.again{m: R.Names(), l: Rl.Callers(), as: R.Cells(), bs: R.Cells(), j: Nat, w: Nat, p: Nat, o: Cd.Body, b: Cd.Body, n: Nat, small: P.Small(n), old: R.Row(Ce.Mid(as, Held(j, w, p, o), bs), 0n, n), row: R.Row(Ce.Mid(as, Held(j, w, p, b), bs), 0n, n), prev: Trace<m, l, Ce.Mid(as, Held(j, w, p, o), bs)>,
    k: {Lk.Body.key(o) == Lk.Body.key(b) : S.Name()},
    a: {Nm.Trie.set(Nat, Lk.Body.key(b), Some{j}, m) == names : R.Names()}, c: {Added(b, j, Dropped(o, j, l)) == cl : Rl.Callers()}, e: {Ce.Mid(as, Held(j, w, p, b), bs) == cs : R.Cells()}}

# The cells of a name
# -------------------

def When(b: Bool, j: Nat) -> List<&2, Nat>:
  match b:
    case True{}:
      [j]
    case False{}:
      Nil{}

def Mine(c: Rl.Cell, +q: S.Name()) -> List<&2, Nat>:
  match c:
    case Rl.Cell{j, _, _, Some{b}}:
      When(Sd.Name.is_eq(q, Lk.Body.key(b)), j)
    case Rl.Cell{_, _, _, None{}}:
      Nil{}

# the indexes of all cells with a function of the name q
def Those(cs: R.Cells(), +q: S.Name()) -> List<&2, Nat>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      K.app(Nat, Mine(c, q), Those(rest, q))

def Listed(m: Maybe<&2, Nat>) -> List<&2, Nat>:
  match m:
    case None{}:
      Nil{}
    case Some{j}:
      [j]

def all.app(as: R.Cells(), +bs: R.Cells(), +q: S.Name()) -> {Those(K.app(Rl.Cell, as, bs), q) == K.app(Nat, Those(as, q), Those(bs, q)) : List<&2, Nat>}:
  match as:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      Equal.trans(List<&2, Nat>, K.app(Nat, Mine(c, q), Those(K.app(Rl.Cell, rest, bs), q)), K.app(Nat, Mine(c, q), K.app(Nat, Those(rest, q), Those(bs, q))), K.app(Nat, K.app(Nat, Mine(c, q), Those(rest, q)), Those(bs, q)),
        Equal.cong(List<&2, Nat>, List<&2, Nat>, l => K.app(Nat, Mine(c, q), l), Those(K.app(Rl.Cell, rest, bs), q), K.app(Nat, Those(rest, q), Those(bs, q)), all.app(rest, bs, q)),
        Equal.sym(List<&2, Nat>, K.app(Nat, K.app(Nat, Mine(c, q), Those(rest, q)), Those(bs, q)), K.app(Nat, Mine(c, q), K.app(Nat, Those(rest, q), Those(bs, q))), K.app.assoc(Nat, Mine(c, q), Those(rest, q), Those(bs, q))))

def Ns() -> Data:
  List<&2, Nat>

def cons.nil(-G: Type, -x: Nat, -xs: Ns(), h: {Con{x, xs} == Nil{} : Ns()}) -> G:
  K.ff(G, Equal.cong(Ns(), Bool, l => List.is_empty(&2, Nat, l), Con{x, xs}, Nil{}, h))

def nil.both(xs: Ns(), +ys: Ns(), h: {K.app(Nat, xs, ys) == Nil{} : Ns()}) -> K.P2({xs == Nil{} : Ns()}, {ys == Nil{} : Ns()}):
  match xs:
    case Nil{}:
      ({==}, h)
    case Con{+x, +rest}:
      cons.nil(K.P2({Con{x, rest} == Nil{} : Ns()}, {ys == Nil{} : Ns()}), x, K.app(Nat, rest, ys), h)

def tail.eq(-x: Nat, -xs: Ns(), -i: Nat, h: {Con{x, xs} == [i] : Ns()}) -> {xs == Nil{} : Ns()}:
  Equal.cong(Ns(), Ns(), l => List.tail(&2, Nat, l), Con{x, xs}, [i], h)

# at most one cell has a name: when a cell has it, no other one does
def only.one(xs: Ns(), +j: Nat, +ys: Ns(), m: Maybe<&2, Nat>, h: {K.app(Nat, xs, Con{j, ys}) == Listed(m) : Ns()}) -> K.P2({xs == Nil{} : Ns()}, {ys == Nil{} : Ns()}):
  match xs m:
    case Nil{} None{}:
      cons.nil(K.P2({Nil{} == Nil{} : Ns()}, {ys == Nil{} : Ns()}), j, ys, h)
    case Nil{} Some{+i}:
      ({==}, tail.eq(j, ys, i, h))
    case Con{+x, +rest} None{}:
      cons.nil(K.P2({Con{x, rest} == Nil{} : Ns()}, {ys == Nil{} : Ns()}), x, K.app(Nat, rest, Con{j, ys}), h)
    case Con{+x, +rest} Some{+i}:
      +two = nil.both(rest, Con{j, ys}, tail.eq(x, K.app(Nat, rest, Con{j, ys}), i, h))
      cons.nil(K.P2({Con{x, rest} == Nil{} : Ns()}, {ys == Nil{} : Ns()}), j, ys, K.p2.snd({rest == Nil{} : Ns()}, {Con{j, ys} == Nil{} : Ns()}, two))

def all.mid(+as: R.Cells(), +c: Rl.Cell, +bs: R.Cells(), +q: S.Name()) -> {Those(Ce.Mid(as, c, bs), q) == K.app(Nat, Those(as, q), K.app(Nat, Mine(c, q), Those(bs, q))) : Ns()}:
  all.app(as, Con{c, bs}, q)

# the cells of q after a change of the cell c, when no other cell has q
def mid.only(+as: R.Cells(), +c: Rl.Cell, +bs: R.Cells(), +q: S.Name(), two: K.P2({Those(as, q) == Nil{} : Ns()}, {Those(bs, q) == Nil{} : Ns()})) -> {Those(Ce.Mid(as, c, bs), q) == Mine(c, q) : Ns()}:
  (a, b) = two
  %Equal.sym(Ns(), Those(Ce.Mid(as, c, bs), q), K.app(Nat, Those(as, q), K.app(Nat, Mine(c, q), Those(bs, q))), all.mid(as, c, bs, q)) : {_ == Mine(c, q) : Ns()}
  %Equal.sym(Ns(), Those(as, q), Nil{}, a) : {K.app(Nat, _, K.app(Nat, Mine(c, q), Those(bs, q))) == Mine(c, q) : Ns()}
  %Equal.sym(Ns(), Those(bs, q), Nil{}, b) : {K.app(Nat, Mine(c, q), _) == Mine(c, q) : Ns()}
  K.app.nil(Nat, Mine(c, q))

# a cell that has not q does not matter for q
def mid.other(+as: R.Cells(), +c: Rl.Cell, +d: Rl.Cell, +bs: R.Cells(), +q: S.Name(), ec: {Mine(c, q) == Nil{} : Ns()}, ed: {Mine(d, q) == Nil{} : Ns()}) -> {Those(Ce.Mid(as, c, bs), q) == Those(Ce.Mid(as, d, bs), q) : Ns()}:
  %Equal.sym(Ns(), Those(Ce.Mid(as, c, bs), q), K.app(Nat, Those(as, q), K.app(Nat, Mine(c, q), Those(bs, q))), all.mid(as, c, bs, q)) : {_ == Those(Ce.Mid(as, d, bs), q) : Ns()}
  %Equal.sym(Ns(), Those(Ce.Mid(as, d, bs), q), K.app(Nat, Those(as, q), K.app(Nat, Mine(d, q), Those(bs, q))), all.mid(as, d, bs, q)) : {K.app(Nat, Those(as, q), K.app(Nat, Mine(c, q), Those(bs, q))) == _ : Ns()}
  %Equal.sym(Ns(), Mine(c, q), Nil{}, ec) : {K.app(Nat, Those(as, q), K.app(Nat, _, Those(bs, q))) == K.app(Nat, Those(as, q), K.app(Nat, Mine(d, q), Those(bs, q))) : Ns()}
  %Equal.sym(Ns(), Mine(d, q), Nil{}, ed) : {K.app(Nat, Those(as, q), Those(bs, q)) == K.app(Nat, Those(as, q), K.app(Nat, _, Those(bs, q))) : Ns()}
  {==}

def mine.eq(b: Bool, +q: S.Name(), +f: Cd.Body, +j: Nat, +w: Nat, +p: Nat, e: {Sd.Name.is_eq(q, Lk.Body.key(f)) == b : Bool}) -> {Mine(Held(j, w, p, f), q) == When(b, j) : Ns()}:
  %e : {Mine(Held(j, w, p, f), q) == When(_, j) : Ns()}
  {==}

def set.same(+q: S.Name(), +key: S.Name(), +v: Maybe<&2, Nat>, +t: R.Names(), +e: {Sd.Name.is_eq(q, key) == True{} : Bool}) -> {Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, key, v, t)) == v : Maybe<&2, Nat>}:
  %Equal.sym(S.Name(), q, key, Np.name.eq(q, key, e)) : {Nm.Trie.get(Nat, _, Nm.Trie.set(Nat, key, v, t)) == v : Maybe<&2, Nat>}
  Np.get.same(Nat, key, v, t)

def absent.at(+q: S.Name(), +key: S.Name(), +t: R.Names(), +e: {Sd.Name.is_eq(q, key) == True{} : Bool}, h: {Nm.Trie.get(Nat, key, t) == None{} : Maybe<&2, Nat>}) -> {Nm.Trie.get(Nat, q, t) == None{} : Maybe<&2, Nat>}:
  %Equal.sym(S.Name(), q, key, Np.name.eq(q, key, e)) : {Nm.Trie.get(Nat, _, t) == None{} : Maybe<&2, Nat>}
  h

def last.empty(+ds: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +q: S.Name()) -> {Those(Ce.Mid(ds, Hollow(j, w, p), Nil{}), q) == Those(ds, q) : Ns()}:
  Equal.trans(Ns(), Those(Ce.Mid(ds, Hollow(j, w, p), Nil{}), q), K.app(Nat, Those(ds, q), Nil{}), Those(ds, q), all.mid(ds, Hollow(j, w, p), Nil{}, q), K.app.nil(Nat, Those(ds, q)))

# The names of a trace
# --------------------

def free.if(b: Bool, +q: S.Name(), +m: R.Names(), +as: R.Cells(), +bs: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +f: Cd.Body, +e: {Sd.Name.is_eq(q, Lk.Body.key(f)) == b : Bool},
  +ih: {Those(Ce.Mid(as, Held(j, w, p, f), bs), q) == Listed(Nm.Trie.get(Nat, q, m)) : Ns()}) ->
  {Those(Ce.Mid(as, Hollow(j, w, p), bs), q) == Listed(Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, Lk.Body.key(f), None{}, m))) : Ns()}:
  match b:
    case True{}:
      +c = Held(j, w, p, f)
      +old : {K.app(Nat, Those(as, q), Con{j, Those(bs, q)}) == Listed(Nm.Trie.get(Nat, q, m)) : Ns()} = (%mine.eq(True{}, q, f, j, w, p, e) : {K.app(Nat, Those(as, q), K.app(Nat, _, Those(bs, q))) == Listed(Nm.Trie.get(Nat, q, m)) : Ns()};
        %all.mid(as, c, bs, q) : {_ == Listed(Nm.Trie.get(Nat, q, m)) : Ns()}; ih)
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, Lk.Body.key(f), None{}, m)), None{}, set.same(q, Lk.Body.key(f), None{}, m, e)) : {Those(Ce.Mid(as, Hollow(j, w, p), bs), q) == Listed(_) : Ns()}
      mid.only(as, Hollow(j, w, p), bs, q, only.one(Those(as, q), j, Those(bs, q), Nm.Trie.get(Nat, q, m), old))
    case False{}:
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, Lk.Body.key(f), None{}, m)), Nm.Trie.get(Nat, q, m), Np.get.other(Nat, q, Lk.Body.key(f), None{}, m, e)) : {Those(Ce.Mid(as, Hollow(j, w, p), bs), q) == Listed(_) : Ns()}
      Equal.trans(Ns(), Those(Ce.Mid(as, Hollow(j, w, p), bs), q), Those(Ce.Mid(as, Held(j, w, p, f), bs), q), Listed(Nm.Trie.get(Nat, q, m)), mid.other(as, Hollow(j, w, p), Held(j, w, p, f), bs, q, {==}, mine.eq(False{}, q, f, j, w, p, e)), ih)

def fill.if(b: Bool, +q: S.Name(), +m: R.Names(), +as: R.Cells(), +bs: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +f: Cd.Body, +e: {Sd.Name.is_eq(q, Lk.Body.key(f)) == b : Bool},
  +new: {Nm.Trie.get(Nat, Lk.Body.key(f), m) == None{} : Maybe<&2, Nat>}, +ih: {Those(Ce.Mid(as, Hollow(j, w, p), bs), q) == Listed(Nm.Trie.get(Nat, q, m)) : Ns()}) ->
  {Those(Ce.Mid(as, Held(j, w, p, f), bs), q) == Listed(Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, Lk.Body.key(f), Some{j}, m))) : Ns()}:
  match b:
    case True{}:
      +old : {K.app(Nat, Those(as, q), Those(bs, q)) == Nil{} : Ns()} = (%absent.at(q, Lk.Body.key(f), m, e, new) : {K.app(Nat, Those(as, q), Those(bs, q)) == Listed(_) : Ns()};
        %all.mid(as, Hollow(j, w, p), bs, q) : {_ == Listed(Nm.Trie.get(Nat, q, m)) : Ns()}; ih)
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, Lk.Body.key(f), Some{j}, m)), Some{j}, set.same(q, Lk.Body.key(f), Some{j}, m, e)) : {Those(Ce.Mid(as, Held(j, w, p, f), bs), q) == Listed(_) : Ns()}
      Equal.trans(Ns(), Those(Ce.Mid(as, Held(j, w, p, f), bs), q), Mine(Held(j, w, p, f), q), [j], mid.only(as, Held(j, w, p, f), bs, q, nil.both(Those(as, q), Those(bs, q), old)), mine.eq(True{}, q, f, j, w, p, e))
    case False{}:
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, Lk.Body.key(f), Some{j}, m)), Nm.Trie.get(Nat, q, m), Np.get.other(Nat, q, Lk.Body.key(f), Some{j}, m, e)) : {Those(Ce.Mid(as, Held(j, w, p, f), bs), q) == Listed(_) : Ns()}
      Equal.trans(Ns(), Those(Ce.Mid(as, Held(j, w, p, f), bs), q), Those(Ce.Mid(as, Hollow(j, w, p), bs), q), Listed(Nm.Trie.get(Nat, q, m)), mid.other(as, Held(j, w, p, f), Hollow(j, w, p), bs, q, mine.eq(False{}, q, f, j, w, p, e), {==}), ih)

def again.if(b: Bool, +q: S.Name(), +m: R.Names(), +as: R.Cells(), +bs: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +o: Cd.Body, +f: Cd.Body, +e: {Sd.Name.is_eq(q, Lk.Body.key(f)) == b : Bool},
  +k: {Lk.Body.key(o) == Lk.Body.key(f) : S.Name()}, +ih: {Those(Ce.Mid(as, Held(j, w, p, o), bs), q) == Listed(Nm.Trie.get(Nat, q, m)) : Ns()}) ->
  {Those(Ce.Mid(as, Held(j, w, p, f), bs), q) == Listed(Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, Lk.Body.key(f), Some{j}, m))) : Ns()}:
  match b:
    case True{}:
      +old : {K.app(Nat, Those(as, q), Con{j, Those(bs, q)}) == Listed(Nm.Trie.get(Nat, q, m)) : Ns()} =
        (%mine.eq(True{}, q, o, j, w, p, (%Equal.sym(S.Name(), Lk.Body.key(o), Lk.Body.key(f), k) : {Sd.Name.is_eq(q, _) == True{} : Bool}; e)) : {K.app(Nat, Those(as, q), K.app(Nat, _, Those(bs, q))) == Listed(Nm.Trie.get(Nat, q, m)) : Ns()};
        %all.mid(as, Held(j, w, p, o), bs, q) : {_ == Listed(Nm.Trie.get(Nat, q, m)) : Ns()}; ih)
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, Lk.Body.key(f), Some{j}, m)), Some{j}, set.same(q, Lk.Body.key(f), Some{j}, m, e)) : {Those(Ce.Mid(as, Held(j, w, p, f), bs), q) == Listed(_) : Ns()}
      Equal.trans(Ns(), Those(Ce.Mid(as, Held(j, w, p, f), bs), q), Mine(Held(j, w, p, f), q), [j], mid.only(as, Held(j, w, p, f), bs, q, only.one(Those(as, q), j, Those(bs, q), Nm.Trie.get(Nat, q, m), old)), mine.eq(True{}, q, f, j, w, p, e))
    case False{}:
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, Lk.Body.key(f), Some{j}, m)), Nm.Trie.get(Nat, q, m), Np.get.other(Nat, q, Lk.Body.key(f), Some{j}, m, e)) : {Those(Ce.Mid(as, Held(j, w, p, f), bs), q) == Listed(_) : Ns()}
      Equal.trans(Ns(), Those(Ce.Mid(as, Held(j, w, p, f), bs), q), Those(Ce.Mid(as, Held(j, w, p, o), bs), q), Listed(Nm.Trie.get(Nat, q, m)),
        mid.other(as, Held(j, w, p, f), Held(j, w, p, o), bs, q, mine.eq(False{}, q, f, j, w, p, e), mine.eq(False{}, q, o, j, w, p, (%Equal.sym(S.Name(), Lk.Body.key(o), Lk.Body.key(f), k) : {Sd.Name.is_eq(q, _) == False{} : Bool}; e))), ih)

# LAW: the names of a trace are those of its cells, and no two cells have one name
def names.are(-names: R.Names(), -cl: Rl.Callers(), -cs: R.Cells(), +q: S.Name(), h: Trace<names, cl, cs>) -> {Those(cs, q) == Listed(Nm.Trie.get(Nat, q, names)) : Ns()}:
  match h:
    case Trace.none{a, _, e}:
      %a : {Those(cs, q) == Listed(Nm.Trie.get(Nat, q, _)) : Ns()}
      %e : {Those(_, q) == Nil{} : Ns()}
      {==}
    case Trace.end{+m, +l, +ds, +j, +w, +p, +f, _, _, _, prev, new, a, _, e}:
      %a : {Those(cs, q) == Listed(Nm.Trie.get(Nat, q, _)) : Ns()}
      %e : {Those(_, q) == Listed(Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, Lk.Body.key(f), Some{j}, m))) : Ns()}
      fill.if(Sd.Name.is_eq(q, Lk.Body.key(f)), q, m, ds, Nil{}, j, w, p, f, {==}, new,
        Equal.trans(Ns(), Those(Ce.Mid(ds, Hollow(j, w, p), Nil{}), q), Those(ds, q), Listed(Nm.Trie.get(Nat, q, m)), last.empty(ds, j, w, p, q), names.are(m, l, ds, q, prev)))
    case Trace.free{+m, +l, +as, +bs, +j, +w, +p, +f, _, _, _, prev, a, _, e}:
      %a : {Those(cs, q) == Listed(Nm.Trie.get(Nat, q, _)) : Ns()}
      %e : {Those(_, q) == Listed(Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, Lk.Body.key(f), None{}, m))) : Ns()}
      free.if(Sd.Name.is_eq(q, Lk.Body.key(f)), q, m, as, bs, j, w, p, f, {==}, names.are(m, l, Ce.Mid(as, Held(j, w, p, f), bs), q, prev))
    case Trace.fill{+m, +l, +as, +bs, +j, +w, +p, +f, _, _, _, prev, new, a, _, e}:
      %a : {Those(cs, q) == Listed(Nm.Trie.get(Nat, q, _)) : Ns()}
      %e : {Those(_, q) == Listed(Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, Lk.Body.key(f), Some{j}, m))) : Ns()}
      fill.if(Sd.Name.is_eq(q, Lk.Body.key(f)), q, m, as, bs, j, w, p, f, {==}, new, names.are(m, l, Ce.Mid(as, Hollow(j, w, p), bs), q, prev))
    case Trace.again{+m, +l, +as, +bs, +j, +w, +p, +o, +f, _, _, _, _, prev, k, a, _, e}:
      %a : {Those(cs, q) == Listed(Nm.Trie.get(Nat, q, _)) : Ns()}
      %e : {Those(_, q) == Listed(Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, Lk.Body.key(f), Some{j}, m))) : Ns()}
      again.if(Sd.Name.is_eq(q, Lk.Body.key(f)), q, m, as, bs, j, w, p, o, f, {==}, k, names.are(m, l, Ce.Mid(as, Held(j, w, p, o), bs), q, prev))

# So do the names of the row
# --------------------------

def Last(xs: Ns(), m: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match xs:
    case Nil{}:
      m
    case Con{x, rest}:
      Last(rest, Some{x})

def named.if(b: Bool, +q: S.Name(), +key: S.Name(), +j: Nat, +t: R.Names(), +e: {Sd.Name.is_eq(q, key) == b : Bool}) -> {Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, key, Some{j}, t)) == Last(When(b, j), Nm.Trie.get(Nat, q, t)) : Maybe<&2, Nat>}:
  match b:
    case True{}:
      set.same(q, key, Some{j}, t, e)
    case False{}:
      Np.get.other(Nat, q, key, Some{j}, t, e)

def last.app(xs: Ns(), +ys: Ns(), +m: Maybe<&2, Nat>) -> {Last(K.app(Nat, xs, ys), m) == Last(ys, Last(xs, m)) : Maybe<&2, Nat>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      last.app(rest, ys, Some{x})

def named.last(cs: R.Cells(), +q: S.Name(), +t: R.Names()) -> {Nm.Trie.get(Nat, q, R.Named(cs, t)) == Last(Those(cs, q), Nm.Trie.get(Nat, q, t)) : Maybe<&2, Nat>}:
  match cs:
    case Nil{}:
      {==}
    case Con{Rl.Cell{+j, +w, +p, Some{+f}}, +rest}:
      +key = Lk.Body.key(f)
      +b = Sd.Name.is_eq(q, key)
      %Equal.sym(Maybe<&2, Nat>, Last(K.app(Nat, When(b, j), Those(rest, q)), Nm.Trie.get(Nat, q, t)), Last(Those(rest, q), Last(When(b, j), Nm.Trie.get(Nat, q, t))), last.app(When(b, j), Those(rest, q), Nm.Trie.get(Nat, q, t))) :
        {Nm.Trie.get(Nat, q, R.Named(rest, Nm.Trie.set(Nat, key, Some{j}, t))) == _ : Maybe<&2, Nat>}
      %named.if(b, q, key, j, t, {==}) : {Nm.Trie.get(Nat, q, R.Named(rest, Nm.Trie.set(Nat, key, Some{j}, t))) == Last(Those(rest, q), _) : Maybe<&2, Nat>}
      named.last(rest, q, Nm.Trie.set(Nat, key, Some{j}, t))
    case Con{Rl.Cell{_, _, _, None{}}, +rest}:
      named.last(rest, q, t)

def listed.last(m: Maybe<&2, Nat>) -> {Last(Listed(m), None{}) == m : Maybe<&2, Nat>}:
  match m:
    case None{}:
      {==}
    case Some{_}:
      {==}

# LAW: a trace and its row give each name the same index
def names.row(+names: R.Names(), -cl: Rl.Callers(), +cs: R.Cells(), +q: S.Name(), h: Trace<names, cl, cs>) -> {Nm.Trie.get(Nat, q, names) == Nm.Trie.get(Nat, q, Sa.Names.of(cs)) : Maybe<&2, Nat>}:
  +e = names.are(names, cl, cs, q, h)
  %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, q, Sa.Names.of(cs)), Last(Those(cs, q), None{}), named.last(cs, q, Nm.Trie.empty{})) : {Nm.Trie.get(Nat, q, names) == _ : Maybe<&2, Nat>}
  %Equal.sym(Ns(), Those(cs, q), Listed(Nm.Trie.get(Nat, q, names)), e) : {Nm.Trie.get(Nat, q, names) == Last(_, None{}) : Maybe<&2, Nat>}
  Equal.sym(Maybe<&2, Nat>, Last(Listed(Nm.Trie.get(Nat, q, names)), None{}), Nm.Trie.get(Nat, q, names), listed.last(Nm.Trie.get(Nat, q, names)))
