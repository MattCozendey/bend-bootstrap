# The first link puts the functions in a row
# ==========================================
#
# Rl.Relocation.news puts each function at the end when no cell is free. Then the store is the row
# of the cells of the functions, and the changes have all their pieces. It gives up exactly when a
# name comes twice.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./pieces.bend as P
import ./pieces_tree.bend as T
import ./cells_row.bend as R

def Bodies() -> Data:
  List<&2, Cd.Body>

# d is the row of the cells cs, all of them new
def State(+cs: R.Cells(), d: Rl.Relocation) -> Data:
  match d:
    case Rl.Relocation.duplicate{}:
      {True{} == False{} : Bool}
    case Rl.Relocation{Rl.Store{names, ct, t, count}, +js}:
      K.P2({names == R.Named(cs, Nm.Trie.empty{}) : R.Names()}, K.P2(R.Row(cs, 0n, count), K.P2(P.Holds(js, 0n, R.Frags(cs)),
        K.P2(T.Wf(js), K.P2(T.Sites(ct), T.NoGap(t))))))

# the cells of the functions bs from the index j on
def News(bs: Bodies(), +j: Nat) -> R.Cells():
  match bs:
    case Nil{}:
      Nil{}
    case Con{+b, rest}:
      Con{R.New(b, j), News(rest, Nat.add(j, Rl.Body.pieces(b)))}

def End(bs: Bodies(), +j: Nat) -> Nat:
  match bs:
    case Nil{}:
      j
    case Con{+b, rest}:
      End(rest, Nat.add(j, Rl.Body.pieces(b)))

# no function of bs has a name of names, or the name of one before it
def Free(bs: Bodies(), +names: R.Names(), +j: Nat) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{+b, rest}:
      Maybe.is_none(&2, Nat, Nm.Trie.get(Nat, Lk.Body.key(b), names)) &&
        Free(rest, Nm.Trie.set(Nat, Lk.Body.key(b), Some{j}, names), Nat.add(j, Rl.Body.pieces(b)))

def end.le(bs: Bodies(), +j: Nat) -> {Nat.is_le(j, End(bs, j)) == True{} : Bool}:
  match bs:
    case Nil{}:
      K.le.refl(j)
    case Con{+b, +rest}:
      +m = Nat.add(j, Rl.Body.pieces(b))
      K.le.trans(j, m, End(rest, m), K.le.add(j, Rl.Body.pieces(b)), end.le(rest, m))

# the pieces of the new function, after those of the row
def last.holds(+cs: R.Cells(), +count: Nat, +n: Nat, +small: P.Small(n), +c: Rl.Cell, +js: Rl.Changes(), +r: R.Row(cs, 0n, count), +s: R.Row([c], count, Nat.add(count, R.Pieces(c))),
  +le: {Nat.is_le(Nat.add(count, R.Pieces(c)), n) == True{} : Bool}, +h: P.Holds(js, 0n, R.Frags(cs))) ->
  P.Holds(P.Puts(R.Frags.cell(c), js), 0n, R.Frags(K.app(Rl.Cell, cs, [c]))):
  +xs = R.Frags(cs)
  +ys = R.Frags.cell(c)
  +end = Nat.add(count, R.Pieces(c))
  +len = R.row.len(cs, 0n, count, r)
  +fit = P.fit.of(ys, count, n, (%R.row.index(c, Nil{}, count, end, s) : P.Numbered(ys, _); R.cell.numbered(c)),
    (%Equal.sym(Nat, R.Len(ys), R.Pieces(c), R.cell.len(c, R.row.least(c, Nil{}, count, end, s))) : {Nat.is_le(Nat.add(_, count), n) == True{} : Bool};
      %K.add.comm(count, R.Pieces(c)) : {Nat.is_le(_, n) == True{} : Bool}; le))
  +t = P.Puts(ys, js)
  %Equal.sym(P.Fs(), R.Frags(K.app(Rl.Cell, cs, [c])), K.app(Rl.Fragment, xs, R.Frags([c])), R.frags.app(cs, [c])) : P.Holds(t, 0n, _)
  P.holds.app(xs, t, 0n, R.Frags([c]),
    P.holds.puts(xs, js, 0n, ys, count, n, small, fit, (%Equal.sym(Nat, Nat.add(R.Len(xs), 0n), count, len) : {Nat.is_le(_, count) == True{} : Bool}; K.le.refl(count)), h),
    (%Equal.sym(Nat, Nat.add(R.Len(xs), 0n), count, len) : P.Holds(t, _, R.Frags([c]));
      %Equal.sym(P.Fs(), K.app(Rl.Fragment, ys, Nil{}), ys, K.app.nil(Rl.Fragment, ys)) : P.Holds(t, count, _);
      P.puts.holds(ys, js, count, n, small, fit)))

def cell.row(+b: Cd.Body, +width: Nat, +count: Nat) -> R.Row([Rl.Cell{count, width, Rl.Body.pieces(b), Some{b}}], count, Nat.add(count, Rl.Body.pieces(b))):
  ({==}, (K.le.refl(Rl.Body.pieces(b)), K.add.comm(Rl.Body.pieces(b), count)))

# one more function in width words
def write.state(b: Cd.Body, +width: Nat, +cs: R.Cells(), +names: R.Names(), +ct: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Rl.Changes(), +n: Nat, +small: P.Small(n),
  +le: {Nat.is_le(Nat.add(count, Rl.Body.pieces(b)), n) == True{} : Bool}, +en: {names == R.Named(cs, Nm.Trie.empty{}) : R.Names()}, +r: R.Row(cs, 0n, count),
  +h: P.Holds(js, 0n, R.Frags(cs)), +w: T.Wf(js), +s: T.Sites(ct), +g: T.NoGap(t)) ->
  State(K.app(Rl.Cell, cs, [Rl.Cell{count, width, Rl.Body.pieces(b), Some{b}}]),
    Rl.Relocation.write(count, width, Rl.Body.pieces(b), b, Rl.Body.pieces(b), names, ct, t, Nat.add(count, Rl.Body.pieces(b)), js)):
  match b:
    case Cd.Body{+f, +k, +m, +ws}:
      +b0 : Cd.Body = Cd.Body{f, k, m, ws}
      +p = Rl.Pieces.count(ws, 1n)
      +c : Rl.Cell = Rl.Cell{count, width, p, Some{b0}}
      +cs1 = K.app(Rl.Cell, cs, [c])
      +key = Lk.Fn.key(f)
      +pad = Nat.sub(width, U32.to_nat(m))
      +more = Nat.sub(p, p)
      +out = Rl.Writes.words(ws, Nil{}, count, width, k, pad, more, Rl.Writes{ct, js})
      +puts = P.words.puts(ws, Nil{}, count, width, k, pad, more, ct, js)
      +done = P.Puts(R.Frags.cell(c), js)
      %Equal.sym(Rl.Relocation, Rl.Relocation.write(count, width, p, b0, p, names, ct, t, Nat.add(count, p), js),
        Rl.Relocation{Rl.Store{Nm.Trie.set(Nat, key, Some{count}, names), T.Writes.callers(out), Rl.Table.set.u32(t, U32.from_nat(count), c), Nat.add(count, p)}, P.Writes.changes(out)},
        R.write.is(count, width, p, f, k, m, ws, p, names, ct, t, Nat.add(count, p), js)) : State(cs1, _)
      ((%Equal.sym(R.Names(), R.Named(cs1, Nm.Trie.empty{}), R.Named([c], R.Named(cs, Nm.Trie.empty{})), R.named.app(cs, [c], Nm.Trie.empty{})) :
          {Nm.Trie.set(Nat, key, Some{count}, names) == _ : R.Names()};
        %en : {Nm.Trie.set(Nat, key, Some{count}, names) == R.Named([c], _) : R.Names()}; {==}),
        (R.row.app(cs, 0n, count, Nat.add(count, p), [c], r, cell.row(b0, width, count)),
        ((%Equal.sym(Rl.Changes(), P.Writes.changes(out), done, puts) : P.Holds(_, 0n, R.Frags(cs1));
          last.holds(cs, count, n, small, c, js, r, cell.row(b0, width, count), le, h)),
        ((%Equal.sym(Rl.Changes(), P.Writes.changes(out), done, puts) : T.Wf(_);
          T.wf.puts(R.Frags.cell(c), js, w)),
        (T.sites.words(ws, Nil{}, count, width, k, pad, more, ct, js, s),
          T.no_gap.set32(U32.from_nat(count), c, t, {==}, g))))))

def new.state(+b: Cd.Body, +cs: R.Cells(), +names: R.Names(), +ct: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Rl.Changes(), +n: Nat, +small: P.Small(n),
  +le: {Nat.is_le(Nat.add(count, Rl.Body.pieces(b)), n) == True{} : Bool}, +e: {Nm.Trie.get(Nat, Lk.Body.key(b), names) == None{} : Maybe<&2, Nat>},
  +en: {names == R.Named(cs, Nm.Trie.empty{}) : R.Names()}, +r: R.Row(cs, 0n, count), +h: P.Holds(js, 0n, R.Frags(cs)), +w: T.Wf(js), +s: T.Sites(ct), +g: T.NoGap(t)) ->
  State(K.app(Rl.Cell, cs, [R.New(b, count)]), Rl.Relocation.new(b, Rl.Body.pieces(b), Rl.Relocation{Rl.Store{names, ct, t, count}, js})):
  +p = Rl.Body.pieces(b)
  +key = Lk.Body.key(b)
  +sites = Rl.Callers.get(ct, key)
  +wsites = T.sites.get(ct, key, s)
  +js1 = T.Merge(js, sites)
  %Equal.sym(Rl.Relocation, Rl.Relocation.new(b, p, Rl.Relocation{Rl.Store{names, ct, t, count}, js}),
    Rl.Relocation.write(count, R.Size(b), p, b, p, names, ct, t, Nat.add(count, p), js1), R.new.last(b, p, names, ct, t, count, js, g, e)) :
    State(K.app(Rl.Cell, cs, [R.New(b, count)]), _)
  write.state(b, R.Size(b), cs, names, ct, t, count, js1, n, small, le, en, r, T.merge.holds(R.Frags(cs), js, sites, 0n, w, wsites, h), T.wf.merge(js, sites, w, wsites), s, g)

def free.none(-m: Maybe<&2, Nat>, n: Maybe<&2, Nat>, -r: Bool, e: {m == n : Maybe<&2, Nat>}, h: {(Maybe.is_none(&2, Nat, n) && r) == True{} : Bool}) -> {m == None{} : Maybe<&2, Nat>}:
  match n:
    case None{}:
      e
    case Some{_}:
      K.ff({m == None{} : Maybe<&2, Nat>}, h)

# The parts of a state
# --------------------

def Store.at(+names: R.Names(), +ct: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Rl.Changes()) -> Rl.Relocation:
  Rl.Relocation{Rl.Store{names, ct, t, count}, js}

def state.names(-cs: R.Cells(), -names: R.Names(), -ct: Rl.Callers(), -t: Rl.Table(), -count: Nat, -js: Rl.Changes(), s: State(cs, Store.at(names, ct, t, count, js))) ->
  {names == R.Named(cs, Nm.Trie.empty{}) : R.Names()}:
  (x, _) = s
  x

def state.row(-cs: R.Cells(), -names: R.Names(), -ct: Rl.Callers(), -t: Rl.Table(), -count: Nat, -js: Rl.Changes(), s: State(cs, Store.at(names, ct, t, count, js))) -> R.Row(cs, 0n, count):
  (_, (x, _)) = s
  x

def state.holds(-cs: R.Cells(), -names: R.Names(), -ct: Rl.Callers(), -t: Rl.Table(), -count: Nat, -js: Rl.Changes(), s: State(cs, Store.at(names, ct, t, count, js))) -> P.Holds(js, 0n, R.Frags(cs)):
  (_, (_, (x, _))) = s
  x

def state.wf(-cs: R.Cells(), -names: R.Names(), -ct: Rl.Callers(), -t: Rl.Table(), -count: Nat, -js: Rl.Changes(), s: State(cs, Store.at(names, ct, t, count, js))) -> T.Wf(js):
  (_, (_, (_, (x, _)))) = s
  x

def state.sites(-cs: R.Cells(), -names: R.Names(), -ct: Rl.Callers(), -t: Rl.Table(), -count: Nat, -js: Rl.Changes(), s: State(cs, Store.at(names, ct, t, count, js))) -> T.Sites(ct):
  (_, (_, (_, (_, (x, _))))) = s
  x

def state.gap(-cs: R.Cells(), -names: R.Names(), -ct: Rl.Callers(), -t: Rl.Table(), -count: Nat, -js: Rl.Changes(), s: State(cs, Store.at(names, ct, t, count, js))) -> T.NoGap(t):
  (_, (_, (_, (_, (_, x))))) = s
  x

# a row has one end
def row.end(+cs: R.Cells(), +i: Nat, +m: Nat, +n: Nat, +a: R.Row(cs, i, m), +b: R.Row(cs, i, n)) -> {m == n : Nat}:
  +e = Nat.add(R.Len(R.Frags(cs)), i)
  Equal.trans(Nat, m, e, n, Equal.sym(Nat, e, m, R.row.len(cs, i, m, a)), R.row.len(cs, i, n, b))

# all functions
def news.state(bs: Bodies(), d: Rl.Relocation, +cs: R.Cells(), +j: Nat, +n: Nat, +small: P.Small(n), +le: {Nat.is_le(End(bs, j), n) == True{} : Bool},
  +f: {Free(bs, R.Named(cs, Nm.Trie.empty{}), j) == True{} : Bool}, +r: R.Row(cs, 0n, j), +s: State(cs, d)) -> State(K.app(Rl.Cell, cs, News(bs, j)), Rl.Relocation.news(bs, d)):
  match bs d:
    case Nil{} +d0:
      %Equal.sym(R.Cells(), K.app(Rl.Cell, cs, Nil{}), cs, K.app.nil(Rl.Cell, cs)) : State(_, d0)
      s
    case Con{+b, +rest} Rl.Relocation.duplicate{}:
      K.ft(State(K.app(Rl.Cell, cs, News(Con{b, rest}, j)), Rl.Relocation.news(Con{b, rest}, Rl.Relocation.duplicate{})), s)
    case Con{+b, +rest} Rl.Relocation{Rl.Store{+names, +ct, +t, +count}, +js}:
      +p = Rl.Body.pieces(b)
      +m = Nat.add(j, p)
      +c = R.New(b, j)
      +cs1 = K.app(Rl.Cell, cs, [c])
      +old = R.Named(cs, Nm.Trie.empty{})
      +key = Lk.Body.key(b)
      +en = state.names(cs, names, ct, t, count, js, s)
      +ej = row.end(cs, 0n, j, count, r, state.row(cs, names, ct, t, count, js, s))
      +get = Nm.Trie.get(Nat, key, old)
      +tail = Free(rest, Nm.Trie.set(Nat, key, Some{j}, old), m)
      +none = free.none(get, get, tail, {==}, f)
      +bound = K.le.trans(m, End(rest, m), n, end.le(rest, m), le)
      +one : State(cs1, Rl.Relocation.new(b, p, Store.at(names, ct, t, count, js))) = (%ej : State(cs1, Rl.Relocation.new(b, p, Store.at(names, ct, t, _, js)));
        new.state(b, cs, names, ct, t, j, js, n, small, bound, (%Equal.sym(R.Names(), names, old, en) : {Nm.Trie.get(Nat, key, _) == None{} : Maybe<&2, Nat>}; none), en, r,
          state.holds(cs, names, ct, t, count, js, s), state.wf(cs, names, ct, t, count, js, s), state.sites(cs, names, ct, t, count, js, s), state.gap(cs, names, ct, t, count, js, s)))
      %K.app.assoc(Rl.Cell, cs, [c], News(rest, m)) : State(_, Rl.Relocation.news(rest, Rl.Relocation.new(b, p, Store.at(names, ct, t, count, js))))
      news.state(rest, Rl.Relocation.new(b, p, Store.at(names, ct, t, count, js)), cs1, m, n, small, le,
        (%Equal.sym(R.Names(), R.Named(cs1, Nm.Trie.empty{}), Nm.Trie.set(Nat, key, Some{j}, old), R.named.app(cs, [c], Nm.Trie.empty{})) : {Free(rest, _, m) == True{} : Bool};
          K.and.r(Maybe.is_none(&2, Nat, get), tail, f)),
        R.row.app(cs, 0n, j, m, [c], r, cell.row(b, R.Size(b), j)), one)

# The first link
# --------------

# boot in its cell of width words
def Boot.cell(+boot: Cd.Body, width: Nat) -> Rl.Cell:
  Rl.Cell{0n, width, Rl.Body.pieces(boot), Some{boot}}

def Boot.names(+boot: Cd.Body) -> R.Names():
  Nm.Trie.set(Nat, Lk.Body.key(boot), Some{0n}, Nm.Trie.empty{})

def Boot.write(+boot: Cd.Body, width: Nat) -> Rl.Relocation:
  +p = Rl.Body.pieces(boot)
  Rl.Relocation.write(0n, width, p, boot, p, Nm.Trie.empty{}, Nm.Trie.empty{}, Bt.MonTree.none{}, p, Bt.BitTree.none{})

# boot, then all functions: the row that a pack makes
def pack.state(+boot: Cd.Body, +width: Nat, +bs: Bodies(), +n: Nat, +small: P.Small(n), +le: {Nat.is_le(End(bs, Rl.Body.pieces(boot)), n) == True{} : Bool},
  +f: {Free(bs, Boot.names(boot), Rl.Body.pieces(boot)) == True{} : Bool}) ->
  State(Con{Boot.cell(boot, width), News(bs, Rl.Body.pieces(boot))}, Rl.Relocation.news(bs, Boot.write(boot, width))):
  +p = Rl.Body.pieces(boot)
  news.state(bs, Boot.write(boot, width), [Boot.cell(boot, width)], p, n, small, le, f, cell.row(boot, width, 0n),
    write.state(boot, width, Nil{}, Nm.Trie.empty{}, Nm.Trie.empty{}, Bt.MonTree.none{}, 0n, Bt.BitTree.none{}, n, small, K.le.trans(p, End(bs, p), n, end.le(bs, p), le),
      {==}, {==}, Unit{}, {==}, Unit{}, Unit{}))
