import Base
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../edit.bend as E
import ./solver_hints.bend as H
import ./edit_refs.bend as R
import ./ctx.bend as Ctx
import ../../../Shared/proofs/bools.bend as Bo

# The book of an edit
# ===================
#
# What the edit reads and makes of the book, with names that it compares up to the first other byte, is what the laws say

def find_if(b: Bool, +d: Bk.Def, +r: Ctx.Defs(), +k: R.Name(), ih: {E.Book.find(r, k) == Ev.Book.get(r, k) : Maybe<Bk.Def>}) -> {E.Book.find.if(b, d, u => E.Book.find(r, k)) == Ev.Book.get.if(b, d, Ev.Book.get(r, k)) : Maybe<Bk.Def>}:
  match b:
    case True{}:
      {==}
    case False{}:
      ih

def find_is(ds: Ctx.Defs(), +k: R.Name()) -> {E.Book.find(ds, k) == Ev.Book.get(ds, k) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      %Equal.sym(Bool, Sd.Name.same(n, k), Sd.Name.is_eq(n, k), Np.name.and(n, True{}, k)) : {E.Book.find.if(_, Bk.Def{n, T, v, o}, u => E.Book.find(r, k)) == Ev.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(r, k)) : Maybe<Bk.Def>}
      find_if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, r, k, find_is(r, k))

def swap_if(b: Bool, +old: Bk.Def, +r: Ctx.Defs(), +d: Bk.Def, ih: {E.Defs.swap(r, d) == Sl.Defs.swap(r, d) : Ctx.Defs()}) -> {Sl.Defs.put.if(b, d, old, u => E.Defs.swap(r, d), r) == Sl.Defs.put.if(b, d, old, u => Sl.Defs.swap(r, d), r) : Ctx.Defs()}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Ctx.Defs(), Ctx.Defs(), x => Con{old, x}, E.Defs.swap(r, d), Sl.Defs.swap(r, d), ih)

def swap_is(ds: Ctx.Defs(), +d: Bk.Def) -> {E.Defs.swap(ds, d) == Sl.Defs.swap(ds, d) : Ctx.Defs()}:
  match ds d:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+a, +T, +v, +o}, +r} Bk.Def{+b, +T2, +v2, +o2}:
      +old : Bk.Def = Bk.Def{a, T, v, o}
      +d : Bk.Def = Bk.Def{b, T2, v2, o2}
      %Equal.sym(Bool, Sd.Name.same(a, b), Sd.Name.is_eq(a, b), Np.name.and(a, True{}, b)) : {Sl.Defs.put.if(_, d, old, u => E.Defs.swap(r, d), r) == Sl.Defs.put.if(Sd.Name.is_eq(a, b), d, old, u => Sl.Defs.swap(r, d), r) : Ctx.Defs()}
      swap_if(Sd.Name.is_eq(a, b), old, r, d, swap_is(r, d))

def before_if(b: Bool, +old: Bk.Def, +r: Ctx.Defs(), +d: Bk.Def, +k: R.Name(), ih: {E.Defs.before(r, d, k) == Sl.Defs.before(r, d, k) : Ctx.Defs()}) -> {Sl.Defs.before.if(b, d, old, u => E.Defs.before(r, d, k), r) == Sl.Defs.before.if(b, d, old, u => Sl.Defs.before(r, d, k), r) : Ctx.Defs()}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Ctx.Defs(), Ctx.Defs(), x => Con{old, x}, E.Defs.before(r, d, k), Sl.Defs.before(r, d, k), ih)

def before_is(ds: Ctx.Defs(), +d: Bk.Def, +k: R.Name()) -> {E.Defs.before(ds, d, k) == Sl.Defs.before(ds, d, k) : Ctx.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{+old, +r}:
      +a = L.Def.name(old)
      %Equal.sym(Bool, Sd.Name.same(a, k), Sd.Name.is_eq(a, k), Np.name.and(a, True{}, k)) : {Sl.Defs.before.if(_, d, old, u => E.Defs.before(r, d, k), r) == Sl.Defs.before.if(Sd.Name.is_eq(a, k), d, old, u => Sl.Defs.before(r, d, k), r) : Ctx.Defs()}
      before_if(Sd.Name.is_eq(a, k), old, r, d, k, before_is(r, d, k))

def drop_if(b: Bool, +old: Bk.Def, +r: Ctx.Defs(), +k: R.Name(), ih: {E.Defs.drop(r, k) == Sl.Defs.drop(r, [k]) : Ctx.Defs()}) -> {Sl.Defs.drop.if(b, old, E.Defs.drop(r, k)) == Sl.Defs.drop.if(Bool.or(b, False{}), old, Sl.Defs.drop(r, [k])) : Ctx.Defs()}:
  match b:
    case True{}:
      ih
    case False{}:
      Equal.cong(Ctx.Defs(), Ctx.Defs(), x => Con{old, x}, E.Defs.drop(r, k), Sl.Defs.drop(r, [k]), ih)

def drop_is(ds: Ctx.Defs(), +k: R.Name()) -> {E.Defs.drop(ds, k) == Sl.Defs.drop(ds, [k]) : Ctx.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      %Equal.sym(Bool, Sd.Name.same(k, n), Sd.Name.is_eq(k, n), Np.name.and(k, True{}, n)) : {Sl.Defs.drop.if(_, Bk.Def{n, T, v, o}, E.Defs.drop(r, k)) == Sl.Defs.drop.if(Bool.or(Sd.Name.is_eq(k, n), False{}), Bk.Def{n, T, v, o}, Sl.Defs.drop(r, [k])) : Ctx.Defs()}
      drop_if(Sd.Name.is_eq(k, n), Bk.Def{n, T, v, o}, r, k, drop_is(r, k))

# The place
# ---------

def Names.next.if(is_here: Bool, ks: R.Names(), next: Unit -> Maybe<&2, R.Name()>) -> Maybe<&2, R.Name()>:
  match is_here ks:
    case True{} Con{k, _}:
      Some{k}
    case True{} Nil{}:
      None{}
    case False{} _:
      next(Unit{})

# the name right after the first n
def Names.next(ks: R.Names(), +n: R.Name()) -> Maybe<&2, R.Name()>:
  match ks:
    case Nil{}:
      None{}
    case Con{+k, +rest}:
      Names.next.if(Sd.Name.is_eq(k, n), rest, u => Names.next(rest, n))

def next_if(b: Bool, ds: Ctx.Defs(), +n: R.Name(), ih: {E.Defs.next(ds, n) == Names.next(Sl.Defs.names(ds), n) : Maybe<&2, R.Name()>}) -> {E.Defs.next.if(b, ds, u => E.Defs.next(ds, n)) == Names.next.if(b, Sl.Defs.names(ds), u => Names.next(Sl.Defs.names(ds), n)) : Maybe<&2, R.Name()>}:
  match b ds:
    case True{} Nil{}:
      {==}
    case True{} Con{_, _}:
      {==}
    case False{} ds:
      ih

def next_is(ds: Ctx.Defs(), +n: R.Name()) -> {E.Defs.next(ds, n) == Names.next(Sl.Defs.names(ds), n) : Maybe<&2, R.Name()>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +r}:
      +k = L.Def.name(d)
      %Equal.sym(Bool, Sd.Name.same(k, n), Sd.Name.is_eq(k, n), Np.name.and(k, True{}, n)) : {E.Defs.next.if(_, r, u => E.Defs.next(r, n)) == Names.next.if(Sd.Name.is_eq(k, n), Sl.Defs.names(r), u => Names.next(Sl.Defs.names(r), n)) : Maybe<&2, R.Name()>}
      next_if(Sd.Name.is_eq(k, n), r, n, next_is(r, n))

# The old def
# -----------

def none_if(b: Bool, -d: Bk.Def, -r: Bool, -m: Maybe<Bk.Def>, h: Bo.False(Bool.or(b, r)), go: Bo.False(r) -> {m == None{} : Maybe<Bk.Def>}) -> {Ev.Book.get.if(b, d, m) == None{} : Maybe<Bk.Def>}:
  match b:
    case True{}:
      K.ft({Ev.Book.get.if(True{}, d, m) == None{} : Maybe<Bk.Def>}, h)
    case False{}:
      go(h)

def none_get(ds: Ctx.Defs(), +k: R.Name(), h: Bo.False(Th.Names.has(Sl.Defs.names(ds), k))) -> {Ev.Book.get(ds, k) == None{} : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      none_if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Th.Names.has(Sl.Defs.names(r), k), Ev.Book.get(r, k), h, g => none_get(r, k, g))

def old_if(m: Maybe<&2, Bool>, +ds: Ctx.Defs(), +n: R.Name(), em: {H.Counted(Sl.Defs.count(ds, n)) == m : Maybe<&2, Bool>}) -> {E.Change.old(m, ds, n) == E.Def.kept(Ev.Book.get(ds, n)) : Maybe<&2, Bk.Def>}:
  match m:
    case Some{_}:
      Equal.cong(Maybe<Bk.Def>, Maybe<&2, Bk.Def>, d => E.Def.kept(d), E.Book.find(ds, n), Ev.Book.get(ds, n), find_is(ds, n))
    case None{}:
      %Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds, n), None{}, none_get(ds, n, H.none_there(ds, n, em))) : {None{} == E.Def.kept(_) : Maybe<&2, Bk.Def>}
      {==}

# the def before the change, of the book ds, that has the names of the book bs
def old_is(+bs: Ctx.Defs(), +ds: Ctx.Defs(), +n: R.Name(), e: {Sl.Defs.names(ds) == Sl.Defs.names(bs) : R.Names()}) -> {E.Change.old(Nm.Trie.get(Bool, n, H.Known(bs)), ds, n) == E.Def.kept(Ev.Book.get(ds, n)) : Maybe<&2, Bk.Def>}:
  %e : {E.Change.old(Nm.Trie.get(Bool, n, V.Names.of(_)), ds, n) == E.Def.kept(Ev.Book.get(ds, n)) : Maybe<&2, Bk.Def>}
  old_if(Nm.Trie.get(Bool, n, H.Known(ds)), ds, n, Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, n, H.Known(ds)), H.Counted(Sl.Defs.count(ds, n)), H.counted(ds, n)))

# The new instance
# ----------------

def some_none(-G: Type, c: Nat, h: {H.Counted(1n+c) == None{} : Maybe<&2, Bool>}) -> G:
  match c:
    case 0n:
      K.ft(G, Equal.cong(Maybe<&2, Bool>, Bool, m => Maybe.is_some(&2, Bool, m), Some{False{}}, None{}, h))
    case 1n+_:
      K.ft(G, Equal.cong(Maybe<&2, Bool>, Bool, m => Maybe.is_some(&2, Bool, m), Some{True{}}, None{}, h))

def zero_two(-G: Type, b: Bool, c: Nat, h: {H.Counted(Sl.Defs.count.if(b, c)) == None{} : Maybe<&2, Bool>}, go: Bo.False(b) -> {H.Counted(c) == None{} : Maybe<&2, Bool>} -> G) -> G:
  match b:
    case True{}:
      some_none(G, c, h)
    case False{}:
      go({==}, h)

# no def has the name of d, so d goes to the end
def swap_add(ds: Ctx.Defs(), +d: Bk.Def, h: {H.Counted(Sl.Defs.count(ds, L.Def.name(d))) == None{} : Maybe<&2, Bool>}) -> {Sl.Defs.swap(ds, d) == Sl.Defs.add(ds, d) : Ctx.Defs()}:
  match ds d:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+a, +T, +v, +o}, +r} Bk.Def{+n, +T2, +v2, +o2}:
      +old : Bk.Def = Bk.Def{a, T, v, o}
      +d : Bk.Def = Bk.Def{n, T2, v2, o2}
      +b = Sd.Name.is_eq(a, n)
      zero_two({Sl.Defs.put.if(b, d, old, u => Sl.Defs.swap(r, d), r) == Con{old, Sl.Defs.add(r, d)} : Ctx.Defs()}, b, Sl.Defs.count(r, L.Def.name(d)), h, eb => go =>
        %Equal.sym(Bool, b, False{}, eb) : {Sl.Defs.put.if(_, d, old, u => Sl.Defs.swap(r, d), r) == Con{old, Sl.Defs.add(r, d)} : Ctx.Defs()}
        Equal.cong(Ctx.Defs(), Ctx.Defs(), x => Con{old, x}, Sl.Defs.swap(r, d), Sl.Defs.add(r, d), swap_add(r, d, go)))

# n: how many defs have the name of d
def put_if(n: Nat, +ds: Ctx.Defs(), +d: Bk.Def, en: {Sl.Defs.count(ds, L.Def.name(d)) == n : Nat}) -> {E.Defs.put(H.Counted(n), ds, d) == Sl.Defs.put.at(Nat.is_gt(n, 1n), ds, d) : Ctx.Defs()}:
  match n:
    case 0n:
      Equal.sym(Ctx.Defs(), Sl.Defs.swap(ds, d), Sl.Defs.add(ds, d), swap_add(ds, d, (%Equal.sym(Nat, Sl.Defs.count(ds, L.Def.name(d)), 0n, en) : {H.Counted(_) == None{} : Maybe<&2, Bool>}; {==})))
    case 1n:
      swap_is(ds, d)
    case 1n+1n+_:
      {==}

def put_as(ds: Ctx.Defs(), d: Bk.Def) -> {Sl.Defs.put.at(Nat.is_gt(Sl.Defs.count(ds, L.Def.name(d)), 1n), ds, d) == Sl.Defs.put(ds, d) : Ctx.Defs()}:
  match d:
    case Bk.Def{_, _, _, _}:
      {==}

def put_is(-m: Maybe<&2, Bool>, +ds: Ctx.Defs(), +d: Bk.Def, em: {Nm.Trie.get(Bool, L.Def.name(d), H.Known(ds)) == m : Maybe<&2, Bool>}) -> {E.Defs.put(m, ds, d) == Sl.Defs.put(ds, d) : Ctx.Defs()}:
  %em : {E.Defs.put(_, ds, d) == Sl.Defs.put(ds, d) : Ctx.Defs()}
  %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, L.Def.name(d), H.Known(ds)), H.Counted(Sl.Defs.count(ds, L.Def.name(d))), H.counted(ds, L.Def.name(d))) : {E.Defs.put(_, ds, d) == Sl.Defs.put(ds, d) : Ctx.Defs()}
  %put_as(ds, d) : {E.Defs.put(H.Counted(Sl.Defs.count(ds, L.Def.name(d))), ds, d) == _ : Ctx.Defs()}
  put_if(Sl.Defs.count(ds, L.Def.name(d)), ds, d, {==})

def change_put(-m: Maybe<&2, Bool>, +ds: Ctx.Defs(), +open: R.Names(), +d: Bk.Def, +is_open: Bool, em: {Nm.Trie.get(Bool, L.Def.name(d), H.Known(ds)) == m : Maybe<&2, Bool>}) ->
  {D.Instance{E.Defs.put(m, ds, d), Sl.Names.put(open, L.Def.name(d), is_open)} == D.Instance{Sl.Defs.put(ds, d), Sl.Names.put(open, L.Def.name(d), is_open)} : D.Instance}:
  Equal.cong(Ctx.Defs(), D.Instance, x => D.Instance{x, Sl.Names.put(open, L.Def.name(d), is_open)}, E.Defs.put(m, ds, d), Sl.Defs.put(ds, d), put_is(m, ds, d, em))

def change_drop(+ds: Ctx.Defs(), +open: R.Names(), +k: R.Name()) -> {D.Instance{E.Defs.drop(ds, k), Sl.Names.drop(open, k)} == D.Instance{Sl.Defs.drop(ds, [k]), Sl.Names.drop(open, k)} : D.Instance}:
  Equal.cong(Ctx.Defs(), D.Instance, x => D.Instance{x, Sl.Names.drop(open, k)}, E.Defs.drop(ds, k), Sl.Defs.drop(ds, [k]), drop_is(ds, k))

# n: how many defs have the name of d
def before_if_none(n: Nat, +ds: Ctx.Defs(), +d: Bk.Def, +at: R.Name(), h: {H.Counted(n) == None{} : Maybe<&2, Bool>}) -> {E.Defs.before(ds, d, at) == Sl.Defs.insert(n, ds, d, at) : Ctx.Defs()}:
  match n:
    case 0n:
      before_is(ds, d, at)
    case 1n+c:
      some_none({E.Defs.before(ds, d, at) == Sl.Defs.insert(1n+c, ds, d, at) : Ctx.Defs()}, c, h)

def change_before(+ds: Ctx.Defs(), +open: R.Names(), +d: Bk.Def, +at: R.Name(), +is_open: Bool, em: {Nm.Trie.get(Bool, L.Def.name(d), H.Known(ds)) == None{} : Maybe<&2, Bool>}) ->
  {D.Instance{E.Defs.before(ds, d, at), Sl.Names.put(open, L.Def.name(d), is_open)} == D.Instance{Sl.Defs.insert(Sl.Defs.count(ds, L.Def.name(d)), ds, d, at), Sl.Names.put(open, L.Def.name(d), is_open)} : D.Instance}:
  Equal.cong(Ctx.Defs(), D.Instance, x => D.Instance{x, Sl.Names.put(open, L.Def.name(d), is_open)}, E.Defs.before(ds, d, at), Sl.Defs.insert(Sl.Defs.count(ds, L.Def.name(d)), ds, d, at),
    before_if_none(Sl.Defs.count(ds, L.Def.name(d)), ds, d, at, (%H.counted(ds, L.Def.name(d)) : {_ == None{} : Maybe<&2, Bool>}; em)))

# the edit makes the instance that the laws ask for
def change_is(m: Maybe<&2, Bool>, i: D.Instance, c: Sl.Change, em: {Nm.Trie.get(Bool, Sl.Change.name(c), H.Known(Sl.Instance.book(i))) == m : Maybe<&2, Bool>}) -> {E.Instance.change(m, i, E.Change.seen(m, c)) == Sl.Instance.change(i, E.Change.seen(m, c)) : D.Instance}:
  match m i c:
    case Some{+b} D.Instance{+ds, +open} Sl.Change.put{+d, +is_open}:
      change_put(Some{b}, ds, open, d, is_open, em)
    case None{} D.Instance{+ds, +open} Sl.Change.put{+d, +is_open}:
      change_put(None{}, ds, open, d, is_open, em)
    case Some{+b} D.Instance{+ds, +open} Sl.Change.before{+d, +at, +is_open}:
      change_put(Some{b}, ds, open, d, is_open, em)
    case None{} D.Instance{+ds, +open} Sl.Change.before{+d, +at, +is_open}:
      change_before(ds, open, d, at, is_open, em)
    case Some{_} D.Instance{+ds, +open} Sl.Change.drop{+k}:
      change_drop(ds, open, k)
    case None{} D.Instance{+ds, +open} Sl.Change.drop{+k}:
      change_drop(ds, open, k)
