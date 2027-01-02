import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../edit.bend as E
import ./solver_hints.bend as H
import ./edit_refs.bend as R
import ./ones_edit.bend as Oe
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# The book of an edit
# ===================
#
# What the edit reads and makes of the book, with names that it compares up to the first other byte, is what the laws say

def Defs() -> Data:
  List<&2, Bk.Def>

def find_if(b: Bool, +d: Bk.Def, +r: Defs(), +k: R.Name(), ih: {E.Book.find(r, k) == Ev.Book.get(r, k) : Maybe<Bk.Def>}) -> {E.Book.find.if(b, d, u => E.Book.find(r, k)) == Ev.Book.get.if(b, d, Ev.Book.get(r, k)) : Maybe<Bk.Def>}:
  match b:
    case True{}:
      {==}
    case False{}:
      ih

def find_is(ds: Defs(), +k: R.Name()) -> {E.Book.find(ds, k) == Ev.Book.get(ds, k) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      %Equal.sym(Bool, Nm.Name.same(n, k), Sd.Name.is_eq(n, k), Np.same.is(n, k)) : {E.Book.find.if(_, Bk.Def{n, T, v, o}, u => E.Book.find(r, k)) == Ev.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(r, k)) : Maybe<Bk.Def>}
      find_if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, r, k, find_is(r, k))

def swap_is(ds: Defs(), +d: Bk.Def) -> {E.Defs.swap(ds, d) == Sl.Defs.swap(ds, d) : Defs()}:
  match ds d:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+a, +T, +v, +o}, +r} Bk.Def{+b, +T2, +v2, +o2}:
      +old : Bk.Def = Bk.Def{a, T, v, o}
      +d : Bk.Def = d
      %Equal.sym(Bool, Nm.Name.same(a, b), Sd.Name.is_eq(a, b), Np.same.is(a, b)) : {Sl.Defs.put.if(_, d, old, u => E.Defs.swap(r, d), r) == Sl.Defs.put.if(Sd.Name.is_eq(a, b), d, old, u => Sl.Defs.swap(r, d), r) : Defs()}
      By.bool(Sd.Name.is_eq(a, b), b2 => {Sl.Defs.put.if(b2, d, old, u2 => E.Defs.swap(r, d), r) == Sl.Defs.put.if(b2, d, old, u2 => Sl.Defs.swap(r, d), r) : Defs()}, {==}, (%swap_is(r, d) : {Con{old, E.Defs.swap(r, d)} == Con{old, _} : Defs()}; {==}))

def before_is(ds: Defs(), +d: Bk.Def, +k: R.Name()) -> {E.Defs.before(ds, d, k) == Sl.Defs.before(ds, d, k) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{+old, +r}:
      +a = L.Def.name(old)
      %Equal.sym(Bool, Nm.Name.same(a, k), Sd.Name.is_eq(a, k), Np.same.is(a, k)) : {Sl.Defs.before.if(_, d, old, u => E.Defs.before(r, d, k), r) == Sl.Defs.before.if(Sd.Name.is_eq(a, k), d, old, u => Sl.Defs.before(r, d, k), r) : Defs()}
      By.bool(Sd.Name.is_eq(a, k), b => {Sl.Defs.before.if(b, d, old, u2 => E.Defs.before(r, d, k), r) == Sl.Defs.before.if(b, d, old, u2 => Sl.Defs.before(r, d, k), r) : Defs()}, {==}, (%before_is(r, d, k) : {Con{old, E.Defs.before(r, d, k)} == Con{old, _} : Defs()}; {==}))

def drop_is(ds: Defs(), +k: R.Name()) -> {E.Defs.drop(ds, k) == Sl.Defs.drop(ds, [k]) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      -t1: Bk.Def = Bk.Def{n, T, v, o}
      %Equal.sym(Bool, Nm.Name.same(k, n), Sd.Name.is_eq(k, n), Np.same.is(k, n)) : {Sl.Defs.drop.if(_, t1, E.Defs.drop(r, k)) == Sl.Defs.drop.if(Bool.or(Sd.Name.is_eq(k, n), False{}), t1, Sl.Defs.drop(r, [k])) : Defs()}
      By.bool(Sd.Name.is_eq(k, n), b => {Sl.Defs.drop.if(b, t1, E.Defs.drop(r, k)) == Sl.Defs.drop.if(Bool.or(b, False{}), t1, Sl.Defs.drop(r, [k])) : Defs()}, drop_is(r, k), (%drop_is(r, k) : {Con{t1, E.Defs.drop(r, k)} == Con{t1, _} : Defs()}; {==}))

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

def next_if(b: Bool, ds: Defs(), +n: R.Name(), ih: {E.Defs.next(ds, n) == Names.next(Sl.Defs.names(ds), n) : Maybe<&2, R.Name()>}) -> {E.Defs.next.if(b, ds, u => E.Defs.next(ds, n)) == Names.next.if(b, Sl.Defs.names(ds), u => Names.next(Sl.Defs.names(ds), n)) : Maybe<&2, R.Name()>}:
  match b ds:
    case True{} Nil{}:
      {==}
    case True{} Con{_, _}:
      {==}
    case False{} ds:
      ih

def next_is(ds: Defs(), +n: R.Name()) -> {E.Defs.next(ds, n) == Names.next(Sl.Defs.names(ds), n) : Maybe<&2, R.Name()>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +r}:
      +k = L.Def.name(d)
      %Equal.sym(Bool, Nm.Name.same(k, n), Sd.Name.is_eq(k, n), Np.same.is(k, n)) : {E.Defs.next.if(_, r, u => E.Defs.next(r, n)) == Names.next.if(Sd.Name.is_eq(k, n), Sl.Defs.names(r), u => Names.next(Sl.Defs.names(r), n)) : Maybe<&2, R.Name()>}
      next_if(Sd.Name.is_eq(k, n), r, n, next_is(r, n))

# The old def
# -----------

def none_if(b: Bool, -d: Bk.Def, -r: Bool, -m: Maybe<Bk.Def>, h: {Bool.or(b, r) == False{} : Bool}, go: {r == False{} : Bool} -> {m == None{} : Maybe<Bk.Def>}) -> {Ev.Book.get.if(b, d, m) == None{} : Maybe<Bk.Def>}:
  match b:
    case True{}:
      K.ft({Ev.Book.get.if(b, d, m) == None{} : Maybe<Bk.Def>}, h)
    case False{}:
      go(h)

def none_get(ds: Defs(), +k: R.Name(), h: {Th.Names.has(Sl.Defs.names(ds), k) == False{} : Bool}) -> {Ev.Book.get(ds, k) == None{} : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      none_if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Th.Names.has(Sl.Defs.names(r), k), Ev.Book.get(r, k), h, g => none_get(r, k, g))

# The new instance
# ----------------

def some_none(-G: Type, c: Nat, h: {H.Counted(1n+c) == None{} : Maybe<&2, Bool>}) -> G:
  match c:
    case 0n:
      K.ft(G, (%h : {Maybe.is_some(&2, Bool, Some{False{}}) == Maybe.is_some(&2, Bool, _) : Bool}; {==}))
    case 1n+_:
      K.ft(G, (%h : {Maybe.is_some(&2, Bool, Some{True{}}) == Maybe.is_some(&2, Bool, _) : Bool}; {==}))

def zero_two(-G: Type, b: Bool, c: Nat, h: {H.Counted(Sl.Defs.count.if(b, c)) == None{} : Maybe<&2, Bool>}, go: K.No(b) -> {H.Counted(c) == None{} : Maybe<&2, Bool>} -> G) -> G:
  match b:
    case True{}:
      some_none(G, c, h)
    case False{}:
      go({==}, h)

# no def has the name of d, so d goes to the end
def swap_add(ds: Defs(), +d: Bk.Def, h: {H.Counted(Sl.Defs.count(ds, L.Def.name(d))) == None{} : Maybe<&2, Bool>}) -> {Sl.Defs.swap(ds, d) == Sl.Defs.add(ds, d) : Defs()}:
  match ds d:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+a, +T, +v, +o}, +r} Bk.Def{+n, +T2, +v2, +o2}:
      +old : Bk.Def = Bk.Def{a, T, v, o}
      +d : Bk.Def = d
      +b = Sd.Name.is_eq(a, n)
      zero_two({Sl.Defs.put.if(b, d, old, u => Sl.Defs.swap(r, d), r) == Con{old, Sl.Defs.add(r, d)} : Defs()}, b, Sl.Defs.count(r, L.Def.name(d)), h, eb => go =>
        %Equal.sym(Bool, b, False{}, eb) : {Sl.Defs.put.if(_, d, old, u => Sl.Defs.swap(r, d), r) == Con{old, Sl.Defs.add(r, d)} : Defs()}
        Equal.cong(Defs(), Defs(), x => Con{old, x}, Sl.Defs.swap(r, d), Sl.Defs.add(r, d), swap_add(r, d, go)))

# n: how many defs have the name of d
def put_if(n: Nat, +ds: Defs(), +d: Bk.Def, en: {Sl.Defs.count(ds, L.Def.name(d)) == n : Nat}) -> {E.Defs.put(H.Counted(n), ds, d) == Sl.Defs.put.at(Nat.is_gt(n, 1n), ds, d) : Defs()}:
  match n:
    case 0n:
      Equal.sym(Defs(), Sl.Defs.swap(ds, d), Sl.Defs.add(ds, d), swap_add(ds, d, (%Equal.sym(Nat, Sl.Defs.count(ds, L.Def.name(d)), 0n, en) : {H.Counted(_) == None{} : Maybe<&2, Bool>}; {==})))
    case 1n:
      swap_is(ds, d)
    case 1n+1n+_:
      {==}

def change_put(-m: Maybe<&2, Bool>, +ds: Defs(), +open: R.Names(), +d: Bk.Def, +is_open: Bool, em: {Nm.Trie.get(Bool, L.Def.name(d), H.Known(ds)) == m : Maybe<&2, Bool>}) ->
  {D.Instance{E.Defs.put(m, ds, d), Sl.Names.put(open, L.Def.name(d), is_open)} == D.Instance{Sl.Defs.put(ds, d), Sl.Names.put(open, L.Def.name(d), is_open)} : D.Instance}:
  -t1 = H.Counted(Sl.Defs.count(ds, L.Def.name(d)))
  Equal.cong(Defs(), D.Instance, x => D.Instance{x, Sl.Names.put(open, L.Def.name(d), is_open)}, E.Defs.put(m, ds, d), Sl.Defs.put(ds, d), (%em : {E.Defs.put(_, ds, d) == Sl.Defs.put(ds, d) : Defs()}; %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, L.Def.name(d), H.Known(ds)), t1, H.counted(ds, L.Def.name(d))) : {E.Defs.put(_, ds, d) == Sl.Defs.put(ds, d) : Defs()}; %{\{Bk.Def: _ => _ => _ => _ => {==}; \{}} : @d2: Bk.Def -> {Sl.Defs.put.at(Nat.is_gt(Sl.Defs.count(ds, L.Def.name(d2)), 1n), ds, d2) == Sl.Defs.put(ds, d2) : Defs()}}(d) : {E.Defs.put(t1, ds, d) == _ : Defs()}; put_if(Sl.Defs.count(ds, L.Def.name(d)), ds, d, {==})))

# the edit makes the instance that the laws ask for
def change_is(m: Maybe<&2, Bool>, i: D.Instance, c: Sl.Change, em: {H.get.name(c, i) == m : Maybe<&2, Bool>}) -> {E.Instance.change(m, i, E.Change.seen(m, c)) == Sl.Instance.change(i, E.Change.seen(m, c)) : D.Instance}:
  match m i c:
    case _ D.Instance{+ds, +open} Sl.Change.put{+d, +is_open}:
      change_put(m, ds, open, d, is_open, em)
    case Some{+b} D.Instance{+ds, +open} Sl.Change.before{+d, _, +is_open}:
      change_put(m, ds, open, d, is_open, em)
    case None{} D.Instance{+ds, +open} Sl.Change.before{+d, +at, +is_open}:
      -t1 = E.Defs.before(ds, d, at)
      %By.nat(Sl.Defs.count(ds, L.Def.name(d)), n => @h: {H.Counted(n) == None{} : Maybe<&2, Bool>} -> {t1 == Sl.Defs.insert(n, ds, d, at) : Defs()}, h => before_is(ds, d, at), c2 => h => some_none({t1 == Sl.Defs.insert(1n+c2, ds, d, at) : Defs()}, c2, h))((%H.counted(ds, L.Def.name(d)) : {_ == None{} : Maybe<&2, Bool>}; em)) : {D.Instance{t1, Sl.Names.put(open, L.Def.name(d), is_open)} == D.Instance{_, Sl.Names.put(open, L.Def.name(d), is_open)} : D.Instance}
      {==}
    case _ D.Instance{+ds, +open} Sl.Change.drop{+k}:
      Equal.cong(Defs(), D.Instance, x => D.Instance{x, Sl.Names.drop(open, k)}, E.Defs.drop(ds, k), Sl.Defs.drop(ds, [k]), drop_is(ds, k))

def old_if(m: Maybe<&2, Bool>, +ds: Defs(), +n: R.Name(), em: {H.Counted(Sl.Defs.count(ds, n)) == m : Maybe<&2, Bool>}) -> {E.Change.old(m, ds, n) == E.Def.kept(Ev.Book.get(ds, n)) : Maybe<&2, Bk.Def>}:
  match m:
    case Some{_}:
      Equal.cong(Maybe<Bk.Def>, Maybe<&2, Bk.Def>, d => E.Def.kept(d), E.Book.find(ds, n), Ev.Book.get(ds, n), find_is(ds, n))
    case None{}:
      %Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds, n), m, none_get(ds, n, H.none_there(ds, n, em))) : {m == E.Def.kept(_) : Maybe<&2, Bk.Def>}
      {==}
