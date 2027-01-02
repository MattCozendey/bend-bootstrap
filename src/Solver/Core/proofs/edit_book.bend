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

# The book of an edit
# ===================
#
# What the edit reads and makes of the book, with names that it compares up to the first other byte, is what the laws say

def Defs() -> Data:
  List<&2, Bk.Def>

def find_is(ds: Defs(), +k: R.Name()) -> {E.Book.find(ds, k) == Ev.Book.get(ds, k) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      %Equal.sym(Bool, Nm.Name.same(n, k), Sd.Name.is_eq(n, k), Np.same.is(n, k)) : {E.Book.find.if(_, Bk.Def{n, T, v, o}, u => E.Book.find(r, k)) == Ev.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(r, k)) : Maybe<Bk.Def>}
      By.bool(Sd.Name.is_eq(n, k), b => {E.Book.find.if(b, Bk.Def{n, T, v, o}, u2 => E.Book.find(r, k)) == Ev.Book.get.if(b, Bk.Def{n, T, v, o}, Ev.Book.get(r, k)) : Maybe<Bk.Def>}, {==}, find_is(r, k))

def swap_is(ds: Defs(), +d: Bk.Def) -> {E.Defs.swap(ds, d) == Sl.Defs.swap(ds, d) : Defs()}:
  match ds d:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+a, +T, +v, +o}, +r} Bk.Def{+b, +T2, +v2, +o2}:
      +old : Bk.Def = Bk.Def{a, T, v, o}
      +d : Bk.Def = d
      %Equal.sym(Bool, Nm.Name.same(a, b), Sd.Name.is_eq(a, b), Np.same.is(a, b)) : {Sl.Defs.put.if(_, d, old, u => E.Defs.swap(r, d), r) == Sl.Defs.put.if(Sd.Name.is_eq(a, b), d, old, u => Sl.Defs.swap(r, d), r) : Defs()}
      By.bool(Sd.Name.is_eq(a, b), b2 => {Sl.Defs.put.if(b2, d, old, u2 => E.Defs.swap(r, d), r) == Sl.Defs.put.if(b2, d, old, u2 => Sl.Defs.swap(r, d), r) : Defs()}, {==}, Equal.cong(Defs(), Defs(), x => Con{old, x}, E.Defs.swap(r, d), Sl.Defs.swap(r, d), swap_is(r, d)))

def before_is(ds: Defs(), +d: Bk.Def, +k: R.Name()) -> {E.Defs.before(ds, d, k) == Sl.Defs.before(ds, d, k) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{+old, +r}:
      +a = L.Def.name(old)
      %Equal.sym(Bool, Nm.Name.same(a, k), Sd.Name.is_eq(a, k), Np.same.is(a, k)) : {Sl.Defs.before.if(_, d, old, u => E.Defs.before(r, d, k), r) == Sl.Defs.before.if(Sd.Name.is_eq(a, k), d, old, u => Sl.Defs.before(r, d, k), r) : Defs()}
      By.bool(Sd.Name.is_eq(a, k), b => {Sl.Defs.before.if(b, d, old, u2 => E.Defs.before(r, d, k), r) == Sl.Defs.before.if(b, d, old, u2 => Sl.Defs.before(r, d, k), r) : Defs()}, {==}, Equal.cong(Defs(), Defs(), x => Con{old, x}, E.Defs.before(r, d, k), Sl.Defs.before(r, d, k), before_is(r, d, k)))

def drop_is(ds: Defs(), +k: R.Name()) -> {E.Defs.drop(ds, k) == Sl.Defs.drop(ds, [k]) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      %Equal.sym(Bool, Nm.Name.same(k, n), Sd.Name.is_eq(k, n), Np.same.is(k, n)) : {Sl.Defs.drop.if(_, Bk.Def{n, T, v, o}, E.Defs.drop(r, k)) == Sl.Defs.drop.if(Bool.or(Sd.Name.is_eq(k, n), False{}), Bk.Def{n, T, v, o}, Sl.Defs.drop(r, [k])) : Defs()}
      By.bool(Sd.Name.is_eq(k, n), b => {Sl.Defs.drop.if(b, Bk.Def{n, T, v, o}, E.Defs.drop(r, k)) == Sl.Defs.drop.if(Bool.or(b, False{}), Bk.Def{n, T, v, o}, Sl.Defs.drop(r, [k])) : Defs()}, drop_is(r, k), Equal.cong(Defs(), Defs(), x => Con{Bk.Def{n, T, v, o}, x}, E.Defs.drop(r, k), Sl.Defs.drop(r, [k]), drop_is(r, k)))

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

def next_is(ds: Defs(), +n: R.Name()) -> {E.Defs.next(ds, n) == Names.next(Sl.Defs.names(ds), n) : Maybe<&2, R.Name()>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +r}:
      +k = L.Def.name(d)
      %Equal.sym(Bool, Nm.Name.same(k, n), Sd.Name.is_eq(k, n), Np.same.is(k, n)) : {E.Defs.next.if(_, r, u => E.Defs.next(r, n)) == Names.next.if(Sd.Name.is_eq(k, n), Sl.Defs.names(r), u => Names.next(Sl.Defs.names(r), n)) : Maybe<&2, R.Name()>}
      {\{True: \{Nil: ih2 => {==}; \{Con: _ => _ => ih2 => {==}; \{}}}; \{False: ds2 => ih2 => ih2; \{}}} : @b2: Bool -> @ds3: Defs() -> @ih2: {E.Defs.next(ds3, n) == Names.next(Sl.Defs.names(ds3), n) : Maybe<&2, R.Name()>} -> {E.Defs.next.if(b2, ds3, u3 => E.Defs.next(ds3, n)) == Names.next.if(b2, Sl.Defs.names(ds3), u3 => Names.next(Sl.Defs.names(ds3), n)) : Maybe<&2, R.Name()>}}(Sd.Name.is_eq(k, n), r, next_is(r, n))

def none_get(ds: Defs(), +k: R.Name(), h: {Th.Names.has(Sl.Defs.names(ds), k) == False{} : Bool}) -> {Ev.Book.get(ds, k) == None{} : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      By.bool(Sd.Name.is_eq(n, k), b => @h2: {Bool.or(b, Th.Names.has(Sl.Defs.names(r), k)) == False{} : Bool} -> {Ev.Book.get.if(b, Bk.Def{n, T, v, o}, Ev.Book.get(r, k)) == None{} : Maybe<Bk.Def>}, h2 => K.ft({Ev.Book.get.if(True{}, Bk.Def{n, T, v, o}, Ev.Book.get(r, k)) == None{} : Maybe<Bk.Def>}, h2), h2 => none_get(r, k, h2))(h)

# the def before the change, of the book ds, that has the names of the book bs
def old_is(+bs: Defs(), +ds: Defs(), +n: R.Name(), e: {Sl.Defs.names(ds) == Sl.Defs.names(bs) : R.Names()}) -> {E.Change.old(Nm.Trie.get(Bool, n, H.Known(bs)), ds, n) == E.Def.kept(Ev.Book.get(ds, n)) : Maybe<&2, Bk.Def>}:
  %e : {E.Change.old(Nm.Trie.get(Bool, n, V.Names.of(_)), ds, n) == E.Def.kept(Ev.Book.get(ds, n)) : Maybe<&2, Bk.Def>}
  By.maybe(Bool, Nm.Trie.get(Bool, n, H.Known(ds)), m => @em: {H.Counted(Sl.Defs.count(ds, n)) == m : Maybe<&2, Bool>} -> {E.Change.old(m, ds, n) == E.Def.kept(Ev.Book.get(ds, n)) : Maybe<&2, Bk.Def>}, em => (%Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds, n), None{}, none_get(ds, n, H.none_there(ds, n, em))) : {None{} == E.Def.kept(_) : Maybe<&2, Bk.Def>}; {==}), _ => em => Equal.cong(Maybe<Bk.Def>, Maybe<&2, Bk.Def>, d => E.Def.kept(d), E.Book.find(ds, n), Ev.Book.get(ds, n), find_is(ds, n)))(Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, n, H.Known(ds)), H.Counted(Sl.Defs.count(ds, n)), H.counted(ds, n)))

# The new instance
# ----------------

def some_none(-G: Type, c: Nat, h: {H.Counted(1n+c) == None{} : Maybe<&2, Bool>}) -> G:
  match c:
    case 0n:
      K.ft(G, Equal.cong(Maybe<&2, Bool>, Bool, m => Maybe.is_some(&2, Bool, m), Some{False{}}, None{}, h))
    case 1n+_:
      K.ft(G, Equal.cong(Maybe<&2, Bool>, Bool, m => Maybe.is_some(&2, Bool, m), Some{True{}}, None{}, h))

def zero_two(-G: Type, b: Bool, c: Nat, h: {H.Counted(Sl.Defs.count.if(b, c)) == None{} : Maybe<&2, Bool>}, go: {b == False{} : Bool} -> {H.Counted(c) == None{} : Maybe<&2, Bool>} -> G) -> G:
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
  Equal.cong(Defs(), D.Instance, x => D.Instance{x, Sl.Names.put(open, L.Def.name(d), is_open)}, E.Defs.put(m, ds, d), Sl.Defs.put(ds, d), (%em : {E.Defs.put(_, ds, d) == Sl.Defs.put(ds, d) : Defs()}; %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, L.Def.name(d), H.Known(ds)), H.Counted(Sl.Defs.count(ds, L.Def.name(d))), H.counted(ds, L.Def.name(d))) : {E.Defs.put(_, ds, d) == Sl.Defs.put(ds, d) : Defs()}; %{\{Bk.Def: _ => _ => _ => _ => {==}; \{}} : @d2: Bk.Def -> {Sl.Defs.put.at(Nat.is_gt(Sl.Defs.count(ds, L.Def.name(d2)), 1n), ds, d2) == Sl.Defs.put(ds, d2) : Defs()}}(d) : {E.Defs.put(H.Counted(Sl.Defs.count(ds, L.Def.name(d))), ds, d) == _ : Defs()}; put_if(Sl.Defs.count(ds, L.Def.name(d)), ds, d, {==})))

def change_drop(+ds: Defs(), +open: R.Names(), +k: R.Name()) -> {D.Instance{E.Defs.drop(ds, k), Sl.Names.drop(open, k)} == D.Instance{Sl.Defs.drop(ds, [k]), Sl.Names.drop(open, k)} : D.Instance}:
  Equal.cong(Defs(), D.Instance, x => D.Instance{x, Sl.Names.drop(open, k)}, E.Defs.drop(ds, k), Sl.Defs.drop(ds, [k]), drop_is(ds, k))

# the edit makes the instance that the laws ask for
def change_is(m: Maybe<&2, Bool>, i: D.Instance, c: Sl.Change, em: {Nm.Trie.get(Bool, Sl.Change.name(c), H.Known(Sl.Instance.book(i))) == m : Maybe<&2, Bool>}) -> {E.Instance.change(m, i, E.Change.seen(m, c)) == Sl.Instance.change(i, E.Change.seen(m, c)) : D.Instance}:
  match m i c:
    case Some{+b} D.Instance{+ds, +open} Sl.Change.put{+d, +is_open}:
      change_put(m, ds, open, d, is_open, em)
    case None{} D.Instance{+ds, +open} Sl.Change.put{+d, +is_open}:
      change_put(m, ds, open, d, is_open, em)
    case Some{+b} D.Instance{+ds, +open} Sl.Change.before{+d, _, +is_open}:
      change_put(m, ds, open, d, is_open, em)
    case None{} D.Instance{+ds, +open} Sl.Change.before{+d, +at, +is_open}:
      Equal.cong(Defs(), D.Instance, x => D.Instance{x, Sl.Names.put(open, L.Def.name(d), is_open)}, E.Defs.before(ds, d, at), Sl.Defs.insert(Sl.Defs.count(ds, L.Def.name(d)), ds, d, at), By.nat(Sl.Defs.count(ds, L.Def.name(d)), n => @h: {H.Counted(n) == None{} : Maybe<&2, Bool>} -> {E.Defs.before(ds, d, at) == Sl.Defs.insert(n, ds, d, at) : Defs()}, h => before_is(ds, d, at), c2 => h => some_none({E.Defs.before(ds, d, at) == Sl.Defs.insert(1n+c2, ds, d, at) : Defs()}, c2, h))((%H.counted(ds, L.Def.name(d)) : {_ == None{} : Maybe<&2, Bool>}; em)))
    case Some{_} D.Instance{+ds, +open} Sl.Change.drop{+k}:
      change_drop(ds, open, k)
    case None{} D.Instance{+ds, +open} Sl.Change.drop{+k}:
      change_drop(ds, open, k)
