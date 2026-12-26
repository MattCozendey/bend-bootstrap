import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Incremental/Engine/proofs/same.bend as Ps
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../laws.bend as L
import ../rest.bend as Y
import ../ones.bend as O
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./heads_typed.bend as Hd
import ./edit_refs.bend as R
import ./edit_fill.bend as Fl
import ./ones_known.bend as Ok
import ./solver_hints.bend as H
import ./solver_named.bend as Bo
import ./solver_reach.bend as Re
import ./solver_shelf.bend as Sf

# The 1s of small books over a change
# ===================================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Small() -> Data:
  Nm.Trie<Bool>

def World() -> Data:
  List<&2, Bk.Term>

# A small book is a part of the defs of its names
# -----------------------------------------------

def put_cong(m: Maybe<&2, Bool>, -k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -a: Defs(), -r: Defs(), h: {a == r : Defs()}) -> {Sp.Small.put(m, k, T, v, o, a) == Sp.Small.put(m, k, T, v, o, r) : Defs()}:
  Equal.cong(Defs(), Defs(), x => Sp.Small.put(m, k, T, v, o, x), a, r, h)

def keep_put(m: Maybe<&2, Bool>, b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +a: Defs(), +r: Defs(), +s: Small(), +ks: Names(), +em: {Nm.Trie.get(Bool, k, s) == m : Maybe<&2, Bool>}, eb: {Th.Names.has(ks, k) == b : Bool},
  h: {Th.Names.within(Sl.Defs.names(Sp.Small.put(m, k, T, v, o, r)), ks) == True{} : Bool}, go: {Th.Names.within(Sl.Defs.names(r), ks) == True{} : Bool} -> {Sp.Small.defs(a, s) == r : Defs()}) ->
  {Sp.Small.defs(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, a), s) == Sp.Small.put(m, k, T, v, o, r) : Defs()}:
  match m b:
    case None{} True{}:
      %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, s), None{}, em) : {Sp.Small.put(_, k, T, v, o, Sp.Small.defs(a, s)) == r : Defs()}
      go(h)
    case None{} False{}:
      go(h)
    case Some{True{}} True{}:
      %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, s), Some{True{}}, em) : {Sp.Small.put(_, k, T, v, o, Sp.Small.defs(a, s)) == Con{Bk.Def{k, T, v, o}, r} : Defs()}
      put_cong(Some{True{}}, k, T, v, o, Sp.Small.defs(a, s), r, go(K.and.r(Th.Names.has(ks, k), Th.Names.within(Sl.Defs.names(r), ks), h)))
    case Some{False{}} True{}:
      %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, s), Some{False{}}, em) : {Sp.Small.put(_, k, T, v, o, Sp.Small.defs(a, s)) == Con{Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, r} : Defs()}
      put_cong(Some{False{}}, k, T, v, o, Sp.Small.defs(a, s), r, go(K.and.r(Th.Names.has(ks, k), Th.Names.within(Sl.Defs.names(r), ks), h)))
    case Some{True{}} False{}:
      K.ff({Sp.Small.defs(a, s) == Con{Bk.Def{k, T, v, o}, r} : Defs()}, (%eb : {_ == True{} : Bool}; K.and.l(Th.Names.has(ks, k), Th.Names.within(Sl.Defs.names(r), ks), h)))
    case Some{False{}} False{}:
      K.ff({Sp.Small.defs(a, s) == Con{Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, r} : Defs()}, (%eb : {_ == True{} : Bool}; K.and.l(Th.Names.has(ks, k), Th.Names.within(Sl.Defs.names(r), ks), h)))

def small_keep(ds: Defs(), +ks: Names(), +s: Small(), h: {Th.Names.within(Ok.Js(ds, s), ks) == True{} : Bool}) -> {Sp.Small.defs(D.Defs.keep(ds, ks), s) == Sp.Small.defs(ds, s) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      keep_put(Nm.Trie.get(Bool, k, s), Th.Names.has(ks, k), k, T, v, o, D.Defs.keep(r, ks), Sp.Small.defs(r, s), s, ks, {==}, {==}, h, x => small_keep(r, ks, s, x))

# n is no name of the small book
def not_js(+ds: Defs(), +s: Small(), +n: Name(), h: {Y.Marks.has(n, s) == False{} : Bool}) -> {Th.Names.has(Ok.Js(ds, s), n) == False{} : Bool}:
  Equal.trans(Bool, Th.Names.has(Ok.Js(ds, s), n), Bool.and(Th.Names.has(Sl.Defs.names(ds), n), Y.Marks.has(n, s)), False{}, Ok.js_has(ds, s, n),
    (%Equal.sym(Bool, Y.Marks.has(n, s), False{}, h) : {Bool.and(Th.Names.has(Sl.Defs.names(ds), n), _) == False{} : Bool}; Equal.sym(Bool, False{}, Bool.and(Th.Names.has(Sl.Defs.names(ds), n), False{}), Ok.and_false(Th.Names.has(Sl.Defs.names(ds), n)))))

def none_marked(-s: Small(), +n: Name(), h: {Nm.Trie.get(Bool, n, s) == None{} : Maybe<&2, Bool>}) -> {Y.Marks.has(n, s) == False{} : Bool}:
  Equal.cong(Maybe<&2, Bool>, Bool, x => Maybe.is_some(&2, Bool, x), Nm.Trie.get(Bool, n, s), None{}, h)

# a change of a def that is not in the small book leaves it as it is
def small_other(+i: S.Instance, +w: World(), +c: Sl.Change, +s: Small(), +h: {Nm.Trie.get(Bool, Sl.Change.name(c), s) == None{} : Maybe<&2, Bool>}, +e: Fl.Fits(Sl.Instance.open(i), w)) ->
  {Sp.Small.defs(D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c)), s) == Sp.Small.defs(D.Instance.fill(i, w), s) : Defs()}:
  +a = D.Instance.fill(i, w)
  +b = D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c))
  +ja = Ok.Js(a, s)
  +jb = Ok.Js(b, s)
  +ks = Re.Join(ja, jb)
  +n = Sl.Change.name(c)
  +hm = none_marked(s, n, h)
  +hn : {Th.Names.has(ks, n) == False{} : Bool} = Equal.trans(Bool, Th.Names.has(ks, n), Bool.or(Th.Names.has(ja, n), Th.Names.has(jb, n)), False{}, Sf.join_or(ja, jb, n), R.or_no(Th.Names.has(ja, n), Th.Names.has(jb, n), not_js(a, s, n, hm), not_js(b, s, n, hm)))
  Equal.trans(Defs(), Sp.Small.defs(b, s), Sp.Small.defs(D.Defs.keep(a, ks), s), Sp.Small.defs(a, s),
    (%Fl.change_keep(i, w, c, ks, hn, e) : {Sp.Small.defs(b, s) == Sp.Small.defs(_, s) : Defs()};
      Equal.sym(Defs(), Sp.Small.defs(D.Defs.keep(b, ks), s), Sp.Small.defs(b, s), small_keep(b, ks, s, Re.in_join_r(jb, ja, jb, Pb.within_self(jb))))),
    small_keep(a, ks, s, Re.in_join_l(ja, ja, jb, Pb.within_self(ja))))

# How many defs have a name
# -------------------------

def count_step(b: Bool, +k: Name(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +a: Defs(), +r: Defs(), +eb: {Sd.Name.is_eq(k, n) == b : Bool}, ih: {Old.Defs.count(a, k) == Old.Defs.count(r, k) : Nat}) ->
  {Old.Defs.count(D.Defs.keep.if(Bool.or(b, False{}), Bk.Def{n, T, v, o}, a), k) == Old.Defs.count(Con{Bk.Def{n, T, v, o}, r}, k) : Nat}:
  match b:
    case True{}:
      Equal.cong(Nat, Nat, x => Old.Defs.count.if(Sd.Name.is_eq(n, k), x), Old.Defs.count(a, k), Old.Defs.count(r, k), ih)
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, Np.name.sym(k, n, eb)) : {Old.Defs.count(a, k) == Old.Defs.count.if(_, Old.Defs.count(r, k)) : Nat}
      ih

def count_keep(ds: Defs(), +k: Name()) -> {Old.Defs.count(D.Defs.keep(ds, [k]), k) == Old.Defs.count(ds, k) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      count_step(Sd.Name.is_eq(k, n), k, n, T, v, o, D.Defs.keep(r, [k]), r, {==}, count_keep(r, k))

def count_other(+i: S.Instance, +w: World(), +c: Sl.Change, +k: Name(), hn: {Sd.Name.is_eq(k, Sl.Change.name(c)) == False{} : Bool}, e: Fl.Fits(Sl.Instance.open(i), w)) ->
  {Old.Defs.count(D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c)), k) == Old.Defs.count(D.Instance.fill(i, w), k) : Nat}:
  +a = D.Instance.fill(i, w)
  +b = D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c))
  Equal.trans(Nat, Old.Defs.count(b, k), Old.Defs.count(D.Defs.keep(a, [k]), k), Old.Defs.count(a, k),
    (%Fl.change_keep(i, w, c, [k], R.or_no(Sd.Name.is_eq(k, Sl.Change.name(c)), False{}, hn, {==}), e) : {Old.Defs.count(b, k) == Old.Defs.count(_, k) : Nat};
      Equal.sym(Nat, Old.Defs.count(D.Defs.keep(b, [k]), k), Old.Defs.count(b, k), count_keep(b, k))),
    count_keep(a, k))

def Count(ks: Names(), +k: Name()) -> Nat:
  match ks:
    case Nil{}:
      0n
    case Con{n, rest}:
      Old.Defs.count.if(Sd.Name.is_eq(n, k), Count(rest, k))

def count_names(ds: Defs(), +k: Name()) -> {Old.Defs.count(ds, k) == Count(Sl.Defs.names(ds), k) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, T, v, o}, +r}:
      Equal.cong(Nat, Nat, x => Old.Defs.count.if(Sd.Name.is_eq(n, k), x), Old.Defs.count(r, k), Count(Sl.Defs.names(r), k), count_names(r, k))

def fill_names(ds: Defs(), +open: Names(), +w: World()) -> {Sl.Defs.names(D.Defs.fill(ds, open, w)) == Sl.Defs.names(ds) : Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, T, v, o}, +r}:
      Equal.cong(Names(), Names(), x => Con{n, x}, Sl.Defs.names(D.Defs.fill(r, open, w)), Sl.Defs.names(r), fill_names(r, open, w))

# a def in the place of the only one of its name leaves the names as they are
def swap_names_step(b: Bool, +d: Bk.Def, +old: Bk.Def, +rest: Defs(), eb: {Sd.Name.is_eq(L.Def.name(old), L.Def.name(d)) == b : Bool}, h: {Bool.or(b, Th.Names.has(Sl.Defs.names(rest), L.Def.name(d))) == True{} : Bool},
  ih: {Th.Names.has(Sl.Defs.names(rest), L.Def.name(d)) == True{} : Bool} -> {Sl.Defs.names(Old.Defs.swap(rest, d)) == Sl.Defs.names(rest) : R.Names()}) ->
  {Sl.Defs.names(Old.Defs.put.if(b, d, old, u => Old.Defs.swap(rest, d), rest)) == Sl.Defs.names(Con{old, rest}) : R.Names()}:
  match b d old:
    case True{} Bk.Def{+n, T, v, o} Bk.Def{+m, T2, v2, o2}:
      Equal.cong(R.Name(), R.Names(), x => Con{x, Sl.Defs.names(rest)}, n, m, Equal.sym(R.Name(), m, n, Np.name.eq(m, n, eb)))
    case False{} +d Bk.Def{+m, T2, v2, o2}:
      Equal.cong(R.Names(), R.Names(), x => Con{m, x}, Sl.Defs.names(Old.Defs.swap(rest, d)), Sl.Defs.names(rest), ih(h))

def swap_names(ds: Defs(), +n: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, h: {Th.Names.has(Sl.Defs.names(ds), n) == True{} : Bool}) -> {Sl.Defs.names(Old.Defs.swap(ds, Bk.Def{n, T, v, o})) == Sl.Defs.names(ds) : R.Names()}:
  match ds:
    case Nil{}:
      K.ff({[n] == Nil{} : R.Names()}, h)
    case Con{Bk.Def{+m, +T2, +v2, +o2}, +rest}:
      swap_names_step(Sd.Name.is_eq(m, n), Bk.Def{n, T, v, o}, Bk.Def{m, T2, v2, o2}, rest, {==}, h, x => swap_names(rest, n, T, v, o, x))

def is_twice(m: Maybe<&2, Bool>) -> Bool:
  match m:
    case Some{b}:
      b
    case None{}:
      False{}

def once_not(-G: Type, -b: Bool, h: {Some{True{}} == Some{False{}} : Maybe<&2, Bool>}) -> G:
  K.ft(G, Equal.cong(Maybe<&2, Bool>, Bool, m => is_twice(m), Some{True{}}, Some{False{}}, h))

def once_count(c: Nat, h: {H.Counted(c) == Some{False{}} : Maybe<&2, Bool>}) -> {Nat.is_gt(c, 1n) == False{} : Bool}:
  match c:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+p:
      once_not({Nat.is_gt(2n+p, 1n) == False{} : Bool}, True{}, h)

# the only def of the name n is not there twice, and it is there
def once_of(+ds: Defs(), +n: Name(), h: {Nm.Trie.get(Bool, n, H.Known(ds)) == Some{False{}} : Maybe<&2, Bool>}) -> {Nat.is_gt(Old.Defs.count(ds, n), 1n) == False{} : Bool}:
  once_count(Old.Defs.count(ds, n), (%H.counted(ds, n) : {_ == Some{False{}} : Maybe<&2, Bool>}; h))

def there_of(+ds: Defs(), +n: Name(), h: {Nm.Trie.get(Bool, n, H.Known(ds)) == Some{False{}} : Maybe<&2, Bool>}) -> {Th.Names.has(Sl.Defs.names(ds), n) == True{} : Bool}:
  %Bo.named(Sl.Defs.names(ds), n) : {_ == True{} : Bool}
  Equal.cong(Maybe<&2, Bool>, Bool, x => Maybe.is_some(&2, Bool, x), Nm.Trie.get(Bool, n, H.Known(ds)), Some{False{}}, h)

# A new body of a def that the small book has as a head
# -----------------------------------------------------

def cell(b: Bool, is_open: Bool, +open: Names(), +w: World(), +n: Name(), +x: Bk.Term, +s: Small(), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +a: Defs(), +r: Defs(), hs: {Nm.Trie.get(Bool, n, s) == Some{False{}} : Maybe<&2, Bool>}, e: Fl.Fits(open, w),
  +eb: {Sd.Name.is_eq(n, k) == b : Bool}, ih: {a == r : Defs()}) ->
  {Sp.Small.put(Nm.Trie.get(Bool, k, s), k, T, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), k, v), o, a) == Sp.Small.put(Nm.Trie.get(Bool, k, s), k, T, D.World.body(open, w, k, v), o, r) : Defs()}:
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, s), Some{False{}}, (%Np.name.eq(n, k, eb) : {Nm.Trie.get(Bool, _, s) == Some{False{}} : Maybe<&2, Bool>}; hs)) :
        {Sp.Small.put(_, k, T, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), k, v), o, a) == Sp.Small.put(_, k, T, D.World.body(open, w, k, v), o, r) : Defs()}
      put_cong(Some{False{}}, k, T, v, o, a, r, ih)
    case False{}:
      %Fl.body_after(is_open, open, w, n, x, k, v, eb, e) :
        {Sp.Small.put(Nm.Trie.get(Bool, k, s), k, T, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), k, v), o, a) == Sp.Small.put(Nm.Trie.get(Bool, k, s), k, T, _, o, r) : Defs()}
      put_cong(Nm.Trie.get(Bool, k, s), k, T, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), k, v), o, a, r, ih)

def Same(is_open: Bool, +open: Names(), +w: World(), +n: Name(), +x: Bk.Term, +s: Small(), after: Defs(), ds: Defs()) -> Data:
  {Sp.Small.defs(D.Defs.fill(after, Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x)), s) == Sp.Small.defs(D.Defs.fill(ds, open, w), s) : Defs()}

def same_all(ds: Defs(), +is_open: Bool, +open: Names(), +w: World(), +n: Name(), +x: Bk.Term, +s: Small(), +hs: {Nm.Trie.get(Bool, n, s) == Some{False{}} : Maybe<&2, Bool>}, +e: Fl.Fits(open, w)) -> Same(is_open, open, w, n, x, s, ds, ds):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      cell(Sd.Name.is_eq(n, k), is_open, open, w, n, x, s, k, T, v, o, Sp.Small.defs(D.Defs.fill(r, Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x)), s), Sp.Small.defs(D.Defs.fill(r, open, w), s), hs, e, {==}, same_all(r, is_open, open, w, n, x, s, hs, e))

def swap_step(b: Bool, +n: Name(), +Tn: Bk.Term, +vn: Bk.Term, +on: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Defs(), +is_open: Bool, +open: Names(), +w: World(), +x: Bk.Term, +s: Small(),
  +hs: {Nm.Trie.get(Bool, n, s) == Some{False{}} : Maybe<&2, Bool>}, +e: Fl.Fits(open, w), +eb: {Sd.Name.is_eq(k, n) == b : Bool},
  ht: {E.Type.is_same(Ev.Book.get.if(b, Bk.Def{k, T, D.World.body(open, w, k, v), o}, Ev.Book.get(D.Defs.fill(r, open, w), n)), Tn) == True{} : Bool},
  go: {E.Type.is_same(Ev.Book.get(D.Defs.fill(r, open, w), n), Tn) == True{} : Bool} -> Same(is_open, open, w, n, x, s, Old.Defs.swap(r, Bk.Def{n, Tn, vn, on}), r)) ->
  Same(is_open, open, w, n, x, s, Old.Defs.put.if(b, Bk.Def{n, Tn, vn, on}, Bk.Def{k, T, v, o}, u => Old.Defs.swap(r, Bk.Def{n, Tn, vn, on}), r), Con{Bk.Def{k, T, v, o}, r}):
  match b:
    case True{}:
      +new = Sp.Small.defs(D.Defs.fill(r, Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x)), s)
      +old = Sp.Small.defs(D.Defs.fill(r, open, w), s)
      %Equal.sym(Name(), k, n, Np.name.eq(k, n, eb)) : {Sp.Small.put(Nm.Trie.get(Bool, n, s), n, Tn, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, vn), on, new) == Sp.Small.put(Nm.Trie.get(Bool, _, s), _, T, D.World.body(open, w, _, v), o, old) : Defs()}
      %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, n, s), Some{False{}}, hs) : {Sp.Small.put(_, n, Tn, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, vn), on, new) == Sp.Small.put(_, n, T, D.World.body(open, w, n, v), o, old) : Defs()}
      %Equal.sym(Bk.Term, T, Tn, Ps.term.eq(T, Tn, ht)) : {Con{Bk.Def{n, Tn, Bk.Term.Ref{n}, True{}}, new} == Con{Bk.Def{n, _, Bk.Term.Ref{n}, True{}}, old} : Defs()}
      put_cong(Some{False{}}, n, Tn, vn, on, new, old, same_all(r, is_open, open, w, n, x, s, hs, e))
    case False{}:
      cell(Sd.Name.is_eq(n, k), is_open, open, w, n, x, s, k, T, v, o, Sp.Small.defs(D.Defs.fill(Old.Defs.swap(r, Bk.Def{n, Tn, vn, on}), Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x)), s), Sp.Small.defs(D.Defs.fill(r, open, w), s), hs, e, {==}, go(ht))

def small_swap(ds: Defs(), +n: Name(), +Tn: Bk.Term, +vn: Bk.Term, +on: Bool, +is_open: Bool, +open: Names(), +w: World(), +x: Bk.Term, +s: Small(), +hs: {Nm.Trie.get(Bool, n, s) == Some{False{}} : Maybe<&2, Bool>}, +e: Fl.Fits(open, w),
  ht: {E.Type.is_same(Ev.Book.get(D.Defs.fill(ds, open, w), n), Tn) == True{} : Bool}) -> Same(is_open, open, w, n, x, s, Old.Defs.swap(ds, Bk.Def{n, Tn, vn, on}), ds):
  match ds:
    case Nil{}:
      K.ff(Same(is_open, open, w, n, x, s, [Bk.Def{n, Tn, vn, on}], Nil{}), ht)
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      swap_step(Sd.Name.is_eq(k, n), n, Tn, vn, on, k, T, v, o, r, is_open, open, w, x, s, hs, e, {==}, ht, h => small_swap(r, n, Tn, vn, on, is_open, open, w, x, s, hs, e, h))

# The change
# ----------

def After(+i: S.Instance, +w: World(), +c: Sl.Change) -> Defs():
  D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c))

def Typed(+i: S.Instance, +w: World(), +c: Sl.Change, m: Maybe<&2, Bool>) -> Bool:
  E.Change.is_typed(m, c, D.Instance.fill(i, w))

# the two things that a 1 needs
type Moved<-a: Defs(), -b: Defs(), -k: Name(), -s: Small()> is Data:
  Moved{e: {Sp.Small.defs(b, s) == Sp.Small.defs(a, s) : Defs()}, c: {Old.Defs.count(b, k) == Old.Defs.count(a, k) : Nat}}

def put_once(twice: Bool, +ds: Defs(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +is_open: Bool, +open: Names(), +w: World(), +x: Bk.Term, +s: Small(), +k: Name(), ht2: {twice == False{} : Bool}, +hn: {Th.Names.has(Sl.Defs.names(ds), n) == True{} : Bool},
  hs: {Nm.Trie.get(Bool, n, s) == Some{False{}} : Maybe<&2, Bool>}, e: Fl.Fits(open, w), ht: {E.Type.is_same(Ev.Book.get(D.Defs.fill(ds, open, w), n), T) == True{} : Bool}) ->
  Moved<D.Defs.fill(ds, open, w), D.Defs.fill(Old.Defs.put.at(twice, ds, Bk.Def{n, T, v, o}), Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x)), k, s>:
  match twice:
    case True{}:
      K.ft(Moved<D.Defs.fill(ds, open, w), D.Defs.fill(Old.Defs.put.at(True{}, ds, Bk.Def{n, T, v, o}), Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x)), k, s>, ht2)
    case False{}:
      +new = Old.Defs.swap(ds, Bk.Def{n, T, v, o})
      +o2 = Sl.Names.put(open, n, is_open)
      +w2 = Fl.After(is_open, open, w, n, x)
      Moved{small_swap(ds, n, T, v, o, is_open, open, w, x, s, hs, e, ht),
        Equal.trans(Nat, Old.Defs.count(D.Defs.fill(new, o2, w2), k), Count(Sl.Defs.names(D.Defs.fill(new, o2, w2)), k), Old.Defs.count(D.Defs.fill(ds, open, w), k), count_names(D.Defs.fill(new, o2, w2), k),
          (%Equal.sym(Names(), Sl.Defs.names(D.Defs.fill(new, o2, w2)), Sl.Defs.names(ds), Equal.trans(Names(), Sl.Defs.names(D.Defs.fill(new, o2, w2)), Sl.Defs.names(new), Sl.Defs.names(ds), fill_names(new, o2, w2), swap_names(ds, n, T, v, o, hn))) : {Count(_, k) == Old.Defs.count(D.Defs.fill(ds, open, w), k) : Nat}
            %fill_names(ds, open, w) : {Count(_, k) == Old.Defs.count(D.Defs.fill(ds, open, w), k) : Nat}
            Equal.sym(Nat, Old.Defs.count(D.Defs.fill(ds, open, w), k), Count(Sl.Defs.names(D.Defs.fill(ds, open, w)), k), count_names(D.Defs.fill(ds, open, w), k))))}

def typed_moved(m: Maybe<&2, Bool>, i: S.Instance, +w: World(), c: Sl.Change, +s: Small(), +k: Name(), +em: {Nm.Trie.get(Bool, Sl.Change.name(c), H.Known(Old.Instance.book(i))) == m : Maybe<&2, Bool>}, hs: {Nm.Trie.get(Bool, Sl.Change.name(c), s) == Some{False{}} : Maybe<&2, Bool>},
  e: Fl.Fits(Sl.Instance.open(i), w), ht: {Typed(i, w, c, m) == True{} : Bool}) -> Moved<D.Instance.fill(i, w), After(i, w, c), k, s>:
  match m i c:
    case Some{False{}} S.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, True{}}:
      put_once(Nat.is_gt(Old.Defs.count(ds, n), 1n), ds, n, T, v, o, True{}, open, w, V.Given.body(Ev.Book.get(Old.Defs.put(ds, Bk.Def{n, T, v, o}), n)), s, k, once_of(ds, n, em), there_of(ds, n, em), hs, e, ht)
    case Some{False{}} S.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, False{}}:
      put_once(Nat.is_gt(Old.Defs.count(ds, n), 1n), ds, n, T, v, o, False{}, open, w, v, s, k, once_of(ds, n, em), there_of(ds, n, em), hs, e, ht)
    case Some{False{}} i Sl.Change.before{d, at, is_open}:
      K.ff(Moved<D.Instance.fill(i, w), After(i, w, Sl.Change.before{d, at, is_open}), k, s>, ht)
    case Some{False{}} i Sl.Change.drop{n}:
      K.ff(Moved<D.Instance.fill(i, w), After(i, w, Sl.Change.drop{n}), k, s>, ht)
    case Some{True{}} i c:
      K.ff(Moved<D.Instance.fill(i, w), After(i, w, c), k, s>, ht)
    case None{} i c:
      K.ff(Moved<D.Instance.fill(i, w), After(i, w, c), k, s>, ht)

def apart(b: Bool, +k: Name(), +n: Name(), -s: Small(), eb: {Sd.Name.is_eq(k, n) == b : Bool}, hk: {Y.Marks.has(k, s) == True{} : Bool}, hn: {Y.Marks.has(n, s) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      %hk : {_ == False{} : Bool}
      %Equal.sym(Name(), k, n, Np.name.eq(k, n, eb)) : {Y.Marks.has(_, s) == False{} : Bool}
      hn
    case False{}:
      {==}

def moved(m: Maybe<&2, Bool>, typed: Bool, +i: S.Instance, +w: World(), +c: Sl.Change, +s: Small(), +k: Name(), +em: {Nm.Trie.get(Bool, Sl.Change.name(c), s) == m : Maybe<&2, Bool>}, et: {Typed(i, w, c, Nm.Trie.get(Bool, Sl.Change.name(c), H.Known(Old.Instance.book(i)))) == typed : Bool},
  hk: {Y.Marks.has(k, s) == True{} : Bool}, +e: Fl.Fits(Sl.Instance.open(i), w), h: {O.Small.stays(m, typed) == True{} : Bool}) -> Moved<D.Instance.fill(i, w), After(i, w, c), k, s>:
  match m typed:
    case None{} _:
      Moved{small_other(i, w, c, s, em, e), count_other(i, w, c, k, apart(Sd.Name.is_eq(k, Sl.Change.name(c)), k, Sl.Change.name(c), s, {==}, hk, none_marked(s, Sl.Change.name(c), em)), e)}
    case Some{False{}} True{}:
      typed_moved(Nm.Trie.get(Bool, Sl.Change.name(c), H.Known(Old.Instance.book(i))), i, w, c, s, k, {==}, em, e, et)
    case Some{True{}} True{}:
      K.ff(Moved<D.Instance.fill(i, w), After(i, w, c), k, s>, h)
    case Some{_} False{}:
      K.ff(Moved<D.Instance.fill(i, w), After(i, w, c), k, s>, h)

# the 1 stands after the change
def stood(-a: Defs(), -b: Defs(), -k: Name(), -s: Small(), x: Sp.Stood<a, k, s>, y: Moved<a, b, k, s>) -> Sp.Stood<b, k, s>:
  match x y:
    case Sp.Stood{+bs, +j, +ks, f, at, hk, small, closed, once} Moved{es, ec}:
      Sp.Stood{bs, j, ks, f, at, hk, (%Equal.sym(Defs(), Sp.Small.defs(b, s), Sp.Small.defs(a, s), es) : Hd.Heads(D.Defs.keep(bs, ks), _); small), closed, Equal.trans(Nat, Old.Defs.count(b, k), Old.Defs.count(a, k), 1n, ec, once)}

def one_step(b: Bool, +shown: List<&2, Name()>, +i: S.Instance, +w: World(), +c: Sl.Change, +s: Small(), +k: Name(), +typed: Bool, et: {Typed(i, w, c, Nm.Trie.get(Bool, Sl.Change.name(c), H.Known(Old.Instance.book(i)))) == typed : Bool}, e: Fl.Fits(Sl.Instance.open(i), w),
  eb: {O.Small.stays(Nm.Trie.get(Bool, Sl.Change.name(c), s), typed) == b : Bool}, +x: Sp.Stood<D.Instance.fill(i, w), k, s>) -> Sp.One.Ok(After(i, w, c), k, Some{O.One{s, shown, b}}):
  match b:
    case True{}:
      stood(D.Instance.fill(i, w), After(i, w, c), k, s, x, moved(Nm.Trie.get(Bool, Sl.Change.name(c), s), typed, i, w, c, s, k, {==}, et, Ok.stood_marked(D.Instance.fill(i, w), k, s, x), e, eb))
    case False{}:
      Unit{}

def one_after(o: Maybe<&2, O.One>, +i: S.Instance, +w: World(), +c: Sl.Change, +k: Name(), +typed: Bool, et: {Typed(i, w, c, Nm.Trie.get(Bool, Sl.Change.name(c), H.Known(Old.Instance.book(i)))) == typed : Bool}, e: Fl.Fits(Sl.Instance.open(i), w), x: Sp.One.Ok(D.Instance.fill(i, w), k, o)) ->
  Sp.One.Ok(After(i, w, c), k, O.One.change(o, Sl.Change.name(c), typed)):
  match o:
    case None{}:
      Unit{}
    case Some{O.One{+s, +shown, True{}}}:
      one_step(O.Small.stays(Nm.Trie.get(Bool, Sl.Change.name(c), s), typed), shown, i, w, c, s, k, typed, et, e, {==}, x)
    case Some{O.One{+s, _, False{}}}:
      Unit{}

def ones_after(ones: Nm.Trie<O.One>, +i: S.Instance, +w: World(), +c: Sl.Change, +typed: Bool, +et: {Typed(i, w, c, Nm.Trie.get(Bool, Sl.Change.name(c), H.Known(Old.Instance.book(i)))) == typed : Bool}, +e: Fl.Fits(Sl.Instance.open(i), w), ok: Sp.Ones.Ok(D.Instance.fill(i, w), ones)) ->
  Sp.Ones.Ok(After(i, w, c), O.Ones.change(ones, Sl.Change.name(c), typed)):
  match ones ok:
    case Nm.Trie.empty{} _:
      Unit{}
    case Nm.Trie.node{h, +k, +o, +lo, +hi} Sp.And{x, Sp.And{l, r}}:
      Sp.And{one_after(o, i, w, c, k, typed, et, e, x), Sp.And{ones_after(lo, i, w, c, typed, et, e, l), ones_after(hi, i, w, c, typed, et, e, r)}}
