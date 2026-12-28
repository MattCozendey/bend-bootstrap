import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Book/Same/proof.bend as Pe
import ../../spec.bend as D
import ../laws.bend as L
import ../rest.bend as Y
import ../ones.bend as O
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./heads_typed.bend as Hd
import ./sealed.bend as Se
import ./edit_refs.bend as R
import ./edit_fill.bend as Fl
import ./ones_known.bend as Ok
import ./solver_hints.bend as H
import ./solver_named.bend as Bo
import ./solver_reach.bend as Re
import ./solver_shelf.bend as Sf
import ../shelf.bend as Sh
import ./edit_users.bend as Eu
import ./edit_left.bend as Lf
import ./part_known.bend as Pk
import ./solver_names.bend as Ns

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
def small_other(+i: D.Instance, +w: World(), +c: Sl.Change, +s: Small(), +h: {Nm.Trie.get(Bool, Sl.Change.name(c), s) == None{} : Maybe<&2, Bool>}, +e: Fl.Fits(Sl.Instance.open(i), w)) ->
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

def count_step(b: Bool, +k: Name(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +a: Defs(), +r: Defs(), +eb: {Sd.Name.is_eq(k, n) == b : Bool}, ih: {Sl.Defs.count(a, k) == Sl.Defs.count(r, k) : Nat}) ->
  {Sl.Defs.count(D.Defs.keep.if(Bool.or(b, False{}), Bk.Def{n, T, v, o}, a), k) == Sl.Defs.count(Con{Bk.Def{n, T, v, o}, r}, k) : Nat}:
  match b:
    case True{}:
      Equal.cong(Nat, Nat, x => Sl.Defs.count.if(Sd.Name.is_eq(n, k), x), Sl.Defs.count(a, k), Sl.Defs.count(r, k), ih)
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, Np.name.sym(k, n, eb)) : {Sl.Defs.count(a, k) == Sl.Defs.count.if(_, Sl.Defs.count(r, k)) : Nat}
      ih

def count_keep(ds: Defs(), +k: Name()) -> {Sl.Defs.count(D.Defs.keep(ds, [k]), k) == Sl.Defs.count(ds, k) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      count_step(Sd.Name.is_eq(k, n), k, n, T, v, o, D.Defs.keep(r, [k]), r, {==}, count_keep(r, k))

def count_other(+i: D.Instance, +w: World(), +c: Sl.Change, +k: Name(), hn: {Sd.Name.is_eq(k, Sl.Change.name(c)) == False{} : Bool}, e: Fl.Fits(Sl.Instance.open(i), w)) ->
  {Sl.Defs.count(D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c)), k) == Sl.Defs.count(D.Instance.fill(i, w), k) : Nat}:
  +a = D.Instance.fill(i, w)
  +b = D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c))
  Equal.trans(Nat, Sl.Defs.count(b, k), Sl.Defs.count(D.Defs.keep(a, [k]), k), Sl.Defs.count(a, k),
    (%Fl.change_keep(i, w, c, [k], R.or_no(Sd.Name.is_eq(k, Sl.Change.name(c)), False{}, hn, {==}), e) : {Sl.Defs.count(b, k) == Sl.Defs.count(_, k) : Nat};
      Equal.sym(Nat, Sl.Defs.count(D.Defs.keep(b, [k]), k), Sl.Defs.count(b, k), count_keep(b, k))),
    count_keep(a, k))

def Count(ks: Names(), +k: Name()) -> Nat:
  match ks:
    case Nil{}:
      0n
    case Con{n, rest}:
      Sl.Defs.count.if(Sd.Name.is_eq(n, k), Count(rest, k))

def count_names(ds: Defs(), +k: Name()) -> {Sl.Defs.count(ds, k) == Count(Sl.Defs.names(ds), k) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, T, v, o}, +r}:
      Equal.cong(Nat, Nat, x => Sl.Defs.count.if(Sd.Name.is_eq(n, k), x), Sl.Defs.count(r, k), Count(Sl.Defs.names(r), k), count_names(r, k))

def fill_names(ds: Defs(), +open: Names(), +w: World()) -> {Sl.Defs.names(D.Defs.fill(ds, open, w)) == Sl.Defs.names(ds) : Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, T, v, o}, +r}:
      Equal.cong(Names(), Names(), x => Con{n, x}, Sl.Defs.names(D.Defs.fill(r, open, w)), Sl.Defs.names(r), fill_names(r, open, w))

# a def in the place of the only one of its name leaves the names as they are
def swap_names_step(b: Bool, +d: Bk.Def, +old: Bk.Def, +rest: Defs(), eb: {Sd.Name.is_eq(L.Def.name(old), L.Def.name(d)) == b : Bool}, h: {Bool.or(b, Th.Names.has(Sl.Defs.names(rest), L.Def.name(d))) == True{} : Bool},
  ih: {Th.Names.has(Sl.Defs.names(rest), L.Def.name(d)) == True{} : Bool} -> {Sl.Defs.names(Sl.Defs.swap(rest, d)) == Sl.Defs.names(rest) : R.Names()}) ->
  {Sl.Defs.names(Sl.Defs.put.if(b, d, old, u => Sl.Defs.swap(rest, d), rest)) == Sl.Defs.names(Con{old, rest}) : R.Names()}:
  match b d old:
    case True{} Bk.Def{+n, T, v, o} Bk.Def{+m, T2, v2, o2}:
      Equal.cong(R.Name(), R.Names(), x => Con{x, Sl.Defs.names(rest)}, n, m, Equal.sym(R.Name(), m, n, Np.name.eq(m, n, eb)))
    case False{} +d Bk.Def{+m, T2, v2, o2}:
      Equal.cong(R.Names(), R.Names(), x => Con{m, x}, Sl.Defs.names(Sl.Defs.swap(rest, d)), Sl.Defs.names(rest), ih(h))

def swap_names(ds: Defs(), +n: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, h: {Th.Names.has(Sl.Defs.names(ds), n) == True{} : Bool}) -> {Sl.Defs.names(Sl.Defs.swap(ds, Bk.Def{n, T, v, o})) == Sl.Defs.names(ds) : R.Names()}:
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
def once_of(+ds: Defs(), +n: Name(), h: {Nm.Trie.get(Bool, n, H.Known(ds)) == Some{False{}} : Maybe<&2, Bool>}) -> {Nat.is_gt(Sl.Defs.count(ds, n), 1n) == False{} : Bool}:
  once_count(Sl.Defs.count(ds, n), (%H.counted(ds, n) : {_ == Some{False{}} : Maybe<&2, Bool>}; h))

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
  ht: {E.Type.is_same(E.Def.kept(Ev.Book.get.if(b, Bk.Def{k, T, D.World.body(open, w, k, v), o}, Ev.Book.get(D.Defs.fill(r, open, w), n))), Tn) == True{} : Bool},
  go: {E.Type.is_same(E.Def.kept(Ev.Book.get(D.Defs.fill(r, open, w), n)), Tn) == True{} : Bool} -> Same(is_open, open, w, n, x, s, Sl.Defs.swap(r, Bk.Def{n, Tn, vn, on}), r)) ->
  Same(is_open, open, w, n, x, s, Sl.Defs.put.if(b, Bk.Def{n, Tn, vn, on}, Bk.Def{k, T, v, o}, u => Sl.Defs.swap(r, Bk.Def{n, Tn, vn, on}), r), Con{Bk.Def{k, T, v, o}, r}):
  match b:
    case True{}:
      +new = Sp.Small.defs(D.Defs.fill(r, Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x)), s)
      +old = Sp.Small.defs(D.Defs.fill(r, open, w), s)
      %Equal.sym(Name(), k, n, Np.name.eq(k, n, eb)) : {Sp.Small.put(Nm.Trie.get(Bool, n, s), n, Tn, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, vn), on, new) == Sp.Small.put(Nm.Trie.get(Bool, _, s), _, T, D.World.body(open, w, _, v), o, old) : Defs()}
      %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, n, s), Some{False{}}, hs) : {Sp.Small.put(_, n, Tn, D.World.body(Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x), n, vn), on, new) == Sp.Small.put(_, n, T, D.World.body(open, w, n, v), o, old) : Defs()}
      %Equal.sym(Bk.Term, T, Tn, Pe.term.eq(T, Tn, ht)) : {Con{Bk.Def{n, Tn, Bk.Term.Ref{n}, True{}}, new} == Con{Bk.Def{n, _, Bk.Term.Ref{n}, True{}}, old} : Defs()}
      put_cong(Some{False{}}, n, Tn, vn, on, new, old, same_all(r, is_open, open, w, n, x, s, hs, e))
    case False{}:
      cell(Sd.Name.is_eq(n, k), is_open, open, w, n, x, s, k, T, v, o, Sp.Small.defs(D.Defs.fill(Sl.Defs.swap(r, Bk.Def{n, Tn, vn, on}), Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x)), s), Sp.Small.defs(D.Defs.fill(r, open, w), s), hs, e, {==}, go(ht))

def small_swap(ds: Defs(), +n: Name(), +Tn: Bk.Term, +vn: Bk.Term, +on: Bool, +is_open: Bool, +open: Names(), +w: World(), +x: Bk.Term, +s: Small(), +hs: {Nm.Trie.get(Bool, n, s) == Some{False{}} : Maybe<&2, Bool>}, +e: Fl.Fits(open, w),
  ht: {E.Type.is_same(E.Def.kept(Ev.Book.get(D.Defs.fill(ds, open, w), n)), Tn) == True{} : Bool}) -> Same(is_open, open, w, n, x, s, Sl.Defs.swap(ds, Bk.Def{n, Tn, vn, on}), ds):
  match ds:
    case Nil{}:
      K.ff(Same(is_open, open, w, n, x, s, [Bk.Def{n, Tn, vn, on}], Nil{}), ht)
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      swap_step(Sd.Name.is_eq(k, n), n, Tn, vn, on, k, T, v, o, r, is_open, open, w, x, s, hs, e, {==}, ht, h => small_swap(r, n, Tn, vn, on, is_open, open, w, x, s, hs, e, h))

# The change
# ----------

def After(+i: D.Instance, +w: World(), +c: Sl.Change) -> Defs():
  D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c))

def Typed(+i: D.Instance, +w: World(), +c: Sl.Change, m: Maybe<&2, Bool>) -> Bool:
  E.Change.is_typed(m, c, E.Def.kept(Ev.Book.get(D.Instance.fill(i, w), Sl.Change.name(c))))

# the two things that a 1 needs
type Moved<-a: Defs(), -b: Defs(), -k: Name(), -s: Small()> is Data:
  Moved{e: {Sp.Small.defs(b, s) == Sp.Small.defs(a, s) : Defs()}, c: {Sl.Defs.count(b, k) == Sl.Defs.count(a, k) : Nat}}

def put_once(twice: Bool, +ds: Defs(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +is_open: Bool, +open: Names(), +w: World(), +x: Bk.Term, +s: Small(), +k: Name(), ht2: {twice == False{} : Bool}, +hn: {Th.Names.has(Sl.Defs.names(ds), n) == True{} : Bool},
  hs: {Nm.Trie.get(Bool, n, s) == Some{False{}} : Maybe<&2, Bool>}, e: Fl.Fits(open, w), ht: {E.Type.is_same(E.Def.kept(Ev.Book.get(D.Defs.fill(ds, open, w), n)), T) == True{} : Bool}) ->
  Moved<D.Defs.fill(ds, open, w), D.Defs.fill(Sl.Defs.put.at(twice, ds, Bk.Def{n, T, v, o}), Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x)), k, s>:
  match twice:
    case True{}:
      K.ft(Moved<D.Defs.fill(ds, open, w), D.Defs.fill(Sl.Defs.put.at(True{}, ds, Bk.Def{n, T, v, o}), Sl.Names.put(open, n, is_open), Fl.After(is_open, open, w, n, x)), k, s>, ht2)
    case False{}:
      +new = Sl.Defs.swap(ds, Bk.Def{n, T, v, o})
      +o2 = Sl.Names.put(open, n, is_open)
      +w2 = Fl.After(is_open, open, w, n, x)
      Moved{small_swap(ds, n, T, v, o, is_open, open, w, x, s, hs, e, ht),
        Equal.trans(Nat, Sl.Defs.count(D.Defs.fill(new, o2, w2), k), Count(Sl.Defs.names(D.Defs.fill(new, o2, w2)), k), Sl.Defs.count(D.Defs.fill(ds, open, w), k), count_names(D.Defs.fill(new, o2, w2), k),
          (%Equal.sym(Names(), Sl.Defs.names(D.Defs.fill(new, o2, w2)), Sl.Defs.names(ds), Equal.trans(Names(), Sl.Defs.names(D.Defs.fill(new, o2, w2)), Sl.Defs.names(new), Sl.Defs.names(ds), fill_names(new, o2, w2), swap_names(ds, n, T, v, o, hn))) : {Count(_, k) == Sl.Defs.count(D.Defs.fill(ds, open, w), k) : Nat}
            %fill_names(ds, open, w) : {Count(_, k) == Sl.Defs.count(D.Defs.fill(ds, open, w), k) : Nat}
            Equal.sym(Nat, Sl.Defs.count(D.Defs.fill(ds, open, w), k), Count(Sl.Defs.names(D.Defs.fill(ds, open, w)), k), count_names(D.Defs.fill(ds, open, w), k))))}

def typed_moved(m: Maybe<&2, Bool>, i: D.Instance, +w: World(), c: Sl.Change, +s: Small(), +k: Name(), +em: {Nm.Trie.get(Bool, Sl.Change.name(c), H.Known(Sl.Instance.book(i))) == m : Maybe<&2, Bool>}, hs: {Nm.Trie.get(Bool, Sl.Change.name(c), s) == Some{False{}} : Maybe<&2, Bool>},
  e: Fl.Fits(Sl.Instance.open(i), w), ht: {Typed(i, w, c, m) == True{} : Bool}) -> Moved<D.Instance.fill(i, w), After(i, w, c), k, s>:
  match m i c:
    case Some{False{}} D.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, True{}}:
      put_once(Nat.is_gt(Sl.Defs.count(ds, n), 1n), ds, n, T, v, o, True{}, open, w, V.Given.body(Ev.Book.get(Sl.Defs.put(ds, Bk.Def{n, T, v, o}), n)), s, k, once_of(ds, n, em), there_of(ds, n, em), hs, e, ht)
    case Some{False{}} D.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, False{}}:
      put_once(Nat.is_gt(Sl.Defs.count(ds, n), 1n), ds, n, T, v, o, False{}, open, w, v, s, k, once_of(ds, n, em), there_of(ds, n, em), hs, e, ht)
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

def moved(m: Maybe<&2, Bool>, typed: Bool, +i: D.Instance, +w: World(), +c: Sl.Change, +s: Small(), +k: Name(), +em: {Nm.Trie.get(Bool, Sl.Change.name(c), s) == m : Maybe<&2, Bool>}, et: {Typed(i, w, c, Nm.Trie.get(Bool, Sl.Change.name(c), H.Known(Sl.Instance.book(i)))) == typed : Bool},
  hk: {Y.Marks.has(k, s) == True{} : Bool}, +e: Fl.Fits(Sl.Instance.open(i), w), h: {O.Small.stays(m, typed) == True{} : Bool}) -> Moved<D.Instance.fill(i, w), After(i, w, c), k, s>:
  match m typed:
    case None{} _:
      Moved{small_other(i, w, c, s, em, e), count_other(i, w, c, k, apart(Sd.Name.is_eq(k, Sl.Change.name(c)), k, Sl.Change.name(c), s, {==}, hk, none_marked(s, Sl.Change.name(c), em)), e)}
    case Some{False{}} True{}:
      typed_moved(Nm.Trie.get(Bool, Sl.Change.name(c), H.Known(Sl.Instance.book(i))), i, w, c, s, k, {==}, em, e, et)
    case Some{True{}} True{}:
      K.ff(Moved<D.Instance.fill(i, w), After(i, w, c), k, s>, h)
    case Some{_} False{}:
      K.ff(Moved<D.Instance.fill(i, w), After(i, w, c), k, s>, h)

# the 1 stands after the change
def stood(-a: Defs(), -b: Defs(), -k: Name(), -s: Small(), x: Sp.Stood<a, k, s>, y: Moved<a, b, k, s>) -> Sp.Stood<b, k, s>:
  match x y:
    case Sp.Stood{+bs, +j, +ks, f, at, hk, small, closed, once, sl} Moved{+es, ec}:
      Sp.Stood{bs, j, ks, f, at, hk, (%Equal.sym(Defs(), Sp.Small.defs(b, s), Sp.Small.defs(a, s), es) : Hd.Heads(D.Defs.keep(bs, ks), _); small), closed, Equal.trans(Nat, Sl.Defs.count(b, k), Sl.Defs.count(a, k), 1n, ec, once),
        (%Equal.sym(Defs(), Sp.Small.defs(b, s), Sp.Small.defs(a, s), es) : Se.Seal<bs, j, D.Defs.keep(bs, ks), _, Sl.Defs.is_opaque(_, k)>; sl)}

def one_step(b: Bool, +shown: List<&2, Name()>, +i: D.Instance, +w: World(), +c: Sl.Change, +s: Small(), +k: Name(), +typed: Bool, et: {Typed(i, w, c, Nm.Trie.get(Bool, Sl.Change.name(c), H.Known(Sl.Instance.book(i)))) == typed : Bool}, e: Fl.Fits(Sl.Instance.open(i), w),
  eb: {O.Small.stays(Nm.Trie.get(Bool, Sl.Change.name(c), s), typed) == b : Bool}, +x: Sp.Stood<D.Instance.fill(i, w), k, s>) -> Sp.One.Ok(After(i, w, c), k, Some{O.One{s, shown, b}}):
  match b:
    case True{}:
      stood(D.Instance.fill(i, w), After(i, w, c), k, s, x, moved(Nm.Trie.get(Bool, Sl.Change.name(c), s), typed, i, w, c, s, k, {==}, et, Ok.stood_marked(D.Instance.fill(i, w), k, s, x), e, eb))
    case False{}:
      Unit{}

# A 1 of the core that stays over a change
# ----------------------------------------
#
# The def does not rest on the one that changes: it is not among gone, the changed def and all that rests on it. The defs
# that are not gone name nothing that is (edit_users), so the names it rests on that are not gone are closed too, and they
# do not have the changed def. Their defs are the same after the change.

def Out.if(b: Bool, +k: Name(), rest: Names()) -> Names():
  match b:
    case True{}:
      rest
    case False{}:
      Con{k, rest}

# the names of ks that are not in g
def Out(ks: Names(), +g: Nm.Trie<Bool>) -> Names():
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      Out.if(Y.Marks.has(k, g), k, Out(rest, g))

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def out_has_if(b: Bool, a: Bool, +j: Name(), +rest: Names(), +g: Nm.Trie<Bool>, +k: Name(), eb: {Y.Marks.has(j, g) == b : Bool}, ea: {Sd.Name.is_eq(j, k) == a : Bool}, hk: Is(Bool.or(a, Th.Names.has(rest, k))), hg: No(Y.Marks.has(k, g)),
  go: Is(Th.Names.has(rest, k)) -> Is(Th.Names.has(Out(rest, g), k))) -> Is(Th.Names.has(Out.if(b, j, Out(rest, g)), k)):
  match b a:
    case True{} True{}:
      +ej = Np.name.eq(j, k, ea)
      K.ft(Is(Th.Names.has(Out.if(True{}, j, Out(rest, g)), k)), Equal.trans(Bool, True{}, Y.Marks.has(k, g), False{}, (%ej : {True{} == Y.Marks.has(_, g) : Bool}; Equal.sym(Bool, Y.Marks.has(j, g), True{}, eb)), hg))
    case True{} False{}:
      go(hk)
    case False{} True{}:
      Ns.or.l(Sd.Name.is_eq(j, k), Th.Names.has(Out(rest, g), k), ea)
    case False{} False{}:
      Ns.or.r(Sd.Name.is_eq(j, k), Th.Names.has(Out(rest, g), k), go(hk))

def out_has(ks: Names(), +g: Nm.Trie<Bool>, +k: Name(), hk: Is(Th.Names.has(ks, k)), +hg: No(Y.Marks.has(k, g))) -> Is(Th.Names.has(Out(ks, g), k)):
  match ks:
    case Nil{}:
      K.ff(Is(False{}), hk)
    case Con{+j, +rest}:
      out_has_if(Y.Marks.has(j, g), Sd.Name.is_eq(j, k), j, rest, g, k, {==}, {==}, hk, hg, h => out_has(rest, g, k, h, hg))

def out_not_if(b: Bool, a: Bool, +j: Name(), +rest: Names(), +g: Nm.Trie<Bool>, +n: Name(), eb: {Y.Marks.has(j, g) == b : Bool}, ea: {Sd.Name.is_eq(j, n) == a : Bool}, hg: Is(Y.Marks.has(n, g)), ih: No(Th.Names.has(Out(rest, g), n))) ->
  No(Th.Names.has(Out.if(b, j, Out(rest, g)), n)):
  match b a:
    case True{} _:
      ih
    case False{} True{}:
      +ej = Np.name.eq(j, n, ea)
      K.ft(No(Th.Names.has(Out.if(False{}, j, Out(rest, g)), n)), Equal.trans(Bool, True{}, Y.Marks.has(j, g), False{}, (%Equal.sym(Name(), j, n, ej) : {True{} == Y.Marks.has(_, g) : Bool}; Equal.sym(Bool, Y.Marks.has(n, g), True{}, hg)), eb))
    case False{} False{}:
      H.no_or(Sd.Name.is_eq(j, n), Th.Names.has(Out(rest, g), n), ea, ih)

# a name of g is not among the names out of g
def out_not(ks: Names(), +g: Nm.Trie<Bool>, +n: Name(), +hg: Is(Y.Marks.has(n, g))) -> No(Th.Names.has(Out(ks, g), n)):
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      out_not_if(Y.Marks.has(j, g), Sd.Name.is_eq(j, n), j, rest, g, n, {==}, {==}, hg, out_not(rest, g, n, hg))

def out_sub_if(b: Bool, +j: Name(), +rest: Names(), +g: Nm.Trie<Bool>, +ks: Names(), +hj: Is(Th.Names.has(ks, j)), ih: Is(Th.Names.within(Out(rest, g), ks))) -> Is(Th.Names.within(Out.if(b, j, Out(rest, g)), ks)):
  match b:
    case True{}:
      ih
    case False{}:
      K.and.i(Th.Names.has(ks, j), Th.Names.within(Out(rest, g), ks), hj, ih)

def out_sub(xs: Names(), +g: Nm.Trie<Bool>, +ks: Names(), +h: Is(Th.Names.within(xs, ks))) -> Is(Th.Names.within(Out(xs, g), ks)):
  match xs:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      out_sub_if(Y.Marks.has(j, g), j, rest, g, ks, K.and.l(Th.Names.has(ks, j), Th.Names.within(rest, ks), h), out_sub(rest, g, ks, K.and.r(Th.Names.has(ks, j), Th.Names.within(rest, ks), h)))

# the names out of g are some of ks
def out_within(+ks: Names(), +g: Nm.Trie<Bool>) -> Is(Th.Names.within(Out(ks, g), ks)):
  out_sub(ks, g, ks, Pb.within_self(ks))

# a term of names of ks that names nothing of g names only names out of g
def term_out(t: Bk.Term, +ks: Names(), +g: Nm.Trie<Bool>, +hw: Is(Sl.Term.within(t, ks)), +hc: No(E.Term.hits(t, g))) -> Is(Sl.Term.within(t, Out(ks, g))):
  match t:
    case Bk.Term.Ref{+r}:
      out_has(ks, g, r, hw, hc)
    case Bk.Term.Ann{+x, +T}:
      K.and.i(Sl.Term.within(x, Out(ks, g)), Sl.Term.within(T, Out(ks, g)), term_out(x, ks, g, K.and.l(Sl.Term.within(x, ks), Sl.Term.within(T, ks), hw), H.or_no_l(E.Term.hits(x, g), E.Term.hits(T, g), hc)),
        term_out(T, ks, g, K.and.r(Sl.Term.within(x, ks), Sl.Term.within(T, ks), hw), H.or_no_r(E.Term.hits(x, g), E.Term.hits(T, g), hc)))
    case Bk.Term.Let{q, +v, +f}:
      K.and.i(Sl.Term.within(v, Out(ks, g)), Sl.Term.within(f, Out(ks, g)), term_out(v, ks, g, K.and.l(Sl.Term.within(v, ks), Sl.Term.within(f, ks), hw), H.or_no_l(E.Term.hits(v, g), E.Term.hits(f, g), hc)),
        term_out(f, ks, g, K.and.r(Sl.Term.within(v, ks), Sl.Term.within(f, ks), hw), H.or_no_r(E.Term.hits(v, g), E.Term.hits(f, g), hc)))
    case Bk.Term.Typ{+q}:
      term_out(q, ks, g, hw, hc)
    case Bk.Term.Min{+a, +b}:
      K.and.i(Sl.Term.within(a, Out(ks, g)), Sl.Term.within(b, Out(ks, g)), term_out(a, ks, g, K.and.l(Sl.Term.within(a, ks), Sl.Term.within(b, ks), hw), H.or_no_l(E.Term.hits(a, g), E.Term.hits(b, g), hc)),
        term_out(b, ks, g, K.and.r(Sl.Term.within(a, ks), Sl.Term.within(b, ks), hw), H.or_no_r(E.Term.hits(a, g), E.Term.hits(b, g), hc)))
    case Bk.Term.All{q, +A, +B}:
      K.and.i(Sl.Term.within(A, Out(ks, g)), Sl.Term.within(B, Out(ks, g)), term_out(A, ks, g, K.and.l(Sl.Term.within(A, ks), Sl.Term.within(B, ks), hw), H.or_no_l(E.Term.hits(A, g), E.Term.hits(B, g), hc)),
        term_out(B, ks, g, K.and.r(Sl.Term.within(A, ks), Sl.Term.within(B, ks), hw), H.or_no_r(E.Term.hits(A, g), E.Term.hits(B, g), hc)))
    case Bk.Term.Lam{q, +f}:
      term_out(f, ks, g, hw, hc)
    case Bk.Term.App{q, +f, +x}:
      K.and.i(Sl.Term.within(f, Out(ks, g)), Sl.Term.within(x, Out(ks, g)), term_out(f, ks, g, K.and.l(Sl.Term.within(f, ks), Sl.Term.within(x, ks), hw), H.or_no_l(E.Term.hits(f, g), E.Term.hits(x, g), hc)),
        term_out(x, ks, g, K.and.r(Sl.Term.within(f, ks), Sl.Term.within(x, ks), hw), H.or_no_r(E.Term.hits(f, g), E.Term.hits(x, g), hc)))
    case Bk.Term.Sig{q, +A, +B}:
      K.and.i(Sl.Term.within(A, Out(ks, g)), Sl.Term.within(B, Out(ks, g)), term_out(A, ks, g, K.and.l(Sl.Term.within(A, ks), Sl.Term.within(B, ks), hw), H.or_no_l(E.Term.hits(A, g), E.Term.hits(B, g), hc)),
        term_out(B, ks, g, K.and.r(Sl.Term.within(A, ks), Sl.Term.within(B, ks), hw), H.or_no_r(E.Term.hits(A, g), E.Term.hits(B, g), hc)))
    case Bk.Term.Tup{q, +a, +b}:
      K.and.i(Sl.Term.within(a, Out(ks, g)), Sl.Term.within(b, Out(ks, g)), term_out(a, ks, g, K.and.l(Sl.Term.within(a, ks), Sl.Term.within(b, ks), hw), H.or_no_l(E.Term.hits(a, g), E.Term.hits(b, g), hc)),
        term_out(b, ks, g, K.and.r(Sl.Term.within(a, ks), Sl.Term.within(b, ks), hw), H.or_no_r(E.Term.hits(a, g), E.Term.hits(b, g), hc)))
    case Bk.Term.Prj{+h}:
      term_out(h, ks, g, hw, hc)
    case Bk.Term.Mat{q, +h, +m}:
      K.and.i(Sl.Term.within(h, Out(ks, g)), Sl.Term.within(m, Out(ks, g)), term_out(h, ks, g, K.and.l(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), H.or_no_l(E.Term.hits(h, g), E.Term.hits(m, g), hc)),
        term_out(m, ks, g, K.and.r(Sl.Term.within(h, ks), Sl.Term.within(m, ks), hw), H.or_no_r(E.Term.hits(h, g), E.Term.hits(m, g), hc)))
    case Bk.Term.Eql{+a, +b, +T}:
      +hab = K.and.l(Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)), Sl.Term.within(T, ks), hw)
      +hr = H.or_no_r(E.Term.hits(a, g), Bool.or(E.Term.hits(b, g), E.Term.hits(T, g)), hc)
      K.and.i(Bool.and(Sl.Term.within(a, Out(ks, g)), Sl.Term.within(b, Out(ks, g))), Sl.Term.within(T, Out(ks, g)),
        K.and.i(Sl.Term.within(a, Out(ks, g)), Sl.Term.within(b, Out(ks, g)), term_out(a, ks, g, K.and.l(Sl.Term.within(a, ks), Sl.Term.within(b, ks), hab), H.or_no_l(E.Term.hits(a, g), Bool.or(E.Term.hits(b, g), E.Term.hits(T, g)), hc)),
          term_out(b, ks, g, K.and.r(Sl.Term.within(a, ks), Sl.Term.within(b, ks), hab), H.or_no_l(E.Term.hits(b, g), E.Term.hits(T, g), hr))),
        term_out(T, ks, g, K.and.r(Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)), Sl.Term.within(T, ks), hw), H.or_no_r(E.Term.hits(b, g), E.Term.hits(T, g), hr)))
    case Bk.Term.Rwt{+u, +P, +f}:
      +hab = K.and.l(Bool.and(Sl.Term.within(u, ks), Sl.Term.within(P, ks)), Sl.Term.within(f, ks), hw)
      +hr = H.or_no_r(E.Term.hits(u, g), Bool.or(E.Term.hits(P, g), E.Term.hits(f, g)), hc)
      K.and.i(Bool.and(Sl.Term.within(u, Out(ks, g)), Sl.Term.within(P, Out(ks, g))), Sl.Term.within(f, Out(ks, g)),
        K.and.i(Sl.Term.within(u, Out(ks, g)), Sl.Term.within(P, Out(ks, g)), term_out(u, ks, g, K.and.l(Sl.Term.within(u, ks), Sl.Term.within(P, ks), hab), H.or_no_l(E.Term.hits(u, g), Bool.or(E.Term.hits(P, g), E.Term.hits(f, g)), hc)),
          term_out(P, ks, g, K.and.r(Sl.Term.within(u, ks), Sl.Term.within(P, ks), hab), H.or_no_l(E.Term.hits(P, g), E.Term.hits(f, g), hr))),
        term_out(f, ks, g, K.and.r(Bool.and(Sl.Term.within(u, ks), Sl.Term.within(P, ks)), Sl.Term.within(f, ks), hw), H.or_no_r(E.Term.hits(P, g), E.Term.hits(f, g), hr)))
    case Bk.Term.Var{q}:
      {==}
    case Bk.Term.Enu{q}:
      {==}
    case Bk.Term.Lab{q}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

def closed_step(a: Bool, b: Bool, +m: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +x: Defs(), +y: Defs(), +ks: Names(), +g: Nm.Trie<Bool>, ea: {Th.Names.has(ks, m) == a : Bool}, eb: {Th.Names.has(Out(ks, g), m) == b : Bool},
  +hc: Is(Sl.Defs.within(D.Defs.keep.if(a, Bk.Def{m, T, v, o}, x), ks)), st: Lf.Stay<g, Bk.Def{m, T, v, o}, Lf.Clean(g, Bk.Def{m, T, v, o})>, ih: Is(Sl.Defs.within(x, ks)) -> Is(Sl.Defs.within(y, Out(ks, g)))) ->
  Is(Sl.Defs.within(D.Defs.keep.if(b, Bk.Def{m, T, v, o}, y), Out(ks, g))):
  match a b st:
    case True{} True{} Lf.Stay.in{q}:
      +wT = K.and.l(Sl.Term.within(T, ks), Sl.Term.within(v, ks), K.and.l(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(x, ks), hc))
      +wv = K.and.r(Sl.Term.within(T, ks), Sl.Term.within(v, ks), K.and.l(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(x, ks), hc))
      +h2 = H.or_no_r(Y.Marks.has(m, g), Bool.or(E.Term.hits(T, g), E.Term.hits(v, g)), q)
      K.and.i(Bool.and(Sl.Term.within(T, Out(ks, g)), Sl.Term.within(v, Out(ks, g))), Sl.Defs.within(y, Out(ks, g)),
        K.and.i(Sl.Term.within(T, Out(ks, g)), Sl.Term.within(v, Out(ks, g)), term_out(T, ks, g, wT, H.or_no_l(E.Term.hits(T, g), E.Term.hits(v, g), h2)), term_out(v, ks, g, wv, H.or_no_r(E.Term.hits(T, g), E.Term.hits(v, g), h2))),
        ih(K.and.r(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(x, ks), hc)))
    case True{} True{} Lf.Stay.out{e}:
      +hk : Is(Th.Names.has(Out(ks, g), m)) = eb
      K.ft(Is(Sl.Defs.within(D.Defs.keep.if(True{}, Bk.Def{m, T, v, o}, y), Out(ks, g))), Equal.trans(Bool, True{}, Th.Names.has(Out(ks, g), m), False{}, Equal.sym(Bool, Th.Names.has(Out(ks, g), m), True{}, hk), out_not(ks, g, m, e)))
    case True{} False{} _:
      ih(K.and.r(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(x, ks), hc))
    case False{} True{} _:
      K.ft(Is(Sl.Defs.within(D.Defs.keep.if(True{}, Bk.Def{m, T, v, o}, y), Out(ks, g))), Equal.trans(Bool, True{}, Th.Names.has(ks, m), False{},
        Equal.sym(Bool, Th.Names.has(ks, m), True{}, Pk.within_has(Out(ks, g), ks, m, out_within(ks, g), eb)), ea))
    case False{} False{} _:
      ih(hc)

# the defs of ks, which name only names of ks, name only names out of g, when they are out of g
def out_closed(ds: Defs(), +ks: Names(), +g: Nm.Trie<Bool>, hc: Is(Sl.Defs.within(D.Defs.keep(ds, ks), ks)), st: Eu.Stays(ds, g)) -> Is(Sl.Defs.within(D.Defs.keep(ds, Out(ks, g)), Out(ks, g))):
  match ds st:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+m, +T, +v, +o}, +r} Sp.And{s1, sr}:
      closed_step(Th.Names.has(ks, m), Th.Names.has(Out(ks, g), m), m, T, v, o, D.Defs.keep(r, ks), D.Defs.keep(r, Out(ks, g)), ks, g, {==}, {==}, hc, s1, h => out_closed(r, ks, g, h, sr))

def opaque_if(b: Bool, a: Bool, +j: Name(), -T: Bk.Term, -v: Bk.Term, +o: Bool, +r: Defs(), +ls: Names(), +k: Name(), eb: {Th.Names.has(ls, j) == b : Bool}, ea: {Sd.Name.is_eq(k, j) == a : Bool}, hk: Is(Th.Names.has(ls, k)),
  ih: {Sl.Defs.is_opaque(D.Defs.keep(r, ls), k) == Sl.Defs.is_opaque(r, k) : Bool}) ->
  {Sl.Defs.is_opaque(D.Defs.keep.if(b, Bk.Def{j, T, v, o}, D.Defs.keep(r, ls)), k) == Bool.or(Bool.and(Th.Names.has([k], j), o), Sl.Defs.is_opaque(r, k)) : Bool}:
  match b a:
    case True{} _:
      Equal.cong(Bool, Bool, z => Bool.or(Bool.and(Th.Names.has([k], j), o), z), Sl.Defs.is_opaque(D.Defs.keep(r, ls), k), Sl.Defs.is_opaque(r, k), ih)
    case False{} False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, j), False{}, ea) : {Sl.Defs.is_opaque(D.Defs.keep(r, ls), k) == Bool.or(Bool.and(Bool.or(_, False{}), o), Sl.Defs.is_opaque(r, k)) : Bool}
      ih
    case False{} True{}:
      +ej = Np.name.eq(k, j, ea)
      K.ft({Sl.Defs.is_opaque(D.Defs.keep(r, ls), k) == Bool.or(Bool.and(Th.Names.has([k], j), o), Sl.Defs.is_opaque(r, k)) : Bool}, Equal.trans(Bool, True{}, Th.Names.has(ls, j), False{}, Equal.sym(Bool, Th.Names.has(ls, j), True{}, (%ej : {Th.Names.has(ls, _) == True{} : Bool}; hk)), eb))

# a part with the def k has its flag
def opaque_keep(ds: Defs(), +ls: Names(), +k: Name(), +hk: Is(Th.Names.has(ls, k))) -> {Sl.Defs.is_opaque(D.Defs.keep(ds, ls), k) == Sl.Defs.is_opaque(ds, k) : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +T, +v, +o}, +r}:
      opaque_if(Th.Names.has(ls, j), Sd.Name.is_eq(k, j), j, T, v, o, r, ls, k, {==}, {==}, hk, opaque_keep(r, ls, k, hk))

def other_name(+k: Name(), +n: Name(), -g: Nm.Trie<Bool>, hk: No(Y.Marks.has(k, g)), hn: Is(Y.Marks.has(n, g))) -> {Sd.Name.is_eq(k, n) == False{} : Bool}:
  Np.name.ne(k, n, e => K.ft(Empty, Equal.trans(Bool, True{}, Y.Marks.has(k, g), False{}, (%Equal.sym(Name(), k, n, e) : {True{} == Y.Marks.has(_, g) : Bool}; Equal.sym(Bool, Y.Marks.has(n, g), True{}, hn)), hk)))

def kept_gone(m: Maybe<&2, Nm.Trie<Bool>>, +i: D.Instance, +w: World(), +c: Sl.Change, +k: Name(), +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>, +e: Fl.Fits(Sl.Instance.open(i), w),
  em: {Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c)) == m : Maybe<&2, Nm.Trie<Bool>>}, hf: Is(O.Kept.far(m, k)), x: Sp.Kept.At<D.Instance.fill(i, w), k>) -> Sp.Kept.At<After(i, w, c), k>:
  match m x:
    case None{} _:
      K.ff(Sp.Kept.At<After(i, w, c), k>, hf)
    case Some{+g} Sp.Kept.At{+bs, +j, +ks, f0, at, +hk, +small, +closed, +once, sl}:
      +f = D.Instance.fill(i, w)
      +a = After(i, w, c)
      +n = Sl.Change.name(c)
      +xu = Sh.Shelf.users(x0)
      +ex : Sp.Shelf.For<xu, f> = Sp.For.users{x0, ex0, {==}}
      +wk = Eu.walk(xu, n, g, em)
      +hng = Eu.gone_n(xu, n, g, wk, Eu.Rf(xu), {==})
      +hkg = H.not_is(Y.Marks.has(k, g), hf)
      +O = Out(ks, g)
      +hO = out_within(ks, g)
      +hkO = out_has(ks, g, k, hk, hkg)
      +ec = Fl.change_keep(i, w, c, O, out_not(ks, g, n, hng), e)
      +sb = Pk.keep_sub(bs, ks, O, hO)
      +sf = Pk.keep_sub(f, ks, O, hO)
      +kb : {D.Defs.keep(bs, O) == D.Defs.keep(f, O) : Defs()} = Equal.trans(Defs(), D.Defs.keep(bs, O), D.Defs.keep(D.Defs.keep(bs, ks), O), D.Defs.keep(f, O), sb,
        Equal.trans(Defs(), D.Defs.keep(D.Defs.keep(bs, ks), O), D.Defs.keep(D.Defs.keep(f, ks), O), D.Defs.keep(f, O), Equal.cong(Defs(), Defs(), z => D.Defs.keep(z, O), D.Defs.keep(bs, ks), D.Defs.keep(f, ks), small), Equal.sym(Defs(), D.Defs.keep(f, O), D.Defs.keep(D.Defs.keep(f, ks), O), sf)))
      +ka : {D.Defs.keep(bs, O) == D.Defs.keep(a, O) : Defs()} = Equal.trans(Defs(), D.Defs.keep(bs, O), D.Defs.keep(f, O), D.Defs.keep(a, O), kb, Equal.sym(Defs(), D.Defs.keep(a, O), D.Defs.keep(f, O), ec))
      +cf : Is(Sl.Defs.within(D.Defs.keep(f, ks), ks)) = (%small : Is(Sl.Defs.within(_, ks)); closed)
      +cl : Is(Sl.Defs.within(D.Defs.keep(bs, O), O)) = (%Equal.sym(Defs(), D.Defs.keep(bs, O), D.Defs.keep(f, O), kb) : Is(Sl.Defs.within(_, O)); out_closed(f, ks, g, cf, Eu.stays_all(xu, f, ex, n, g, wk)))
      +on : {Sl.Defs.count(a, k) == 1n : Nat} = Equal.trans(Nat, Sl.Defs.count(a, k), Sl.Defs.count(f, k), 1n, count_other(i, w, c, k, other_name(k, n, g, hkg, hng), e), once)
      +s1 = Pk.seal_less(bs, j, D.Defs.keep(bs, ks), D.Defs.keep(f, ks), Sl.Defs.is_opaque(D.Defs.keep(f, ks), k), O, sl)
      +s2 : Se.Seal<bs, j, D.Defs.keep(bs, O), D.Defs.keep(f, O), Sl.Defs.is_opaque(D.Defs.keep(f, ks), k)> =
        (%Equal.sym(Defs(), D.Defs.keep(f, O), D.Defs.keep(D.Defs.keep(f, ks), O), sf) : Se.Seal<bs, j, D.Defs.keep(bs, O), _, Sl.Defs.is_opaque(D.Defs.keep(f, ks), k)>;
         %Equal.sym(Defs(), D.Defs.keep(bs, O), D.Defs.keep(D.Defs.keep(bs, ks), O), sb) : Se.Seal<bs, j, _, D.Defs.keep(D.Defs.keep(f, ks), O), Sl.Defs.is_opaque(D.Defs.keep(f, ks), k)>; s1)
      +eo : {Sl.Defs.is_opaque(D.Defs.keep(f, ks), k) == Sl.Defs.is_opaque(D.Defs.keep(a, O), k) : Bool} =
        Equal.trans(Bool, Sl.Defs.is_opaque(D.Defs.keep(f, ks), k), Sl.Defs.is_opaque(D.Defs.keep(D.Defs.keep(f, ks), O), k), Sl.Defs.is_opaque(D.Defs.keep(a, O), k),
          Equal.sym(Bool, Sl.Defs.is_opaque(D.Defs.keep(D.Defs.keep(f, ks), O), k), Sl.Defs.is_opaque(D.Defs.keep(f, ks), k), opaque_keep(D.Defs.keep(f, ks), O, k, hkO)),
          (%sf : {Sl.Defs.is_opaque(_, k) == Sl.Defs.is_opaque(D.Defs.keep(a, O), k) : Bool}; %Equal.sym(Defs(), D.Defs.keep(a, O), D.Defs.keep(f, O), ec) : {Sl.Defs.is_opaque(D.Defs.keep(f, O), k) == Sl.Defs.is_opaque(_, k) : Bool}; {==}))
      +s3 : Se.Seal<bs, j, D.Defs.keep(bs, O), D.Defs.keep(a, O), Sl.Defs.is_opaque(D.Defs.keep(a, O), k)> =
        (%Equal.sym(Defs(), D.Defs.keep(a, O), D.Defs.keep(f, O), ec) : Se.Seal<bs, j, D.Defs.keep(bs, O), _, Sl.Defs.is_opaque(D.Defs.keep(a, O), k)>; %eo : Se.Seal<bs, j, D.Defs.keep(bs, O), D.Defs.keep(f, O), _>; s2)
      Sp.Kept.At{bs, j, O, f0, at, hkO, ka, cl, on, s3}

# A 1 of the core that stays, of a def that does not rest on the def that changes, stands after the change. x0: the shelf
# of the book, whose users give the defs gone that rest on the changed one
def kept_after(+i: D.Instance, +w: World(), +c: Sl.Change, +k: Name(), +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>, +e: Fl.Fits(Sl.Instance.open(i), w),
  hf: {O.Kept.far(Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c)), k) == True{} : Bool}, x: Sp.Kept.At<D.Instance.fill(i, w), k>) -> Sp.Kept.At<After(i, w, c), k>:
  kept_gone(Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c)), i, w, c, k, x0, ex0, e, {==}, hf, x)

def kept_if(far: Bool, +i: D.Instance, +w: World(), +c: Sl.Change, +k: Name(), +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>, +e: Fl.Fits(Sl.Instance.open(i), w),
  ef: {O.Kept.far(Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c)), k) == far : Bool}, +typed: Bool, x: Sp.Kept.At<D.Instance.fill(i, w), k>) -> Sp.One.Ok(After(i, w, c), k, O.One.change(Some{O.One.kept{}}, Sl.Change.name(c), typed, far, Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c)))):
  match far:
    case True{}:
      kept_after(i, w, c, k, x0, ex0, e, ef, x)
    case False{}:
      Unit{}

# A 1 of a small book over a change
# ---------------------------------
#
# The def does not rest on the changed one, but its small book has it: the small book without gone holds the check

def less_none(b: Bool) -> {O.Marks.less.if(b, None{}) == None{} : Maybe<&2, Bool>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def less_step(has: Bool, zero: Bool, +i: U32, +j: Name(), +v: Maybe<&2, Bool>, -lo: Unit -> Maybe<&2, Bool>, -hi: Unit -> Maybe<&2, Bool>, -lo2: Unit -> Maybe<&2, Bool>, -hi2: Unit -> Maybe<&2, Bool>,
  +g: Nm.Trie<Bool>, +h: U32, +k: Name(), eh: {Nm.Node.has(i, j, h, k) == has : Bool},
  l: {lo2(Unit{}) == O.Marks.less.if(Y.Marks.has(k, g), lo(Unit{})) : Maybe<&2, Bool>}, r: {hi2(Unit{}) == O.Marks.less.if(Y.Marks.has(k, g), hi(Unit{})) : Maybe<&2, Bool>}) ->
  {Nm.Find.if(Bool, has, zero, O.Marks.less.if(Y.Marks.has(j, g), v), lo2, hi2) == O.Marks.less.if(Y.Marks.has(k, g), Nm.Find.if(Bool, has, zero, v, lo, hi)) : Maybe<&2, Bool>}:
  match has zero:
    case True{} True{}:
      %Equal.sym(Name(), j, k, Np.same.eq(j, k, Ok.node_same(U32.is_eq(i, h), j, k, eh))) : {Nm.Find.if(Bool, True{}, True{}, O.Marks.less.if(Y.Marks.has(_, g), v), lo2, hi2) == O.Marks.less.if(Y.Marks.has(k, g), Nm.Find.if(Bool, True{}, True{}, v, lo, hi)) : Maybe<&2, Bool>}
      {==}
    case True{} False{}:
      %Equal.sym(Name(), j, k, Np.same.eq(j, k, Ok.node_same(U32.is_eq(i, h), j, k, eh))) : {Nm.Find.if(Bool, True{}, False{}, O.Marks.less.if(Y.Marks.has(_, g), v), lo2, hi2) == O.Marks.less.if(Y.Marks.has(k, g), Nm.Find.if(Bool, True{}, False{}, v, lo, hi)) : Maybe<&2, Bool>}
      {==}
    case False{} True{}:
      l
    case False{} False{}:
      r

def less_find(s: Nm.Trie<Bool>, +g: Nm.Trie<Bool>, +b: U32, +h: U32, +k: Name()) -> {Nm.Trie.find(Bool, O.Marks.less(s, g), b, h, k) == O.Marks.less.if(Y.Marks.has(k, g), Nm.Trie.find(Bool, s, b, h, k)) : Maybe<&2, Bool>}:
  match s:
    case Nm.Trie.empty{}:
      Equal.sym(Maybe<&2, Bool>, O.Marks.less.if(Y.Marks.has(k, g), None{}), None{}, less_none(Y.Marks.has(k, g)))
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      less_step(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, v, u => Nm.Trie.find(Bool, lo, U32.shr(b), h, k), u => Nm.Trie.find(Bool, hi, U32.shr(b), h, k),
        u => Nm.Trie.find(Bool, O.Marks.less(lo, g), U32.shr(b), h, k), u => Nm.Trie.find(Bool, O.Marks.less(hi, g), U32.shr(b), h, k), g, h, k, {==},
        less_find(lo, g, U32.shr(b), h, k), less_find(hi, g, U32.shr(b), h, k))

# the marks of s without g
def get_less(+s: Nm.Trie<Bool>, +g: Nm.Trie<Bool>, +k: Name()) -> {Nm.Trie.get(Bool, k, O.Marks.less(s, g)) == O.Marks.less.if(Y.Marks.has(k, g), Nm.Trie.get(Bool, k, s)) : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, s), Nm.Trie.find(Bool, s, Nm.Name.hash(k), Nm.Name.hash(k), k), Np.get.find(Bool, k, s)) : {Nm.Trie.get(Bool, k, O.Marks.less(s, g)) == O.Marks.less.if(Y.Marks.has(k, g), _) : Maybe<&2, Bool>}
  %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, O.Marks.less(s, g)), Nm.Trie.find(Bool, O.Marks.less(s, g), Nm.Name.hash(k), Nm.Name.hash(k), k), Np.get.find(Bool, k, O.Marks.less(s, g))) : {_ == O.Marks.less.if(Y.Marks.has(k, g), Nm.Trie.find(Bool, s, Nm.Name.hash(k), Nm.Name.hash(k), k)) : Maybe<&2, Bool>}
  less_find(s, g, Nm.Name.hash(k), Nm.Name.hash(k), k)

def Small.names(ds: Defs(), +s: Small(), +ks: Names()) -> Data:
  Is(Th.Names.within(Sl.Defs.names(Sp.Small.defs(ds, s)), ks))

def less_put(m: Maybe<&2, Bool>, gm: Bool, +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +a: Defs(), +b: Defs(), +ks: Names(), +g: Nm.Trie<Bool>, +egm: {Y.Marks.has(n, g) == gm : Bool},
  +hn: Is(Th.Names.within(Sl.Defs.names(Sp.Small.put(m, n, T, v, o, b)), ks)), ih: Is(Th.Names.within(Sl.Defs.names(b), ks)) -> {a == D.Defs.keep(b, Out(ks, g)) : Defs()}) ->
  {Sp.Small.put(O.Marks.less.if(gm, m), n, T, v, o, a) == D.Defs.keep(Sp.Small.put(m, n, T, v, o, b), Out(ks, g)) : Defs()}:
  match m gm:
    case None{} _:
      %Equal.sym(Maybe<&2, Bool>, O.Marks.less.if(gm, None{}), None{}, less_none(gm)) : {Sp.Small.put(_, n, T, v, o, a) == D.Defs.keep(b, Out(ks, g)) : Defs()}
      ih(hn)
    case Some{True{}} True{}:
      +hr = K.and.r(Th.Names.has(ks, n), Th.Names.within(Sl.Defs.names(b), ks), hn)
      %Equal.sym(Bool, Th.Names.has(Out(ks, g), n), False{}, out_not(ks, g, n, egm)) : {a == D.Defs.keep.if(_, Bk.Def{n, T, v, o}, D.Defs.keep(b, Out(ks, g))) : Defs()}
      ih(hr)
    case Some{True{}} False{}:
      +hr = K.and.r(Th.Names.has(ks, n), Th.Names.within(Sl.Defs.names(b), ks), hn)
      +hk = K.and.l(Th.Names.has(ks, n), Th.Names.within(Sl.Defs.names(b), ks), hn)
      %Equal.sym(Bool, Th.Names.has(Out(ks, g), n), True{}, out_has(ks, g, n, hk, egm)) : {Con{Bk.Def{n, T, v, o}, a} == D.Defs.keep.if(_, Bk.Def{n, T, v, o}, D.Defs.keep(b, Out(ks, g))) : Defs()}
      Equal.cong(Defs(), Defs(), z => Con{Bk.Def{n, T, v, o}, z}, a, D.Defs.keep(b, Out(ks, g)), ih(hr))
    case Some{False{}} True{}:
      +hr = K.and.r(Th.Names.has(ks, n), Th.Names.within(Sl.Defs.names(b), ks), hn)
      %Equal.sym(Bool, Th.Names.has(Out(ks, g), n), False{}, out_not(ks, g, n, egm)) : {a == D.Defs.keep.if(_, Bk.Def{n, T, Bk.Term.Ref{n}, True{}}, D.Defs.keep(b, Out(ks, g))) : Defs()}
      ih(hr)
    case Some{False{}} False{}:
      +hr = K.and.r(Th.Names.has(ks, n), Th.Names.within(Sl.Defs.names(b), ks), hn)
      +hk = K.and.l(Th.Names.has(ks, n), Th.Names.within(Sl.Defs.names(b), ks), hn)
      %Equal.sym(Bool, Th.Names.has(Out(ks, g), n), True{}, out_has(ks, g, n, hk, egm)) : {Con{Bk.Def{n, T, Bk.Term.Ref{n}, True{}}, a} == D.Defs.keep.if(_, Bk.Def{n, T, Bk.Term.Ref{n}, True{}}, D.Defs.keep(b, Out(ks, g))) : Defs()}
      Equal.cong(Defs(), Defs(), z => Con{Bk.Def{n, T, Bk.Term.Ref{n}, True{}}, z}, a, D.Defs.keep(b, Out(ks, g)), ih(hr))

# the small book of s without g is the one of s without g
def small_less(ds: Defs(), +s: Small(), +g: Nm.Trie<Bool>, +ks: Names(), hn: Small.names(ds, s, ks)) -> {Sp.Small.defs(ds, O.Marks.less(s, g)) == D.Defs.keep(Sp.Small.defs(ds, s), Out(ks, g)) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, n, O.Marks.less(s, g)), O.Marks.less.if(Y.Marks.has(n, g), Nm.Trie.get(Bool, n, s)), get_less(s, g, n)) :
        {Sp.Small.put(_, n, T, v, o, Sp.Small.defs(r, O.Marks.less(s, g))) == D.Defs.keep(Sp.Small.defs(Con{Bk.Def{n, T, v, o}, r}, s), Out(ks, g)) : Defs()}
      less_put(Nm.Trie.get(Bool, n, s), Y.Marks.has(n, g), n, T, v, o, Sp.Small.defs(r, O.Marks.less(s, g)), Sp.Small.defs(r, s), ks, g, {==}, hn, h => small_less(r, s, g, ks, h))

def names_keep_if(b: Bool, +n: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +r: Defs(), +ks: Names(), eb: {Th.Names.has(ks, n) == b : Bool}, ih: Is(Th.Names.within(Sl.Defs.names(r), ks))) ->
  Is(Th.Names.within(Sl.Defs.names(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, r)), ks)):
  match b:
    case True{}:
      K.and.i(Th.Names.has(ks, n), Th.Names.within(Sl.Defs.names(r), ks), eb, ih)
    case False{}:
      ih

# the defs of ks have names of ks
def names_keep(ds: Defs(), +ks: Names()) -> Is(Th.Names.within(Sl.Defs.names(D.Defs.keep(ds, ks)), ks)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      names_keep_if(Th.Names.has(ks, n), n, T, v, o, D.Defs.keep(r, ks), ks, {==}, names_keep(r, ks))

def stay_head(+g: Nm.Trie<Bool>, +n: Name(), +T: Bk.Term, -v: Bk.Term, -o: Bool, x: Lf.Stay<g, Bk.Def{n, T, v, o}, Lf.Clean(g, Bk.Def{n, T, v, o})>) -> Lf.Stay<g, Bk.Def{n, T, Bk.Term.Ref{n}, True{}}, Lf.Clean(g, Bk.Def{n, T, Bk.Term.Ref{n}, True{}})>:
  match x:
    case Lf.Stay.out{e}:
      Lf.Stay.out{e}
    case Lf.Stay.in{+q}:
      +a = H.or_no_l(Y.Marks.has(n, g), Bool.or(E.Term.hits(T, g), E.Term.hits(v, g)), q)
      +t = H.or_no_l(E.Term.hits(T, g), E.Term.hits(v, g), H.or_no_r(Y.Marks.has(n, g), Bool.or(E.Term.hits(T, g), E.Term.hits(v, g)), q))
      Lf.Stay.in{H.no_or(Y.Marks.has(n, g), Bool.or(E.Term.hits(T, g), Y.Marks.has(n, g)), a, H.no_or(E.Term.hits(T, g), Y.Marks.has(n, g), t, a))}

def stays_put(m: Maybe<&2, Bool>, +g: Nm.Trie<Bool>, +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Defs(), x: Lf.Stay<g, Bk.Def{n, T, v, o}, Lf.Clean(g, Bk.Def{n, T, v, o})>, ih: Eu.Stays(r, g)) ->
  Eu.Stays(Sp.Small.put(m, n, T, v, o, r), g):
  match m:
    case None{}:
      ih
    case Some{True{}}:
      Sp.And{x, ih}
    case Some{False{}}:
      Sp.And{stay_head(g, n, T, v, o, x), ih}

# what does not go names nothing that goes, also in a small book
def small_stays(ds: Defs(), +s: Small(), +g: Nm.Trie<Bool>, st: Eu.Stays(ds, g)) -> Eu.Stays(Sp.Small.defs(ds, s), g):
  match ds st:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+n, +T, +v, +o}, +r} Sp.And{x, rest}:
      stays_put(Nm.Trie.get(Bool, n, s), g, n, T, v, o, Sp.Small.defs(r, s), x, small_stays(r, s, g, rest))

def stay_heads(+g: Nm.Trie<Bool>, +k: Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, -k2: Name(), -T2: Bk.Term, -v2: Bk.Term, -o2: Bool, ek: {k == k2 : Name()}, eT: {T == T2 : Bk.Term}, hb: Hd.BodyOf<k, v, v2>,
  x: Lf.Stay<g, Bk.Def{k2, T2, v2, o2}, Lf.Clean(g, Bk.Def{k2, T2, v2, o2})>) -> Lf.Stay<g, Bk.Def{k, T, v, o}, Lf.Clean(g, Bk.Def{k, T, v, o})>:
  match hb x:
    case _ Lf.Stay.out{e}:
      Lf.Stay.out{(%Equal.sym(Name(), k, k2, ek) : {Y.Marks.has(_, g) == True{} : Bool}; e)}
    case Hd.BodyOf.same{ev} Lf.Stay.in{q}:
      +q2 : {E.Def.hits(k, T, v2, g) == False{} : Bool} = (%Equal.sym(Name(), k, k2, ek) : {E.Def.hits(_, T, v2, g) == False{} : Bool}; %Equal.sym(Bk.Term, T, T2, eT) : {E.Def.hits(k2, _, v2, g) == False{} : Bool}; q)
      Lf.Stay.in{(%Equal.sym(Bk.Term, v, v2, ev) : {E.Def.hits(k, T, _, g) == False{} : Bool}; q2)}
    case Hd.BodyOf.head{ev} Lf.Stay.in{q}:
      +q2 : {E.Def.hits(k, T, v2, g) == False{} : Bool} = (%Equal.sym(Name(), k, k2, ek) : {E.Def.hits(_, T, v2, g) == False{} : Bool}; %Equal.sym(Bk.Term, T, T2, eT) : {E.Def.hits(k2, _, v2, g) == False{} : Bool}; q)
      +a = H.or_no_l(Y.Marks.has(k, g), Bool.or(E.Term.hits(T, g), E.Term.hits(v2, g)), q2)
      +t = H.or_no_l(E.Term.hits(T, g), E.Term.hits(v2, g), H.or_no_r(Y.Marks.has(k, g), Bool.or(E.Term.hits(T, g), E.Term.hits(v2, g)), q2))
      Lf.Stay.in{(%Equal.sym(Bk.Term, v, Bk.Term.Ref{k}, ev) : {E.Def.hits(k, T, _, g) == False{} : Bool}; H.no_or(Y.Marks.has(k, g), Bool.or(E.Term.hits(T, g), Y.Marks.has(k, g)), a, H.no_or(E.Term.hits(T, g), Y.Marks.has(k, g), t, a)))}

# a book with heads of another one names nothing that goes when the other one does not
def heads_stays(a: Defs(), b: Defs(), +g: Nm.Trie<Bool>, h: Hd.Heads(a, b), st: Eu.Stays(b, g)) -> Eu.Stays(a, g):
  match a b h st:
    case Nil{} _ _ _:
      Unit{}
    case Con{_, _} Nil{} h _:
      Empty.absurd(Eu.Stays(a, g), h)
    case Con{Bk.Def{+k, +T, +v, o}, +r} Con{Bk.Def{k2, T2, v2, o2}, +r2} Tuple{ek, Tuple{eT, Tuple{hb, h}}} Sp.And{x, rest}:
      Sp.And{stay_heads(g, k, T, v, o, k2, T2, v2, o2, ek, eT, hb, x), heads_stays(r, r2, g, h, rest)}

def stood_far(m: Maybe<&2, Nm.Trie<Bool>>, +i: D.Instance, +w: World(), +c: Sl.Change, +k: Name(), +s: Small(), +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>, +e: Fl.Fits(Sl.Instance.open(i), w),
  em: {Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c)) == m : Maybe<&2, Nm.Trie<Bool>>}, hf: Is(O.Kept.far(m, k)), x: Sp.Stood<D.Instance.fill(i, w), k, s>) -> Sp.Stood<After(i, w, c), k, O.Marks.cut(s, m)>:
  match m x:
    case None{} _:
      K.ff(Sp.Stood<After(i, w, c), k, s>, hf)
    case Some{+g} Sp.Stood{+bs, +j, +ks, f0, at, +hk, +small, +closed, +once, sl}:
      +f = D.Instance.fill(i, w)
      +a = After(i, w, c)
      +n = Sl.Change.name(c)
      +xu = Sh.Shelf.users(x0)
      +ex : Sp.Shelf.For<xu, f> = Sp.For.users{x0, ex0, {==}}
      +wk = Eu.walk(xu, n, g, em)
      +hng = Eu.gone_n(xu, n, g, wk, Eu.Rf(xu), {==})
      +hkg = H.not_is(Y.Marks.has(k, g), hf)
      +O = Out(ks, g)
      +L = O.Marks.less(s, g)
      +A = D.Defs.keep(bs, ks)
      +B = Sp.Small.defs(f, s)
      +hO = out_within(ks, g)
      +hkO = out_has(ks, g, k, hk, hkg)
      +sb = Pk.keep_sub(bs, ks, O, hO)
      +stb = heads_stays(A, B, g, small, small_stays(f, s, g, Eu.stays_all(xu, f, ex, n, g, wk)))
      +ca : Is(Sl.Defs.within(D.Defs.keep(A, ks), ks)) = (%Pk.keep_sub(bs, ks, ks, Pb.within_self(ks)) : Is(Sl.Defs.within(_, ks)); closed)
      +cl : Is(Sl.Defs.within(D.Defs.keep(bs, O), O)) = (%Equal.sym(Defs(), D.Defs.keep(bs, O), D.Defs.keep(A, O), sb) : Is(Sl.Defs.within(_, O)); out_closed(A, ks, g, ca, stb))
      +hn : Small.names(f, s, ks) = (%Ok.heads_names(A, B, small) : Is(Th.Names.within(_, ks)); names_keep(bs, ks))
      +sl2 = small_less(f, s, g, ks, hn)
      +hL : {Nm.Trie.get(Bool, n, L) == None{} : Maybe<&2, Bool>} = Equal.trans(Maybe<&2, Bool>, Nm.Trie.get(Bool, n, L), O.Marks.less.if(Y.Marks.has(n, g), Nm.Trie.get(Bool, n, s)), None{}, get_less(s, g, n),
        (%Equal.sym(Bool, Y.Marks.has(n, g), True{}, hng) : {O.Marks.less.if(_, Nm.Trie.get(Bool, n, s)) == None{} : Maybe<&2, Bool>}; {==}))
      +ea = small_other(i, w, c, L, hL, e)
      +hd : Hd.Heads(D.Defs.keep(bs, O), Sp.Small.defs(a, L)) =
        (%Equal.sym(Defs(), Sp.Small.defs(a, L), Sp.Small.defs(f, L), ea) : Hd.Heads(D.Defs.keep(bs, O), _); %Equal.sym(Defs(), Sp.Small.defs(f, L), D.Defs.keep(B, O), sl2) : Hd.Heads(D.Defs.keep(bs, O), _);
         %Equal.sym(Defs(), D.Defs.keep(bs, O), D.Defs.keep(A, O), sb) : Hd.Heads(_, D.Defs.keep(B, O)); Pk.heads_keep(A, B, O, small))
      +on : {Sl.Defs.count(a, k) == 1n : Nat} = Equal.trans(Nat, Sl.Defs.count(a, k), Sl.Defs.count(f, k), 1n, count_other(i, w, c, k, other_name(k, n, g, hkg, hng), e), once)
      +s1 = Pk.seal_less(bs, j, A, B, Sl.Defs.is_opaque(B, k), O, sl)
      +eo : {Sl.Defs.is_opaque(B, k) == Sl.Defs.is_opaque(Sp.Small.defs(a, L), k) : Bool} =
        Equal.trans(Bool, Sl.Defs.is_opaque(B, k), Sl.Defs.is_opaque(D.Defs.keep(B, O), k), Sl.Defs.is_opaque(Sp.Small.defs(a, L), k), Equal.sym(Bool, Sl.Defs.is_opaque(D.Defs.keep(B, O), k), Sl.Defs.is_opaque(B, k), opaque_keep(B, O, k, hkO)),
          (%sl2 : {Sl.Defs.is_opaque(_, k) == Sl.Defs.is_opaque(Sp.Small.defs(a, L), k) : Bool}; %Equal.sym(Defs(), Sp.Small.defs(a, L), Sp.Small.defs(f, L), ea) : {Sl.Defs.is_opaque(Sp.Small.defs(f, L), k) == Sl.Defs.is_opaque(_, k) : Bool}; {==}))
      +s2 : Se.Seal<bs, j, D.Defs.keep(bs, O), Sp.Small.defs(a, L), Sl.Defs.is_opaque(Sp.Small.defs(a, L), k)> =
        (%eo : Se.Seal<bs, j, D.Defs.keep(bs, O), Sp.Small.defs(a, L), _>; %Equal.sym(Defs(), Sp.Small.defs(a, L), Sp.Small.defs(f, L), ea) : Se.Seal<bs, j, D.Defs.keep(bs, O), _, Sl.Defs.is_opaque(B, k)>;
         %Equal.sym(Defs(), Sp.Small.defs(f, L), D.Defs.keep(B, O), sl2) : Se.Seal<bs, j, D.Defs.keep(bs, O), _, Sl.Defs.is_opaque(B, k)>; %Equal.sym(Defs(), D.Defs.keep(bs, O), D.Defs.keep(A, O), sb) : Se.Seal<bs, j, _, D.Defs.keep(B, O), Sl.Defs.is_opaque(B, k)>; s1)
      Sp.Stood{bs, j, O, f0, at, hkO, hd, cl, on, s2}

def small_case(same: Bool, far: Bool, +shown: List<&2, Name()>, +i: D.Instance, +w: World(), +c: Sl.Change, +s: Small(), +k: Name(), +typed: Bool, et: {Typed(i, w, c, Nm.Trie.get(Bool, Sl.Change.name(c), H.Known(Sl.Instance.book(i)))) == typed : Bool},
  e: Fl.Fits(Sl.Instance.open(i), w), +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>, es: {O.Small.stays(Nm.Trie.get(Bool, Sl.Change.name(c), s), typed) == same : Bool},
  ef: {O.Kept.far(Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c)), k) == far : Bool}, +x: Sp.Stood<D.Instance.fill(i, w), k, s>) ->
  Sp.One.Ok(After(i, w, c), k, O.One.small(same, far, s, shown, True{}, Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c)))):
  match same far:
    case True{} True{}:
      one_step(True{}, shown, i, w, c, s, k, typed, et, e, es, x)
    case True{} False{}:
      one_step(True{}, shown, i, w, c, s, k, typed, et, e, es, x)
    case False{} True{}:
      stood_far(Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c)), i, w, c, k, s, x0, ex0, e, {==}, ef, x)
    case False{} False{}:
      Unit{}

def small_false(same: Bool, far: Bool, -s: Small(), -shown: List<&2, Name()>, -gone: Maybe<&2, Nm.Trie<Bool>>, -ds: Defs(), -k: Name()) -> Sp.One.Ok(ds, k, O.One.small(same, far, s, shown, False{}, gone)):
  match same far:
    case True{} _:
      Unit{}
    case False{} True{}:
      Unit{}
    case False{} False{}:
      Unit{}

def one_after(o: Maybe<&2, O.One>, +i: D.Instance, +w: World(), +c: Sl.Change, +k: Name(), +typed: Bool, et: {Typed(i, w, c, Nm.Trie.get(Bool, Sl.Change.name(c), H.Known(Sl.Instance.book(i)))) == typed : Bool}, e: Fl.Fits(Sl.Instance.open(i), w),
  +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>, x: Sp.One.Ok(D.Instance.fill(i, w), k, o)) ->
  Sp.One.Ok(After(i, w, c), k, O.One.change(o, Sl.Change.name(c), typed, O.Kept.far(Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c)), k), Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c)))):
  match o:
    case None{}:
      Unit{}
    case Some{O.One{+s, +shown, True{}}}:
      small_case(O.Small.stays(Nm.Trie.get(Bool, Sl.Change.name(c), s), typed), O.Kept.far(Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c)), k), shown, i, w, c, s, k, typed, et, e, x0, ex0, {==}, {==}, x)
    case Some{O.One{+s, +shown, False{}}}:
      small_false(O.Small.stays(Nm.Trie.get(Bool, Sl.Change.name(c), s), typed), O.Kept.far(Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c)), k), s, shown, Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c)), After(i, w, c), k)
    case Some{O.One.kept{}}:
      kept_if(O.Kept.far(Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c)), k), i, w, c, k, x0, ex0, e, {==}, typed, x)

def ones_after(ones: Nm.Trie<O.One>, +i: D.Instance, +w: World(), +c: Sl.Change, +typed: Bool, +et: {Typed(i, w, c, Nm.Trie.get(Bool, Sl.Change.name(c), H.Known(Sl.Instance.book(i)))) == typed : Bool}, +e: Fl.Fits(Sl.Instance.open(i), w),
  +x0: Sh.Shelf, +ex0: Sp.Shelf.For<x0, D.Instance.fill(i, w)>, ok: Sp.Ones.Ok(D.Instance.fill(i, w), ones)) ->
  Sp.Ones.Ok(After(i, w, c), O.Ones.change(ones, Sl.Change.name(c), typed, Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c)))):
  match ones ok:
    case Nm.Trie.empty{} _:
      Unit{}
    case Nm.Trie.node{h, +k, +o, +lo, +hi} Sp.And{x, Sp.And{l, r}}:
      Sp.And{one_after(o, i, w, c, k, typed, et, e, x0, ex0, x), Sp.And{ones_after(lo, i, w, c, typed, et, e, x0, ex0, l), ones_after(hi, i, w, c, typed, et, e, x0, ex0, r)}}
