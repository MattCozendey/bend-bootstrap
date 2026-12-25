import Base
import ../../../Compiler/shared/wasm/kit.bend as K
import ../store.bend as S
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./state.bend as St

# The core as Data
# ================
#
# Each core is made of trees, so a proof may speak of it more than once.

type TreeOf<-T: Data, -a: Array<T>> is Data:
  TreeOf{t: Ar.Tree<T>, e: {a == Ar.arr(T, t) : Array<T>}}

def tree_node(-T: Data, -xs: Array<T>, -ys: Array<T>, l: TreeOf<T, xs>, r: TreeOf<T, ys>) -> TreeOf<T, ANode{xs, ys}>:
  match l r:
    case TreeOf{+a, ea} TreeOf{+b, eb}:
      TreeOf{Ar.Node{a, b},
        (%Equal.sym(Array<T>, xs, Ar.arr(T, a), ea) : {ANode{_, ys} == Ar.arr(T, Ar.Node{a, b}) : Array<T>};
         %Equal.sym(Array<T>, ys, Ar.arr(T, b), eb) : {ANode{Ar.arr(T, a), _} == Ar.arr(T, Ar.Node{a, b}) : Array<T>};
         {==})}

def tree_of(-T: Data, a: Array<T>) -> TreeOf<T, a>:
  match a:
    case ALeaf{x}:
      TreeOf{Ar.Leaf{x}, {==}}
    case ANode{xs, ys}:
      tree_node(T, xs, ys, tree_of(T, xs), tree_of(T, ys))

# The store
# ---------

type StOf<-s: S.St> is Data:
  StOf{m: St.M, e: {s == St.st(m) : S.St}}

type WoOf<-w: S.World> is Data:
  WoOf{x: St.World, e: {w == St.wo(x) : S.World}}

def wo_of.go(
  -book: Array<S.Head>, bm: U32, -defs: Array<S.Def>, -same: Array<S.Same>, -seen: Array<U32>, -log: Array<U32>, logged: U32, turn: U32, mark: U32, open: Bool,
  a: TreeOf<S.Head, book>, b: TreeOf<S.Def, defs>, c: TreeOf<S.Same, same>, d: TreeOf<U32, seen>, f: TreeOf<U32, log>
) -> WoOf<S.World{book, bm, defs, same, seen, log, logged, turn, mark, open}>:
  match a b c d f:
    case TreeOf{a, ea} TreeOf{b, eb} TreeOf{c, ec} TreeOf{d, ed} TreeOf{f, ef}:
      %Equal.sym(Array<S.Head>, book, Ar.arr(S.Head, a), ea) : WoOf<S.World{_, bm, defs, same, seen, log, logged, turn, mark, open}>
      %Equal.sym(Array<S.Def>, defs, Ar.arr(S.Def, b), eb) : WoOf<S.World{Ar.arr(S.Head, a), bm, _, same, seen, log, logged, turn, mark, open}>
      %Equal.sym(Array<S.Same>, same, Ar.arr(S.Same, c), ec) : WoOf<S.World{Ar.arr(S.Head, a), bm, Ar.arr(S.Def, b), _, seen, log, logged, turn, mark, open}>
      %Equal.sym(Array<U32>, seen, Ar.arr(U32, d), ed) : WoOf<S.World{Ar.arr(S.Head, a), bm, Ar.arr(S.Def, b), Ar.arr(S.Same, c), _, log, logged, turn, mark, open}>
      %Equal.sym(Array<U32>, log, Ar.arr(U32, f), ef) : WoOf<S.World{Ar.arr(S.Head, a), bm, Ar.arr(S.Def, b), Ar.arr(S.Same, c), Ar.arr(U32, d), _, logged, turn, mark, open}>
      WoOf{St.World{a, bm, b, c, d, f, logged, turn, mark, open}, {==}}

def wo_of(w: S.World) -> WoOf<w>:
  match w:
    case S.World{book, bm, defs, same, seen, log, logged, turn, mark, open}:
      wo_of.go(book, bm, defs, same, seen, log, logged, turn, mark, open, tree_of(S.Head, book), tree_of(S.Def, defs), tree_of(S.Same, same), tree_of(U32, seen), tree_of(U32, log))

def st_of.go(
  -rows: Array<S.Row>, -heads: Array<S.Head>, mask: U32, -weak: Array<S.Weak>, n: U32, g: U32, new: U32, left: U32, -w: S.World,
  a: TreeOf<S.Row, rows>, b: TreeOf<S.Head, heads>, c: TreeOf<S.Weak, weak>, d: WoOf<w>
) -> StOf<S.St{rows, heads, mask, weak, n, g, new, left, w}>:
  match a b c d:
    case TreeOf{a, ea} TreeOf{b, eb} TreeOf{c, ec} WoOf{x, ex}:
      %Equal.sym(Array<S.Row>, rows, Ar.arr(S.Row, a), ea) : StOf<S.St{_, heads, mask, weak, n, g, new, left, w}>
      %Equal.sym(Array<S.Head>, heads, Ar.arr(S.Head, b), eb) : StOf<S.St{Ar.arr(S.Row, a), _, mask, weak, n, g, new, left, w}>
      %Equal.sym(Array<S.Weak>, weak, Ar.arr(S.Weak, c), ec) : StOf<S.St{Ar.arr(S.Row, a), Ar.arr(S.Head, b), mask, _, n, g, new, left, w}>
      %Equal.sym(S.World, w, St.wo(x), ex) : StOf<S.St{Ar.arr(S.Row, a), Ar.arr(S.Head, b), mask, Ar.arr(S.Weak, c), n, g, new, left, _}>
      StOf{St.M{a, b, mask, c, n, g, new, left, x}, {==}}

def st_of(s: S.St) -> StOf<s>:
  match s:
    case S.St{rows, heads, mask, weak, n, g, new, left, w}:
      st_of.go(rows, heads, mask, weak, n, g, new, left, w, tree_of(S.Row, rows), tree_of(S.Head, heads), tree_of(S.Weak, weak), wo_of(w))

# a store and a number
type PairOf<-r: S.St & U32> is Data:
  PairOf{m: St.M, x: U32, e: {r == (St.st(m), x) : S.St & U32}}

def pair_of.go(-s: S.St, x: U32, o: StOf<s>) -> PairOf<(s, x)>:
  match o:
    case StOf{m, e}:
      %Equal.sym(S.St, s, St.st(m), e) : PairOf<(_, x)>
      PairOf{m, x, {==}}

def pair_of(r: S.St & U32) -> PairOf<r>:
  (s, x) = r
  pair_of.go(s, x, st_of(s))

# The names
# ---------

type NM is Data:
  NM{rows: Ar.Tree<R.Letter>, heads: Ar.Tree<U32>, mask: U32, count: U32, room: U32, dense: Ar.Tree<U32>, used: U32, most: U32}

def na(n: NM) -> R.Names:
  match n:
    case NM{rows, heads, mask, count, room, dense, used, most}:
      R.Names{Ar.arr(R.Letter, rows), Ar.arr(U32, heads), mask, count, room, Ar.arr(U32, dense), used, most}

type NaOf<-n: R.Names> is Data:
  NaOf{x: NM, e: {n == na(x) : R.Names}}

def na_of.go(-rows: Array<R.Letter>, -heads: Array<U32>, mask: U32, count: U32, room: U32, -dense: Array<U32>, used: U32, most: U32, a: TreeOf<R.Letter, rows>, b: TreeOf<U32, heads>, c: TreeOf<U32, dense>) ->
  NaOf<R.Names{rows, heads, mask, count, room, dense, used, most}>:
  match a b c:
    case TreeOf{a, ea} TreeOf{b, eb} TreeOf{c, ec}:
      %Equal.sym(Array<R.Letter>, rows, Ar.arr(R.Letter, a), ea) : NaOf<R.Names{_, heads, mask, count, room, dense, used, most}>
      %Equal.sym(Array<U32>, heads, Ar.arr(U32, b), eb) : NaOf<R.Names{Ar.arr(R.Letter, a), _, mask, count, room, dense, used, most}>
      %Equal.sym(Array<U32>, dense, Ar.arr(U32, c), ec) : NaOf<R.Names{Ar.arr(R.Letter, a), Ar.arr(U32, b), mask, count, room, _, used, most}>
      NaOf{NM{a, b, mask, count, room, c, used, most}, {==}}

def na_of(n: R.Names) -> NaOf<n>:
  match n:
    case R.Names{rows, heads, mask, count, room, dense, used, most}:
      na_of.go(rows, heads, mask, count, room, dense, used, most, tree_of(R.Letter, rows), tree_of(U32, heads), tree_of(U32, dense))

# The reader and the core
# -----------------------

type RD is Data:
  RD{m: St.M, n: NM, st: List<&2, U32>, order: Ar.Tree<U32>, count: U32, bad: Bool}

def re(r: RD) -> R.Reader:
  match r:
    case RD{m, n, st, order, count, bad}:
      R.Reader{St.st(m), na(n), st, Ar.arr(U32, order), count, bad}

type ReOf<-r: R.Reader> is Data:
  ReOf{x: RD, e: {r == re(x) : R.Reader}}

def re_of.go(-s: S.St, -n: R.Names, st: List<&2, U32>, -order: Array<U32>, count: U32, bad: Bool, a: StOf<s>, b: NaOf<n>, c: TreeOf<U32, order>) -> ReOf<R.Reader{s, n, st, order, count, bad}>:
  match a b c:
    case StOf{a, ea} NaOf{b, eb} TreeOf{c, ec}:
      %Equal.sym(S.St, s, St.st(a), ea) : ReOf<R.Reader{_, n, st, order, count, bad}>
      %Equal.sym(R.Names, n, na(b), eb) : ReOf<R.Reader{St.st(a), _, st, order, count, bad}>
      %Equal.sym(Array<U32>, order, Ar.arr(U32, c), ec) : ReOf<R.Reader{St.st(a), na(b), st, _, count, bad}>
      ReOf{RD{a, b, st, c, count, bad}, {==}}

def re_of(r: R.Reader) -> ReOf<r>:
  match r:
    case R.Reader{s, n, st, order, count, bad}:
      re_of.go(s, n, st, order, count, bad, st_of(s), na_of(n), tree_of(U32, order))

type CD is Data:
  CD{r: RD, us: Ar.Tree<U32>, room: U32, known: Kn.Known, whole: Bool, steps: U32, most: U32, reads: U32}

def co(c: CD) -> C.Core:
  match c:
    case CD{r, us, room, known, whole, steps, most, reads}:
      C.Core{re(r), Ar.arr(U32, us), room, known, whole, steps, most, reads}

type CoOf<-c: C.Core> is Data:
  CoOf{x: CD, e: {c == co(x) : C.Core}}

def co_of.go(-r: R.Reader, -us: Array<U32>, room: U32, known: Kn.Known, whole: Bool, steps: U32, most: U32, reads: U32, a: ReOf<r>, b: TreeOf<U32, us>) -> CoOf<C.Core{r, us, room, known, whole, steps, most, reads}>:
  match a b:
    case ReOf{a, ea} TreeOf{b, eb}:
      %Equal.sym(R.Reader, r, re(a), ea) : CoOf<C.Core{_, us, room, known, whole, steps, most, reads}>
      %Equal.sym(Array<U32>, us, Ar.arr(U32, b), eb) : CoOf<C.Core{re(a), _, room, known, whole, steps, most, reads}>
      CoOf{CD{a, b, room, known, whole, steps, most, reads}, {==}}

def co_of(c: C.Core) -> CoOf<c>:
  match c:
    case C.Core{r, us, room, known, whole, steps, most, reads}:
      co_of.go(r, us, room, known, whole, steps, most, reads, re_of(r), tree_of(U32, us))
