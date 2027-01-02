import Base
import ../../../Shared/proofs/kit.bend as K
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

def tree_of(-T: Data, a: Array<T>) -> TreeOf<T, a>:
  match a:
    case ALeaf{x}:
      TreeOf{Ar.Leaf{x}, {==}}
    case ANode{xs, ys}:
      {\{TreeOf: +a2 => ea => \{TreeOf: +b => eb => TreeOf{Ar.Node{a2, b}, (%Equal.sym(Array<T>, xs, Ar.arr(T, a2), ea) : {ANode{_, ys} == Ar.arr(T, Ar.Node{a2, b}) : Array<T>}; %Equal.sym(Array<T>, ys, Ar.arr(T, b), eb) : {ANode{Ar.arr(T, a2), _} == Ar.arr(T, Ar.Node{a2, b}) : Array<T>}; {==})}; \{}}; \{}} : @l2: TreeOf<T, xs> -> @r2: TreeOf<T, ys> -> TreeOf<T, ANode{xs, ys}>}(tree_of(T, xs), tree_of(T, ys))

# The store
# ---------

type StOf<-s: S.St> is Data:
  StOf{m: St.M, e: {s == St.st(m) : S.St}}

type WoOf<-w: S.World> is Data:
  WoOf{x: St.World, e: {w == St.wo(x) : S.World}}

def st_of(s: S.St) -> StOf<s>:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}:
      {\{TreeOf: a4 => ea2 => (-t2 = Ar.arr(S.Row, a4); \{TreeOf: b4 => eb2 => \{TreeOf: c4 => ec2 => \{WoOf: x => ex => (%Equal.sym(Array<S.Row>, rows, t2, ea2) : StOf<S.St{_, left, S.Stay{heads, mask, weak, n, g, new, w}}>; %Equal.sym(Array<S.Head>, heads, Ar.arr(S.Head, b4), eb2) : StOf<S.St{t2, left, S.Stay{_, mask, weak, n, g, new, w}}>; %Equal.sym(Array<S.Weak>, weak, Ar.arr(S.Weak, c4), ec2) : StOf<S.St{t2, left, S.Stay{Ar.arr(S.Head, b4), mask, _, n, g, new, w}}>; %Equal.sym(S.World, w, St.wo(x), ex) : StOf<S.St{t2, left, S.Stay{Ar.arr(S.Head, b4), mask, Ar.arr(S.Weak, c4), n, g, new, _}}>; StOf{St.M{a4, b4, mask, c4, n, g, new, left, x}, {==}}); \{}}; \{}}; \{}}); \{}} : @a5: TreeOf<S.Row, rows> -> @b5: TreeOf<S.Head, heads> -> @c5: TreeOf<S.Weak, weak> -> @d4: WoOf<w> -> StOf<S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}>}(tree_of(S.Row, rows), tree_of(S.Head, heads), tree_of(S.Weak, weak), {\{S.World: book => bm => defs => same => seen => log => logged => turn => mark => wtop => wera => open => {\{TreeOf: a2 => ea => (-t1 = Ar.arr(S.Head, a2); \{TreeOf: b2 => eb => (-t3 = Ar.arr(S.Def, b2); \{TreeOf: c2 => ec => \{TreeOf: d2 => ed => \{TreeOf: f2 => ef => (%Equal.sym(Array<S.Head>, book, t1, ea) : WoOf<S.World{_, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}>; %Equal.sym(Array<S.Def>, defs, t3, eb) : WoOf<S.World{t1, bm, _, same, seen, log, logged, turn, mark, wtop, wera, open}>; %Equal.sym(Array<S.Same>, same, Ar.arr(S.Same, c2), ec) : WoOf<S.World{t1, bm, t3, _, seen, log, logged, turn, mark, wtop, wera, open}>; %Equal.sym(Array<U32>, seen, Ar.arr(U32, d2), ed) : WoOf<S.World{t1, bm, t3, Ar.arr(S.Same, c2), _, log, logged, turn, mark, wtop, wera, open}>; %Equal.sym(Array<U32>, log, Ar.arr(U32, f2), ef) : WoOf<S.World{t1, bm, t3, Ar.arr(S.Same, c2), Ar.arr(U32, d2), _, logged, turn, mark, wtop, wera, open}>; WoOf{St.World{a2, bm, b2, c2, d2, f2, logged, turn, mark, wtop, wera, open}, {==}}); \{}}; \{}}; \{}}); \{}}); \{}} : @a3: TreeOf<S.Head, book> -> @b3: TreeOf<S.Def, defs> -> @c3: TreeOf<S.Same, same> -> @d3: TreeOf<U32, seen> -> @f3: TreeOf<U32, log> -> WoOf<S.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}>}(tree_of(S.Head, book), tree_of(S.Def, defs), tree_of(S.Same, same), tree_of(U32, seen), tree_of(U32, log)); \{}} : @w2: S.World -> WoOf<w2>}(w))

# a store and a number
type PairOf<-r: S.St & U32> is Data:
  PairOf{m: St.M, x: U32, e: {r == (St.st(m), x) : S.St & U32}}

def pair_of(r: S.St & U32) -> PairOf<r>:
  (s, x) = r
  {\{StOf: m => e => (%Equal.sym(S.St, s, St.st(m), e) : PairOf<(_, x)>; PairOf{m, x, {==}}); \{}} : @o2: StOf<s> -> PairOf<(s, x)>}(st_of(s))

# The names
# ---------

type NM is Data:
  NM{rows: Ar.Tree<R.Letter>, heads: Ar.Tree<U32>, mask: U32, count: U32, room: U32, dense: Ar.Tree<U32>, used: U32, most: U32}

def na(n: NM) -> R.Names:
  match n:
    case NM{rows, heads, mask, count, room, dense, used, most}:
      R.Names{Ar.arr(R.Letter, rows), Ar.arr(U32, heads), mask, count, room, Ar.arr(U32, dense), used, most}

def Reader.st(m: St.M, n: NM, order: Ar.Tree<U32>, count: U32) -> R.Reader:
  R.Reader{St.st(m), na(n), Nil{}, Ar.arr(U32, order), count, True{}}


type NaOf<-n: R.Names> is Data:
  NaOf{x: NM, e: {n == na(x) : R.Names}}

def na_of(n: R.Names) -> NaOf<n>:
  match n:
    case R.Names{rows, heads, mask, count, room, dense, used, most}:
      {\{TreeOf: a2 => ea => \{TreeOf: b2 => eb => \{TreeOf: c2 => ec => (%Equal.sym(Array<R.Letter>, rows, Ar.arr(R.Letter, a2), ea) : NaOf<R.Names{_, heads, mask, count, room, dense, used, most}>; %Equal.sym(Array<U32>, heads, Ar.arr(U32, b2), eb) : NaOf<R.Names{Ar.arr(R.Letter, a2), _, mask, count, room, dense, used, most}>; %Equal.sym(Array<U32>, dense, Ar.arr(U32, c2), ec) : NaOf<R.Names{Ar.arr(R.Letter, a2), Ar.arr(U32, b2), mask, count, room, _, used, most}>; NaOf{NM{a2, b2, mask, count, room, c2, used, most}, {==}}); \{}}; \{}}; \{}} : @a3: TreeOf<R.Letter, rows> -> @b3: TreeOf<U32, heads> -> @c3: TreeOf<U32, dense> -> NaOf<R.Names{rows, heads, mask, count, room, dense, used, most}>}(tree_of(R.Letter, rows), tree_of(U32, heads), tree_of(U32, dense))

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

def re_of(r: R.Reader) -> ReOf<r>:
  match r:
    case R.Reader{s, n, st, order, count, bad}:
      {\{StOf: a2 => ea => \{NaOf: b2 => eb => \{TreeOf: c2 => ec => (%Equal.sym(S.St, s, St.st(a2), ea) : ReOf<R.Reader{_, n, st, order, count, bad}>; %Equal.sym(R.Names, n, na(b2), eb) : ReOf<R.Reader{St.st(a2), _, st, order, count, bad}>; %Equal.sym(Array<U32>, order, Ar.arr(U32, c2), ec) : ReOf<R.Reader{St.st(a2), na(b2), st, _, count, bad}>; ReOf{RD{a2, b2, st, c2, count, bad}, {==}}); \{}}; \{}}; \{}} : @a3: StOf<s> -> @b3: NaOf<n> -> @c3: TreeOf<U32, order> -> ReOf<R.Reader{s, n, st, order, count, bad}>}(st_of(s), na_of(n), tree_of(U32, order))

type CD is Data:
  CD{r: RD, us: Ar.Tree<U32>, room: U32, known: Kn.Known, whole: Bool, steps: U32, most: U32, reads: U32}

def co(c: CD) -> C.Core:
  match c:
    case CD{r, us, room, known, whole, steps, most, reads}:
      C.Core{re(r), Ar.arr(U32, us), room, known, whole, steps, most, reads}

type CoOf<-c: C.Core> is Data:
  CoOf{x: CD, e: {c == co(x) : C.Core}}
