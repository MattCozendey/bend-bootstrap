import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../store.bend as S
import ../read.bend as R
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St
import ./top_data.bend as Da
import ./top_dead.bend as De

# A reader that has given up
# ==========================
#
# It saw bytes that are no book, or has no step left, or no room for a name. No token changes that.

def NoRoom(n: R.Names) -> Bool:
  match n:
    case R.Names{_, _, _, _, room, _, _, _}:
      U32.is_zero(room)

def NoRoomN(r: R.Named) -> Bool:
  match r:
    case R.Named{n, _}:
      NoRoom(n)

def NM.room(n: Da.NM) -> U32:
  match n:
    case Da.NM{_, _, _, _, x, _, _, _}:
      x

type Full<-r: R.Named> is Data:
  Full{n: Da.NM, k: U32, e: {r == R.Named{Da.na(n), k} : R.Named}, d: {U32.is_zero(NM.room(n)) == True{} : Bool}}

type Named<-r: R.Named> is Data:
  Named{n: Da.NM, k: U32, e: {r == R.Named{Da.na(n), k} : R.Named}}

def named_go(-n: R.Names, k: U32, o: Da.NaOf<n>) -> Named<R.Named{n, k}>:
  match o:
    case Da.NaOf{x, e}:
      %Equal.sym(R.Names, n, Da.na(x), e) : Named<R.Named{_, k}>
      Named{x, k, {==}}

def named_of(r: R.Named) -> Named<r>:
  match r:
    case R.Named{n, k}:
      named_go(n, k, Da.na_of(n))

def room_na(n: Da.NM) -> {NoRoom(Da.na(n)) == U32.is_zero(NM.room(n)) : Bool}:
  match n:
    case Da.NM{rows, heads, mask, count, room, dense, used, most}:
      {==}

def full_of(-r: R.Named, p: Named<r>, h: {NoRoomN(r) == True{} : Bool}) -> Full<r>:
  match p:
    case Named{+n, k, +e}:
      Full{n, k, e,
        (%room_na(n) : {_ == True{} : Bool};
         %e : {NoRoomN(_) == True{} : Bool}; h)}

def put(way: Nat, i: U32, rows: Array<R.Letter>, heads: Array<U32>, mask: U32, +count: U32, room: U32, dense: Array<U32>, used: U32, most: U32, h: U32, first: U32, b: U32, prev: U32, d: {U32.is_zero(room) == True{} : Bool}) ->
  {NoRoomN(R.Name.put(way, i, rows, heads, mask, count, room, dense, used, most, h, first, b, prev)) == True{} : Bool}:
  match way:
    case 0n:
      d
    case 1n:
      d
    case 2n+_:
      {==}

def found(w: R.Seek, heads: Array<U32>, mask: U32, +count: U32, +room: U32, dense: Array<U32>, used: U32, most: U32, h: U32, first: U32, b: U32, prev: U32, d: {U32.is_zero(room) == True{} : Bool}) ->
  {NoRoomN(R.Name.found(w, heads, mask, count, room, dense, used, most, h, first, b, prev)) == True{} : Bool}:
  match w:
    case R.Seek{rows, +i, _}:
      put(Bool.pick(Nat, U32.is_zero(i), Bool.pick(Nat, U32.is_lt(count, room), 1n, 2n), 0n), i, rows, heads, mask, count, room, dense, used, most, h, first, b, prev, d)

def first(r: Array<U32> & U32, rows: Array<R.Letter>, mask: U32, count: U32, room: U32, dense: Array<U32>, used: U32, most: U32, h: U32, +b: U32, +prev: U32, d: {U32.is_zero(room) == True{} : Bool}) ->
  {NoRoomN(R.Name.first(r, rows, mask, count, room, dense, used, most, h, b, prev)) == True{} : Bool}:
  (heads, +fi) = r
  found(R.Seek.go(S.Steps.of(fi), R.Seek{rows, fi, U32.is_zero(fi)}, b, prev), heads, mask, count, room, dense, used, most, h, fi, b, prev, d)

def guessed(hit: Bool, rows: Array<R.Letter>, heads: Array<U32>, +mask: U32, count: U32, room: U32, dense: Array<U32>, used: U32, most: U32, +b: U32, +prev: U32, i: U32, d: {U32.is_zero(room) == True{} : Bool}) ->
  {NoRoomN(R.Name.guessed(hit, rows, heads, mask, count, room, dense, used, most, b, prev, i)) == True{} : Bool}:
  match hit:
    case True{}:
      d
    case False{}:
      +h = U32.and(R.Letter.hash(b, prev), mask)
      first(Array.get(U32, heads, h), rows, mask, count, room, dense, used, most, h, b, prev, d)

def guess(r: Array<R.Letter> & R.Letter, heads: Array<U32>, mask: U32, +count: U32, room: U32, dense: Array<U32>, used: U32, most: U32, +b: U32, +prev: U32, +i: U32, d: {U32.is_zero(room) == True{} : Bool}) ->
  {NoRoomN(R.Name.guess(r, heads, mask, count, room, dense, used, most, b, prev, i)) == True{} : Bool}:
  match r:
    case (rows, R.Letter{b2, prev2, _}):
      guessed(Bool.and(U32.is_lt(i, count), U32.is_zero(U32.or(U32.xor(b, b2), U32.xor(prev, prev2)))), rows, heads, mask, count, room, dense, used, most, b, prev, i, d)

def byte(n: Da.NM, +b: U32, +prev: U32, d: {U32.is_zero(NM.room(n)) == True{} : Bool}) -> {NoRoomN(R.Name.byte(Da.na(n), b, prev)) == True{} : Bool}:
  match n:
    case Da.NM{rows, heads, mask, count, room, dense, used, most}:
      +i = U32.inc(prev)
      guess(Array.get(R.Letter, Ar.arr(R.Letter, rows), i), Ar.arr(U32, heads), mask, count, room, Ar.arr(U32, dense), used, most, b, prev, i, d)

def number(way: Nat, dense: Array<U32>, k: U32, x: U32, rows: Array<R.Letter>, heads: Array<U32>, mask: U32, count: U32, room: U32, +used: U32, most: U32, d: {U32.is_zero(room) == True{} : Bool}) ->
  {NoRoomN(R.Name.number(way, dense, k, x, rows, heads, mask, count, room, used, most)) == True{} : Bool}:
  match way:
    case 0n:
      d
    case 1n:
      d
    case 2n+_:
      {==}

def numbered(r: Array<U32> & U32, k: U32, rows: Array<R.Letter>, heads: Array<U32>, mask: U32, count: U32, room: U32, +used: U32, +most: U32, d: {U32.is_zero(room) == True{} : Bool}) ->
  {NoRoomN(R.Name.numbered(r, k, rows, heads, mask, count, room, used, most)) == True{} : Bool}:
  (dense, +x) = r
  number(Bool.pick(Nat, U32.is_zero(x), Bool.pick(Nat, U32.is_lt(used, most), 1n, 2n), 0n), dense, k, x, rows, heads, mask, count, room, used, most, d)

def dense(n: Da.NM, +k: U32, d: {U32.is_zero(NM.room(n)) == True{} : Bool}) -> {NoRoomN(R.Name.dense(Da.na(n), k)) == True{} : Bool}:
  match n:
    case Da.NM{rows, heads, mask, count, room, dense, used, most}:
      numbered(Array.get(U32, Ar.arr(U32, dense), k), k, Ar.arr(R.Letter, rows), Ar.arr(U32, heads), mask, count, room, used, most, d)

# Readers
# -------

type Out<-m: St.M, -n: Da.NM> is Data:
  Out.steps{e: {U32.is_zero(St.M.left(m)) == True{} : Bool}}
  Out.room{e: {U32.is_zero(NM.room(n)) == True{} : Bool}}

type Over<-r: R.Reader> is Data:
  Over.bad{m: St.M, n: Da.NM, st: List<&2, U32>, order: Lf.Leaf<U32>, count: U32, e: {r == R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, True{}} : R.Reader}}
  Over.out{m: St.M, n: Da.NM, st: List<&2, U32>, order: Lf.Leaf<U32>, count: U32, bad: Bool, o: Out<m, n>, e: {r == R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad} : R.Reader}}

def pushed(+m: St.M, +n: Da.NM, o: Out<m, n>, +order: Lf.Leaf<U32>, +count: U32, +st: List<&2, U32>, +x: U32) -> Over<R.Reader.push(St.st(m), Da.na(n), Ar.arr(U32, order), count, st, x)>:
  Over.out{m, n, Con{x, st}, order, count, False{}, o, {==}}

def no(+m: St.M, +n: Da.NM, +order: Lf.Leaf<U32>, +count: U32) -> Over<R.Reader.no(St.st(m), Da.na(n), Ar.arr(U32, order), count)>:
  Over.bad{m, n, Nil{}, order, count, {==}}

def made_gone(+n: Da.NM, -r: S.St & U32, g: De.Gone<r>, +order: Lf.Leaf<U32>, +count: U32, +st: List<&2, U32>) -> Over<R.Reader.made(r, Da.na(n), Ar.arr(U32, order), count, st)>:
  match g:
    case De.Gone{+m2, +x, e, d}:
      %Equal.sym(S.St & U32, r, (St.st(m2), x), e) : Over<R.Reader.made(_, Da.na(n), Ar.arr(U32, order), count, st)>
      pushed(m2, n, Out.steps{d}, order, count, st, x)

def made_room(+n: Da.NM, d: {U32.is_zero(NM.room(n)) == True{} : Bool}, -r: S.St & U32, p: Da.PairOf<r>, +order: Lf.Leaf<U32>, +count: U32, +st: List<&2, U32>) -> Over<R.Reader.made(r, Da.na(n), Ar.arr(U32, order), count, st)>:
  match p:
    case Da.PairOf{+m2, +x, e}:
      %Equal.sym(S.St & U32, r, (St.st(m2), x), e) : Over<R.Reader.made(_, Da.na(n), Ar.arr(U32, order), count, st)>
      pushed(m2, n, Out.room{d}, order, count, st, x)

# r: the store and the number that a term gives. g: with no step it has none
def made(-m: St.M, +n: Da.NM, o: Out<m, n>, -r: S.St & U32, p: Da.PairOf<r>, g: {U32.is_zero(St.M.left(m)) == True{} : Bool} -> De.Gone<r>, +order: Lf.Leaf<U32>, +count: U32, +st: List<&2, U32>) ->
  Over<R.Reader.made(r, Da.na(n), Ar.arr(U32, order), count, st)>:
  match o:
    case Out.steps{e}:
      made_gone(n, r, g(e), order, count, st)
    case Out.room{e}:
      made_room(n, e, r, p, order, count, st)

type NamedOut<-m: St.M, -r: R.Named> is Data:
  NamedOut{n: Da.NM, k: U32, e: {r == R.Named{Da.na(n), k} : R.Named}, o: Out<m, n>}

def named_full(-m: St.M, -r: R.Named, h: Full<r>) -> NamedOut<m, r>:
  match h:
    case Full{n, k, e, d}:
      NamedOut{n, k, e, Out.room{d}}

def named_steps(-m: St.M, -r: R.Named, h: Named<r>, d: {U32.is_zero(St.M.left(m)) == True{} : Bool}) -> NamedOut<m, r>:
  match h:
    case Named{n, k, e}:
      NamedOut{n, k, e, Out.steps{d}}

def named(-m: St.M, -n: Da.NM, o: Out<m, n>, -r: R.Named, p: Named<r>, g: {U32.is_zero(NM.room(n)) == True{} : Bool} -> {NoRoomN(r) == True{} : Bool}) -> NamedOut<m, r>:
  match o:
    case Out.steps{e}:
      named_steps(m, r, p, e)
    case Out.room{e}:
      named_full(m, r, full_of(r, p, g(e)))

def dense_out(-m: St.M, +n: Da.NM, o: Out<m, n>, +k: U32) -> NamedOut<m, R.Name.dense(Da.na(n), k)>:
  named(m, n, o, R.Name.dense(Da.na(n), k), named_of(R.Name.dense(Da.na(n), k)), d => dense(n, k, d))

def byte_out(-m: St.M, +n: Da.NM, o: Out<m, n>, +b: U32, +k: U32) -> NamedOut<m, R.Name.byte(Da.na(n), b, k)>:
  named(m, n, o, R.Name.byte(Da.na(n), b, k), named_of(R.Name.byte(Da.na(n), b, k)), d => byte(n, b, k, d))

def reader_named(+m: St.M, -r: R.Named, h: NamedOut<m, r>, +order: Lf.Leaf<U32>, +count: U32, +st: List<&2, U32>, +k: U32) -> Over<R.Reader.named(r, St.st(m), Ar.arr(U32, order), count, st, k)>:
  match h:
    case NamedOut{+n, +x, e, o}:
      %Equal.sym(R.Named, r, R.Named{Da.na(n), x}, e) : Over<R.Reader.named(_, St.st(m), Ar.arr(U32, order), count, st, k)>
      pushed(m, n, o, order, count, st, S.Ref.leaf(k, x))

def token_name(+m: St.M, -r: R.Named, h: NamedOut<m, r>, +order: Lf.Leaf<U32>, +count: U32, +st: List<&2, U32>) -> Over<R.Token.name(r, St.st(m), Ar.arr(U32, order), count, st)>:
  match h:
    case NamedOut{+n, +x, e, o}:
      %Equal.sym(R.Named, r, R.Named{Da.na(n), x}, e) : Over<R.Token.name(_, St.st(m), Ar.arr(U32, order), count, st)>
      pushed(m, n, o, order, count, st, x)

def with_label(+m: St.M, -r: R.Named, h: NamedOut<m, r>, +order: Lf.Leaf<U32>, +count: U32, +st: List<&2, U32>, +a: U32, +b: U32) -> Over<R.Reader.with_name(0n, r, St.st(m), Ar.arr(U32, order), count, st, a, b)>:
  match h:
    case NamedOut{+n, +x, e, o}:
      %Equal.sym(R.Named, r, R.Named{Da.na(n), x}, e) : Over<R.Reader.with_name(0n, _, St.st(m), Ar.arr(U32, order), count, st, a, b)>
      made(m, n, o, S.Mk(St.st(m), 24, 0, x, a, 0, 0), Da.pair_of(S.Mk(St.st(m), 24, 0, x, a, 0, 0)), d => De.mk_gone(m, d, 24, 0, x, a, 0, 0), order, count, st)

def with_mat(+m: St.M, -r: R.Named, h: NamedOut<m, r>, +order: Lf.Leaf<U32>, +count: U32, +st: List<&2, U32>, +a: U32, +b: U32) -> Over<R.Reader.with_name(1n, r, St.st(m), Ar.arr(U32, order), count, st, a, b)>:
  match h:
    case NamedOut{+n, +x, e, o}:
      %Equal.sym(R.Named, r, R.Named{Da.na(n), x}, e) : Over<R.Reader.with_name(1n, _, St.st(m), Ar.arr(U32, order), count, st, a, b)>
      made(m, n, o, S.Mk.mat(St.st(m), x, a, b), Da.pair_of(S.Mk.mat(St.st(m), x, a, b)), d => De.mat(m, d, x, a, b), order, count, st)

def token_byte(none: Bool, +b: U32, +m: St.M, +n: Da.NM, o: Out<m, n>, +order: Lf.Leaf<U32>, +count: U32, +st: List<&2, U32>, +k: U32) -> Over<R.Token.byte.if(none, b, St.st(m), Da.na(n), Ar.arr(U32, order), count, st, k)>:
  match none:
    case True{}:
      no(m, n, order, count)
    case False{}:
      token_name(m, R.Name.byte(Da.na(n), b, k), byte_out(m, n, o, b, k), order, count, st)

def reader_var(fits: Bool, +m: St.M, +n: Da.NM, o: Out<m, n>, +order: Lf.Leaf<U32>, +count: U32, +st: List<&2, U32>, +i: U32) -> Over<R.Reader.var(fits, St.st(m), Da.na(n), Ar.arr(U32, order), count, st, i)>:
  match fits:
    case True{}:
      pushed(m, n, o, order, count, st, S.Ref.var(i))
    case False{}:
      no(m, n, order, count)

def reader_defs(empty: Bool, +m: St.M, +n: Da.NM, o: Out<m, n>, +order: Lf.Leaf<U32>, +count: U32) -> Over<R.Reader.defs(empty, St.st(m), Da.na(n), Ar.arr(U32, order), count)>:
  match empty:
    case True{}:
      Over.out{m, n, [0], order, count, False{}, o, {==}}
    case False{}:
      no(m, n, order, count)

# m with the def x at the number k
def With.def(m: St.M, +k: U32, x: S.Def) -> St.M:
  match m:
    case St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}:
      St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, P.With(S.Def, defs, k, x), same, seen, log, logged, turn, mark, wtop, wera, open}}

def store_eq(m: St.M, +k: U32, +x: S.Def) -> {R.Def.store(St.st(m), k, x) == St.st(With.def(m, k, x)) : S.St}:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}}:
      Equal.cong(Array<S.Def>, S.St,
        d => S.St{Ar.arr(S.Row, rows), left, S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, S.World{Ar.arr(S.Head, book), bm, d, Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, wtop, wera, open}}},
        Array.set(S.Def, Ar.arr(S.Def, defs), k, x), Ar.arr(S.Def, P.With(S.Def, defs, k, x)), P.set_is(S.Def, defs, k, x))

def with_left(m: St.M, -k: U32, -x: S.Def) -> {St.M.left(With.def(m, k, x)) == St.M.left(m) : U32}:
  match m:
    case St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}:
      {==}

def with_out(+m: St.M, -n: Da.NM, -k: U32, -x: S.Def, o: Out<m, n>) -> Out<With.def(m, k, x), n>:
  match o:
    case Out.steps{e}:
      Out.steps{(%Equal.sym(U32, St.M.left(With.def(m, k, x)), St.M.left(m), with_left(m, k, x)) : {U32.is_zero(_) == True{} : Bool}; e)}
    case Out.room{e}:
      Out.room{e}

def reader_def(closed: Bool, +m: St.M, -r: R.Named, h: NamedOut<m, r>, +order: Lf.Leaf<U32>, +count: U32, +st: List<&2, U32>, +o: U32, +v: U32, +ty: U32) -> Over<R.Reader.def(r, closed, St.st(m), Ar.arr(U32, order), count, st, o, v, ty)>:
  match closed h:
    case True{} NamedOut{+n, +k, e, u}:
      +x : S.Def = S.Def{U32.sub(R.DEFS(), count), ty, v, o}
      %Equal.sym(R.Named, r, R.Named{Da.na(n), k}, e) : Over<R.Reader.def(_, True{}, St.st(m), Ar.arr(U32, order), count, st, o, v, ty)>
      %Equal.sym(S.St, R.Def.store(St.st(m), k, x), St.st(With.def(m, k, x)), store_eq(m, k, x)) : Over<R.Reader.push(_, Da.na(n), Array.set(U32, Ar.arr(U32, order), count, k), U32.inc(count), st, 0)>
      %Equal.sym(Array<U32>, Array.set(U32, Ar.arr(U32, order), count, k), Ar.arr(U32, P.With(U32, order, count, k)), P.set_is(U32, order, count, k)) : Over<R.Reader.push(St.st(With.def(m, k, x)), Da.na(n), _, U32.inc(count), st, 0)>
      pushed(With.def(m, k, x), n, with_out(m, n, k, x, u), P.With(U32, order, count, k), U32.inc(count), st, 0)
    case False{} NamedOut{+n, +k, e, u}:
      %Equal.sym(R.Named, r, R.Named{Da.na(n), k}, e) : Over<R.Reader.def(_, False{}, St.st(m), Ar.arr(U32, order), count, st, o, v, ty)>
      no(m, n, order, count)

# Tokens
# ------

def high(t: Nat, +m: St.M, +n: Da.NM, +o: Out<m, n>, +order: Lf.Leaf<U32>, +count: U32, st: List<&2, U32>) -> Over<R.Token.high(t, St.st(m), Da.na(n), Ar.arr(U32, order), count, st)>:
  match t st:
    case 0n Con{+T, Con{+x, +rest}}:
      made(m, n, o, S.Mk.two(St.st(m), 5, 0, x, T, 0), Da.pair_of(S.Mk.two(St.st(m), 5, 0, x, T, 0)), d => De.two(m, d, 5, 0, x, T, 0), order, count, rest)
    case 1n Con{+f, Con{+v, Con{+q, +rest}}}:
      made(m, n, o, S.Mk.two(St.st(m), 6, q, v, f, 1), Da.pair_of(S.Mk.two(St.st(m), 6, q, v, f, 1)), d => De.two(m, d, 6, q, v, f, 1), order, count, rest)
    case 2n Con{+q, +rest}:
      made(m, n, o, S.Mk.one(St.st(m), 19, 0, q, 0), Da.pair_of(S.Mk.one(St.st(m), 19, 0, q, 0)), d => De.one(m, d, 19, 0, q, 0), order, count, rest)
    case 3n Con{+b, Con{+a, +rest}}:
      made(m, n, o, S.Mk.two(St.st(m), 8, 0, a, b, 0), Da.pair_of(S.Mk.two(St.st(m), 8, 0, a, b, 0)), d => De.two(m, d, 8, 0, a, b, 0), order, count, rest)
    case 4n Con{+b, Con{+a, Con{+q, +rest}}}:
      made(m, n, o, S.Mk.two(St.st(m), 17, R.Bound.mask(q, b), a, b, 1), Da.pair_of(S.Mk.two(St.st(m), 17, R.Bound.mask(q, b), a, b, 1)), d => De.two(m, d, 17, R.Bound.mask(q, b), a, b, 1), order, count, rest)
    case 5n Con{+f, Con{+q, +rest}}:
      made(m, n, o, S.Mk.one(St.st(m), 9, q, f, 1), Da.pair_of(S.Mk.one(St.st(m), 9, q, f, 1)), d => De.one(m, d, 9, q, f, 1), order, count, rest)
    case 6n Con{+x, Con{+f, Con{+q, +rest}}}:
      made(m, n, o, S.Mk.app(St.st(m), q, f, x), Da.pair_of(S.Mk.app(St.st(m), q, f, x)), d => De.app(m, d, q, f, x), order, count, rest)
    case 7n Con{+b, Con{+a, Con{+q, +rest}}}:
      made(m, n, o, S.Mk.two(St.st(m), 18, R.Bound.mask(q, b), a, b, 1), Da.pair_of(S.Mk.two(St.st(m), 18, R.Bound.mask(q, b), a, b, 1)), d => De.two(m, d, 18, R.Bound.mask(q, b), a, b, 1), order, count, rest)
    case 8n Con{+b, Con{+a, Con{+q, +rest}}}:
      made(m, n, o, S.Mk.tup(St.st(m), q, a, b), Da.pair_of(S.Mk.tup(St.st(m), q, a, b)), d => De.tup(m, d, q, a, b), order, count, rest)
    case 9n Con{+h, +rest}:
      made(m, n, o, S.Mk.one(St.st(m), 10, 0, h, 0), Da.pair_of(S.Mk.one(St.st(m), 10, 0, h, 0)), d => De.one(m, d, 10, 0, h, 0), order, count, rest)
    case 10n Con{+ks, +rest}:
      pushed(m, n, o, order, count, rest, S.Labels.enum(ks))
    case 11n Con{+k, +rest}:
      reader_named(m, R.Name.dense(Da.na(n), k), dense_out(m, n, o, k), order, count, rest, 15)
    case 12n Con{+b, Con{+h, Con{+k, +rest}}}:
      with_mat(m, R.Name.dense(Da.na(n), k), dense_out(m, n, o, k), order, count, rest, h, b)
    case 13n +rest:
      pushed(m, n, o, order, count, rest, S.EFQ())
    case 14n Con{+T, Con{+b, Con{+a, +rest}}}:
      made(m, n, o, S.Mk.three(St.st(m), 21, a, b, T, 0), Da.pair_of(S.Mk.three(St.st(m), 21, a, b, T, 0)), d => De.three(m, d, 21, a, b, T, 0), order, count, rest)
    case 15n +rest:
      pushed(m, n, o, order, count, rest, S.RFL())
    case 16n Con{+f, Con{+Q, Con{+e, +rest}}}:
      made(m, n, o, S.Mk.three(St.st(m), 7, e, Q, f, 2), Da.pair_of(S.Mk.three(St.st(m), 7, e, Q, f, 2)), d => De.three(m, d, 7, e, Q, f, 2), order, count, rest)
    case 0n Nil{}:
      no(m, n, order, count)
    case 0n Con{_, Nil{}}:
      no(m, n, order, count)
    case 1n Nil{}:
      no(m, n, order, count)
    case 1n Con{_, Nil{}}:
      no(m, n, order, count)
    case 1n Con{_, Con{_, Nil{}}}:
      no(m, n, order, count)
    case 2n Nil{}:
      no(m, n, order, count)
    case 3n Nil{}:
      no(m, n, order, count)
    case 3n Con{_, Nil{}}:
      no(m, n, order, count)
    case 4n Nil{}:
      no(m, n, order, count)
    case 4n Con{_, Nil{}}:
      no(m, n, order, count)
    case 4n Con{_, Con{_, Nil{}}}:
      no(m, n, order, count)
    case 5n Nil{}:
      no(m, n, order, count)
    case 5n Con{_, Nil{}}:
      no(m, n, order, count)
    case 6n Nil{}:
      no(m, n, order, count)
    case 6n Con{_, Nil{}}:
      no(m, n, order, count)
    case 6n Con{_, Con{_, Nil{}}}:
      no(m, n, order, count)
    case 7n Nil{}:
      no(m, n, order, count)
    case 7n Con{_, Nil{}}:
      no(m, n, order, count)
    case 7n Con{_, Con{_, Nil{}}}:
      no(m, n, order, count)
    case 8n Nil{}:
      no(m, n, order, count)
    case 8n Con{_, Nil{}}:
      no(m, n, order, count)
    case 8n Con{_, Con{_, Nil{}}}:
      no(m, n, order, count)
    case 9n Nil{}:
      no(m, n, order, count)
    case 10n Nil{}:
      no(m, n, order, count)
    case 11n Nil{}:
      no(m, n, order, count)
    case 12n Nil{}:
      no(m, n, order, count)
    case 12n Con{_, Nil{}}:
      no(m, n, order, count)
    case 12n Con{_, Con{_, Nil{}}}:
      no(m, n, order, count)
    case 14n Nil{}:
      no(m, n, order, count)
    case 14n Con{_, Nil{}}:
      no(m, n, order, count)
    case 14n Con{_, Con{_, Nil{}}}:
      no(m, n, order, count)
    case 16n Nil{}:
      no(m, n, order, count)
    case 16n Con{_, Nil{}}:
      no(m, n, order, count)
    case 16n Con{_, Con{_, Nil{}}}:
      no(m, n, order, count)
    case 17n+_ _:
      no(m, n, order, count)

def of(t: Nat, +b: U32, +m: St.M, +n: Da.NM, +o: Out<m, n>, +order: Lf.Leaf<U32>, +count: U32, st: List<&2, U32>) -> Over<R.Token.of(t, b, St.st(m), Da.na(n), Ar.arr(U32, order), count, st)>:
  match t st:
    case 0n +st:
      pushed(m, n, o, order, count, st, 0)
    case 1n +st:
      pushed(m, n, o, order, count, st, 1)
    case 2n +st:
      pushed(m, n, o, order, count, st, 2)
    case 3n +st:
      pushed(m, n, o, order, count, st, 0)
    case 4n Con{+i, +rest}:
      pushed(m, n, o, order, count, rest, U32.min(U32.inc(i), S.LEVELS()))
    case 5n +st:
      pushed(m, n, o, order, count, st, 0)
    case 6n Con{+k, +rest}:
      token_byte(U32.is_zero(b), b, m, n, o, order, count, rest, k)
    case 7n +st:
      pushed(m, n, o, order, count, st, 0)
    case 8n Con{+k, Con{+ks, +rest}}:
      with_label(m, R.Name.dense(Da.na(n), k), dense_out(m, n, o, k), order, count, rest, ks, 0)
    case 9n +st:
      pushed(m, n, o, order, count, st, 0)
    case 10n +st:
      pushed(m, n, o, order, count, st, 1)
    case 11n +st:
      reader_defs(R.Stack.is_empty(st), m, n, o, order, count)
    case 12n Con{+u, Con{+v, Con{+ty, Con{+k, Con{+z, +rest}}}}}:
      reader_def(Bool.and(Bool.and(S.Ref.is_closed(ty), S.Ref.is_closed(v)), U32.is_lt(count, R.DEFS())), m, R.Name.dense(Da.na(n), k), dense_out(m, n, o, k), order, count, rest, u, v, ty)
    case 13n +st:
      Over.out{m, n, st, order, count, False{}, o, {==}}
    case 14n Con{+i, +rest}:
      reader_var(U32.is_lt(i, S.LEVELS()), m, n, o, order, count, rest, i)
    case 15n Con{+k, +rest}:
      reader_named(m, R.Name.dense(Da.na(n), k), dense_out(m, n, o, k), order, count, rest, 3)
    case 16n+u +st:
      high(u, m, n, o, order, count, st)
    case 4n Nil{}:
      no(m, n, order, count)
    case 6n Nil{}:
      no(m, n, order, count)
    case 8n Nil{}:
      no(m, n, order, count)
    case 8n Con{_, Nil{}}:
      no(m, n, order, count)
    case 12n Nil{}:
      no(m, n, order, count)
    case 12n Con{_, Nil{}}:
      no(m, n, order, count)
    case 12n Con{_, Con{_, Nil{}}}:
      no(m, n, order, count)
    case 12n Con{_, Con{_, Con{_, Nil{}}}}:
      no(m, n, order, count)
    case 12n Con{_, Con{_, Con{_, Con{_, Nil{}}}}}:
      no(m, n, order, count)
    case 14n Nil{}:
      no(m, n, order, count)
    case 15n Nil{}:
      no(m, n, order, count)

def token(-r: R.Reader, h: Over<r>, +tag: Word(8n), +b: Word(8n)) -> Over<R.Reader.token(r, tag, b)>:
  match h:
    case Over.bad{+m, +n, st, +order, +count, e}:
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, True{}}, e) : Over<R.Reader.token(_, tag, b)>
      no(m, n, order, count)
    case Over.out{+m, +n, st, +order, +count, True{}, o, e}:
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, True{}}, e) : Over<R.Reader.token(_, tag, b)>
      no(m, n, order, count)
    case Over.out{+m, +n, st, +order, +count, False{}, o, e}:
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, False{}}, e) : Over<R.Reader.token(_, tag, b)>
      of(Word.to_nat(8n, tag), Sd.Byte.to_u32(b), m, n, o, order, count, st)

# an odd byte at the end
def half(-r: R.Reader, h: Over<r>, -x: Word(8n)) -> Over<R.Reader.bytes([x], r)>:
  match h:
    case Over.bad{+m, +n, st, +order, +count, e}:
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, True{}}, e) : Over<R.Reader.bytes([x], _)>
      no(m, n, order, count)
    case Over.out{+m, +n, st, +order, +count, bad, o, e}:
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, e) : Over<R.Reader.bytes([x], _)>
      no(m, n, order, count)

def bytes(bs: List<&2, Word(8n)>, -r: R.Reader, h: Over<r>) -> Over<R.Reader.bytes(bs, r)>:
  match bs:
    case Nil{}:
      h
    case Con{x, Nil{}}:
      half(r, h, x)
    case Con{+tag, Con{+b, rest}}:
      bytes(rest, R.Reader.token(r, tag, b), token(r, h, tag, b))
