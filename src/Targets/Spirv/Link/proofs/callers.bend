# LAW: the callers that the linker keeps are the pieces that call a name
# ======================================================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/bittree.bend as Btp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./cell_table.bend as Ce
import ./cells_row.bend as R
import ./edit.bend as J
import ./first_slots.bend as S
import ./pieces.bend as P
import ./pieces_tree.bend as T
import ./sites.bend as Si
import ./trace.bend as Tc

def Tr() -> Data:
  Rl.Changes()

def Get(t: Tr(), i: Nat) -> Si.Piece():
  Bt.BitTree.get32(Rl.Fragment, t, U32.from_nat(i))

# the piece i of the callers of k
def At(+cl: Rl.Callers(), +k: S.Name(), i: Nat) -> Si.Piece():
  Get(Rl.Callers.get(cl, k), i)

def Fits(+i: Nat) -> Data:
  {N.fits(Nu.n32(), i) == True{} : Bool}

# One site
# --------

def keep.default(t: Tr()) -> {Maybe.default(&2, Tr(), Rl.Changes.keep(t), Bt.BitTree.none{}) == t : Tr()}:
  match t:
    case Bt.BitTree.none{}:
      {==}
    case Bt.BitTree.leaf{_}:
      {==}
    case Bt.BitTree.node{_, _}:
      {==}

def Del(j: U32, t: Tr()) -> Tr():
  match j:
    case U32{w}:
      Bt.BitTree.del(Rl.Fragment, Nu.n32(), w, t)

def del.default(j: U32, +t: Tr()) -> {Maybe.default(&2, Tr(), Rl.Changes.del(j, t), Bt.BitTree.none{}) == Del(j, t) : Tr()}:
  match j:
    case U32{+w}:
      keep.default(Bt.BitTree.del(Rl.Fragment, Nu.n32(), w, t))

def del.here(j: U32, +t: Tr()) -> {Bt.BitTree.get32(Rl.Fragment, Del(j, t), j) == None{} : Si.Piece()}:
  match j:
    case U32{+w}:
      Btp.get.del(Rl.Fragment, Nu.n32(), w, t)

def del.other(i: U32, j: U32, +t: Tr(), ne: {U32.is_eq(i, j) == False{} : Bool}) -> {Bt.BitTree.get32(Rl.Fragment, Del(j, t), i) == Bt.BitTree.get32(Rl.Fragment, t, i) : Si.Piece()}:
  match i j:
    case U32{+v} U32{+w}:
      Btp.get.del.other(Rl.Fragment, Nu.n32(), v, w, t, ne)

def get.set(+cl: Rl.Callers(), +key: S.Name(), +v: Maybe<&2, Tr()>) -> {Rl.Callers.get(Nm.Trie.set(Tr(), key, v, cl), key) == Maybe.default(&2, Tr(), v, Bt.BitTree.none{}) : Tr()}:
  Equal.cong(Maybe<&2, Tr()>, Tr(), m => Maybe.default(&2, Tr(), m, Bt.BitTree.none{}), Nm.Trie.get(Tr(), key, Nm.Trie.set(Tr(), key, v, cl)), v, Np.get.same(Tr(), key, v, cl))

def get.other(+cl: Rl.Callers(), +k: S.Name(), +key: S.Name(), +v: Maybe<&2, Tr()>, e: {Sd.Name.is_eq(k, key) == False{} : Bool}) -> {Rl.Callers.get(Nm.Trie.set(Tr(), key, v, cl), k) == Rl.Callers.get(cl, k) : Tr()}:
  Equal.cong(Maybe<&2, Tr()>, Tr(), m => Maybe.default(&2, Tr(), m, Bt.BitTree.none{}), Nm.Trie.get(Tr(), k, Nm.Trie.set(Tr(), key, v, cl)), Nm.Trie.get(Tr(), k, cl), Np.get.other(Tr(), k, key, v, cl, e))

def del.index(b: Bool, +i: Nat, +j: Nat, +t: Tr(), +x: Rl.Fragment, +fi: Fits(i), +fj: Fits(j), +e: {Nat.is_eq(i, j) == b : Bool}) -> {Get(Del(U32.from_nat(j), t), i) == Si.But(Si.Hits(b, x), Get(t, i)) : Si.Piece()}:
  match b:
    case True{}:
      %Equal.sym(Nat, i, j, K.eq.nat(i, j, e)) : {Get(Del(U32.from_nat(j), t), _) == None{} : Si.Piece()}
      del.here(U32.from_nat(j), t)
    case False{}:
      del.other(U32.from_nat(i), U32.from_nat(j), t, J.nat.ne.u32(i, j, fi, fj, e))

def set.index(b: Bool, +i: Nat, +j: Nat, +t: Tr(), +x: Rl.Fragment, +fi: Fits(i), +fj: Fits(j), +e: {Nat.is_eq(i, j) == b : Bool}) -> {Get(Bt.BitTree.set32(Rl.Fragment, t, U32.from_nat(j), x), i) == Si.Else(Si.Hits(b, x), Get(t, i)) : Si.Piece()}:
  match b:
    case True{}:
      %Equal.sym(Nat, i, j, K.eq.nat(i, j, e)) : {Get(Bt.BitTree.set32(Rl.Fragment, t, U32.from_nat(j), x), _) == Some{x} : Si.Piece()}
      Btp.get32.set(Rl.Fragment, U32.from_nat(j), x, t)
    case False{}:
      Btp.get32.other(Rl.Fragment, U32.from_nat(i), U32.from_nat(j), x, t, J.nat.ne.u32(i, j, fi, fj, e))

def drop.one(b: Bool, +cl: Rl.Callers(), +k: S.Name(), +key: S.Name(), +i: Nat, +j: Nat, +x: Rl.Fragment, +fi: Fits(i), +fj: Fits(j), +e: {Sd.Name.is_eq(k, key) == b : Bool}) ->
  {At(Nm.Trie.set(Tr(), key, Rl.Changes.del(U32.from_nat(j), Rl.Callers.get(cl, key)), cl), k, i) == Si.But(Si.Hits(b && Nat.is_eq(i, j), x), At(cl, k, i)) : Si.Piece()}:
  match b:
    case True{}:
      +t = Rl.Callers.get(cl, key)
      +v = Rl.Changes.del(U32.from_nat(j), t)
      %Equal.sym(S.Name(), k, key, Np.name.eq(k, key, e)) : {At(Nm.Trie.set(Tr(), key, v, cl), _, i) == Si.But(Si.Hits(Nat.is_eq(i, j), x), At(cl, _, i)) : Si.Piece()}
      %Equal.sym(Tr(), Rl.Callers.get(Nm.Trie.set(Tr(), key, v, cl), key), Del(U32.from_nat(j), t), Equal.trans(Tr(), Rl.Callers.get(Nm.Trie.set(Tr(), key, v, cl), key), Maybe.default(&2, Tr(), v, Bt.BitTree.none{}), Del(U32.from_nat(j), t),
        get.set(cl, key, v), del.default(U32.from_nat(j), t))) : {Get(_, i) == Si.But(Si.Hits(Nat.is_eq(i, j), x), Get(t, i)) : Si.Piece()}
      del.index(Nat.is_eq(i, j), i, j, t, x, fi, fj, {==})
    case False{}:
      Equal.cong(Tr(), Si.Piece(), t => Get(t, i), Rl.Callers.get(Nm.Trie.set(Tr(), key, Rl.Changes.del(U32.from_nat(j), Rl.Callers.get(cl, key)), cl), k), Rl.Callers.get(cl, k), get.other(cl, k, key, Rl.Changes.del(U32.from_nat(j), Rl.Callers.get(cl, key)), e))

def add.one(b: Bool, +cl: Rl.Callers(), +k: S.Name(), +key: S.Name(), +i: Nat, +j: Nat, +x: Rl.Fragment, +fi: Fits(i), +fj: Fits(j), +e: {Sd.Name.is_eq(k, key) == b : Bool}) ->
  {At(Nm.Trie.set(Tr(), key, Some{Bt.BitTree.set32(Rl.Fragment, Rl.Callers.get(cl, key), U32.from_nat(j), x)}, cl), k, i) == Si.Else(Si.Hits(b && Nat.is_eq(i, j), x), At(cl, k, i)) : Si.Piece()}:
  match b:
    case True{}:
      +t = Rl.Callers.get(cl, key)
      +v : Maybe<&2, Tr()> = Some{Bt.BitTree.set32(Rl.Fragment, t, U32.from_nat(j), x)}
      %Equal.sym(S.Name(), k, key, Np.name.eq(k, key, e)) : {At(Nm.Trie.set(Tr(), key, v, cl), _, i) == Si.Else(Si.Hits(Nat.is_eq(i, j), x), At(cl, _, i)) : Si.Piece()}
      %Equal.sym(Tr(), Rl.Callers.get(Nm.Trie.set(Tr(), key, v, cl), key), Bt.BitTree.set32(Rl.Fragment, t, U32.from_nat(j), x), get.set(cl, key, v)) : {Get(_, i) == Si.Else(Si.Hits(Nat.is_eq(i, j), x), Get(t, i)) : Si.Piece()}
      set.index(Nat.is_eq(i, j), i, j, t, x, fi, fj, {==})
    case False{}:
      +v : Maybe<&2, Tr()> = Some{Bt.BitTree.set32(Rl.Fragment, Rl.Callers.get(cl, key), U32.from_nat(j), x)}
      Equal.cong(Tr(), Si.Piece(), t => Get(t, i), Rl.Callers.get(Nm.Trie.set(Tr(), key, v, cl), k), Rl.Callers.get(cl, k), get.other(cl, k, key, v, e))

# The sites of a function
# -----------------------

def next.le(+rest: P.Ws(), +j: Nat, +n: Nat, h: {Nat.is_le(Nat.add(Rl.Pieces.count(rest, 1n+2n), j), n) == True{} : Bool}) -> {Nat.is_le(Nat.add(Rl.Pieces.count(rest, 1n), 1n+1n+j), n) == True{} : Bool}:
  %Si.two.more(Rl.Pieces.count(rest, 1n), j) : {Nat.is_le(_, n) == True{} : Bool}
  %R.count.add(2n, rest) : {Nat.is_le(Nat.add(_, j), n) == True{} : Bool}
  h

def next.fits(+rest: P.Ws(), +j: Nat, +n: Nat, +small: P.Small(n), +h: {Nat.is_le(Nat.add(Rl.Pieces.count(rest, 1n), 1n+1n+j), n) == True{} : Bool}) -> Fits(1n+j):
  +c = Rl.Pieces.count(rest, 1n)
  N.fits.le(Nu.n32(), 1n+j, n, K.le.trans(1n+j, 1n+1n+j, n, K.lt.weak(1n+j, 1n+1n+j, K.lt.next(1n+j)), K.le.trans(1n+1n+j, Nat.add(c, 1n+1n+j), n, K.le.right(c, 1n+1n+j), h)), small)

# FACT: a drop takes out the sites of the function, and nothing else
def drop.at(ws: P.Ws(), +j: Nat, +cl: Rl.Callers(), +k: S.Name(), +i: Nat, +n: Nat, +small: P.Small(n), +fi: Fits(i), +le: {Nat.is_le(Nat.add(Rl.Pieces.count(ws, 1n), j), n) == True{} : Bool}) ->
  {At(Rl.Callers.drop(ws, j, cl), k, i) == Si.But(Si.Calls(ws, j, k, i), At(cl, k, i)) : Si.Piece()}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{+f}, +rest}:
      +key = Lk.Fn.key(f)
      +cl1 = Nm.Trie.set(Tr(), key, Rl.Changes.del(U32.from_nat(1n+j), Rl.Callers.get(cl, key)), cl)
      +more = Si.Calls(rest, 1n+1n+j, k, i)
      +own = Si.Own(Si.Call(f, 1n+j), k, i)
      +le1 = next.le(rest, j, n, le)
      %Si.cut.or(more, own, At(cl, k, i)) : {At(Rl.Callers.drop(rest, 1n+1n+j, cl1), k, i) == _ : Si.Piece()}
      %drop.one(Sd.Name.is_eq(k, key), cl, k, key, i, 1n+j, Si.Call(f, 1n+j), fi, next.fits(rest, j, n, small, le1), {==}) : {At(Rl.Callers.drop(rest, 1n+1n+j, cl1), k, i) == Si.But(more, _) : Si.Piece()}
      drop.at(rest, 1n+1n+j, cl1, k, i, n, small, fi, le1)
    case Con{Cd.Word32.k{_}, +rest}:
      drop.at(rest, j, cl, k, i, n, small, fi, le)
    case Con{Cd.Word32.label{_}, +rest}:
      drop.at(rest, j, cl, k, i, n, small, fi, le)
    case Con{Cd.Word32.high{_, _}, +rest}:
      drop.at(rest, j, cl, k, i, n, small, fi, le)

# FACT: writing a function adds its sites
def words.at(ws: P.Ws(), +rev: P.Ws(), +j: Nat, +w: Nat, +top: Nat, +pad: Nat, +u: Nat, +cl: Rl.Callers(), +t: Tr(), +k: S.Name(), +i: Nat, +n: Nat, +small: P.Small(n), +fi: Fits(i), +le: {Nat.is_le(Nat.add(Rl.Pieces.count(ws, 1n), j), n) == True{} : Bool}) ->
  {At(T.Writes.callers(Rl.Writes.words(ws, rev, j, w, top, pad, u, Rl.Writes{cl, t})), k, i) == Si.Else(Si.Calls(ws, j, k, i), At(cl, k, i)) : Si.Piece()}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{+f}, +rest}:
      +key = Lk.Fn.key(f)
      +x = Si.Call(f, 1n+j)
      +cl1 = Nm.Trie.set(Tr(), key, Some{Bt.BitTree.set32(Rl.Fragment, Rl.Callers.get(cl, key), U32.from_nat(1n+j), x)}, cl)
      +t1 = Bt.BitTree.set32(Rl.Fragment, Rl.Changes.set(t, j, w, top, List.reverse(&2, Cd.Word32, rev)), U32.from_nat(1n+j), x)
      +more = Si.Calls(rest, 1n+1n+j, k, i)
      +le1 = next.le(rest, j, n, le)
      +end = At(T.Writes.callers(Rl.Writes.words(rest, Nil{}, 1n+1n+j, 0n, 0n, pad, u, Rl.Writes{cl1, t1})), k, i)
      %Si.or.assoc(more, Si.Own(x, k, i), At(cl, k, i)) : {end == _ : Si.Piece()}
      %add.one(Sd.Name.is_eq(k, key), cl, k, key, i, 1n+j, x, fi, next.fits(rest, j, n, small, le1), {==}) : {end == Si.Else(more, _) : Si.Piece()}
      words.at(rest, Nil{}, 1n+1n+j, 0n, 0n, pad, u, cl1, t1, k, i, n, small, fi, le1)
    case Con{Cd.Word32.k{+x}, +rest}:
      words.at(rest, Con{Cd.Word32.k{x}, rev}, j, w, top, pad, u, cl, t, k, i, n, small, fi, le)
    case Con{Cd.Word32.label{+x}, +rest}:
      words.at(rest, Con{Cd.Word32.label{x}, rev}, j, w, top, pad, u, cl, t, k, i, n, small, fi, le)
    case Con{Cd.Word32.high{+x, +a}, +rest}:
      words.at(rest, Con{Cd.Word32.high{x, a}, rev}, j, w, top, pad, u, cl, t, k, i, n, small, fi, le)

# only the calls decide what the callers are
def words.any(ws: P.Ws(), +r1: P.Ws(), +r2: P.Ws(), +j: Nat, +w1: Nat, +w2: Nat, +k1: Nat, +k2: Nat, +p1: Nat, +p2: Nat, +u1: Nat, +u2: Nat, +cl: Rl.Callers(), +t1: Tr(), +t2: Tr()) ->
  {T.Writes.callers(Rl.Writes.words(ws, r1, j, w1, k1, p1, u1, Rl.Writes{cl, t1})) == T.Writes.callers(Rl.Writes.words(ws, r2, j, w2, k2, p2, u2, Rl.Writes{cl, t2})) : Rl.Callers()}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{+f}, +rest}:
      +key = Lk.Fn.key(f)
      +x = Si.Call(f, 1n+j)
      words.any(rest, Nil{}, Nil{}, 1n+1n+j, 0n, 0n, 0n, 0n, p1, p2, u1, u2, Nm.Trie.set(Tr(), key, Some{Bt.BitTree.set32(Rl.Fragment, Rl.Callers.get(cl, key), U32.from_nat(1n+j), x)}, cl),
        Bt.BitTree.set32(Rl.Fragment, Rl.Changes.set(t1, j, w1, k1, List.reverse(&2, Cd.Word32, r1)), U32.from_nat(1n+j), x), Bt.BitTree.set32(Rl.Fragment, Rl.Changes.set(t2, j, w2, k2, List.reverse(&2, Cd.Word32, r2)), U32.from_nat(1n+j), x))
    case Con{Cd.Word32.k{+x}, +rest}:
      words.any(rest, Con{Cd.Word32.k{x}, r1}, Con{Cd.Word32.k{x}, r2}, j, w1, w2, k1, k2, p1, p2, u1, u2, cl, t1, t2)
    case Con{Cd.Word32.label{+x}, +rest}:
      words.any(rest, Con{Cd.Word32.label{x}, r1}, Con{Cd.Word32.label{x}, r2}, j, w1, w2, k1, k2, p1, p2, u1, u2, cl, t1, t2)
    case Con{Cd.Word32.high{+x, +a}, +rest}:
      words.any(rest, Con{Cd.Word32.high{x, a}, r1}, Con{Cd.Word32.high{x, a}, r2}, j, w1, w2, k1, k2, p1, p2, u1, u2, cl, t1, t2)

# The sites of a row
# ------------------

def sites.app(+as: R.Cells(), +bs: R.Cells(), +k: S.Name(), +i: Nat) -> {Si.Sites(K.app(Rl.Cell, as, bs), k, i) == Si.Else(Si.Sites(bs, k, i), Si.Sites(as, k, i)) : Si.Piece()}:
  %Equal.sym(P.Fs(), R.Frags(K.app(Rl.Cell, as, bs)), K.app(Rl.Fragment, R.Frags(as), R.Frags(bs)), R.frags.app(as, bs)) : {Si.Site(_, k, i) == Si.Else(Si.Sites(bs, k, i), Si.Sites(as, k, i)) : Si.Piece()}
  Si.site.app(R.Frags(as), R.Frags(bs), k, i)

def Mids(b: Si.Piece(), c: Si.Piece(), a: Si.Piece()) -> Si.Piece():
  Si.Else(Si.Else(b, c), a)

def sites.mid(+as: R.Cells(), +c: Rl.Cell, +bs: R.Cells(), +k: S.Name(), +i: Nat) -> {Si.Sites(Ce.Mid(as, c, bs), k, i) == Mids(Si.Sites(bs, k, i), Si.Site(R.Frags.cell(c), k, i), Si.Sites(as, k, i)) : Si.Piece()}:
  Equal.trans(Si.Piece(), Si.Sites(Ce.Mid(as, c, bs), k, i), Si.Else(Si.Sites(Con{c, bs}, k, i), Si.Sites(as, k, i)), Mids(Si.Sites(bs, k, i), Si.Site(R.Frags.cell(c), k, i), Si.Sites(as, k, i)), sites.app(as, Con{c, bs}, k, i),
    Equal.cong(Si.Piece(), Si.Piece(), x => Si.Else(x, Si.Sites(as, k, i)), Si.Sites(Con{c, bs}, k, i), Si.Else(Si.Sites(bs, k, i), Si.Site(R.Frags.cell(c), k, i)), Si.sites.con(c, bs, k, i)))

# either no other cell has the piece i, or a function at j has not
type Where<-b: Si.Piece(), -a: Si.Piece(), -c: Si.Piece()> is Data:
  Where.here{eb: {b == None{} : Si.Piece()}, ea: {a == None{} : Si.Piece()}}
  Where.not{ec: {c == None{} : Si.Piece()}}

def where.if(lo: Bool, hi: Bool, +as: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +f: Cd.Body, +bs: R.Cells(), +n: Nat, +r: R.Row(Ce.Mid(as, Tc.Held(j, w, p, f), bs), 0n, n), +k: S.Name(), +i: Nat,
  +el: {Nat.is_lt(i, j) == lo : Bool}, +eh: {Nat.is_lt(i, Nat.add(p, j)) == hi : Bool}) -> Where<Si.Sites(bs, k, i), Si.Sites(as, k, i), Si.Calls(Tc.Bw(f), j, k, i)>:
  match lo hi:
    case True{} _:
      Where.not{Si.calls.low(Tc.Bw(f), j, k, i, el)}
    case False{} False{}:
      +two = Ce.row.split(as, Tc.Held(j, w, p, f), bs, 0n, n, r)
      +right = K.p2.snd(R.Row(as, 0n, j), R.Row(Con{Tc.Held(j, w, p, f), bs}, j, n), two)
      Where.not{Si.body.high(f, j, p, k, i, R.row.least(Tc.Held(j, w, p, f), bs, j, n, right), K.lt.not(i, Nat.add(p, j), eh))}
    case False{} True{}:
      +two = Ce.row.split(as, Tc.Held(j, w, p, f), bs, 0n, n, r)
      +left = K.p2.fst(R.Row(as, 0n, j), R.Row(Con{Tc.Held(j, w, p, f), bs}, j, n), two)
      +right = K.p2.snd(R.Row(as, 0n, j), R.Row(Con{Tc.Held(j, w, p, f), bs}, j, n), two)
      Where.here{Si.row.low(bs, Nat.add(p, j), n, R.row.rest(Tc.Held(j, w, p, f), bs, j, n, right), k, i, eh), Si.row.high(as, 0n, j, left, k, i, K.lt.not(i, j, el))}

def spot(+as: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +f: Cd.Body, +bs: R.Cells(), +n: Nat, +r: R.Row(Ce.Mid(as, Tc.Held(j, w, p, f), bs), 0n, n), +k: S.Name(), +i: Nat) -> Where<Si.Sites(bs, k, i), Si.Sites(as, k, i), Si.Calls(Tc.Bw(f), j, k, i)>:
  where.if(Nat.is_lt(i, j), Nat.is_lt(i, Nat.add(p, j)), as, j, w, p, f, bs, n, r, k, i, {==}, {==})

def out.none(c: Si.Piece()) -> {Si.But(c, Mids(None{}, c, None{})) == None{} : Si.Piece()}:
  match c:
    case None{}:
      {==}
    case Some{_}:
      {==}

def held.le(+as: R.Cells(), +j: Nat, +w: Nat, +p: Nat, f: Cd.Body, +bs: R.Cells(), +n: Nat, +r: R.Row(Ce.Mid(as, Tc.Held(j, w, p, f), bs), 0n, n)) -> {Nat.is_le(Nat.add(Rl.Pieces.count(Tc.Bw(f), 1n), j), n) == True{} : Bool}:
  match f:
    case Cd.Body{+g, +top, +m, +ws}:
      +c = Tc.Held(j, w, p, Cd.Body{g, top, m, ws})
      +q = Rl.Pieces.count(ws, 1n)
      +right = K.p2.snd(R.Row(as, 0n, j), R.Row(Con{c, bs}, j, n), Ce.row.split(as, c, bs, 0n, n, r))
      K.le.trans(Nat.add(q, j), Nat.add(p, j), n, (%K.add.comm(j, q) : {Nat.is_le(_, Nat.add(p, j)) == True{} : Bool}; %K.add.comm(j, p) : {Nat.is_le(Nat.add(j, q), _) == True{} : Bool}; K.le.mono(j, q, p, R.row.least(c, bs, j, n, right))),
        Ce.first.le(c, bs, j, n, right))

def held.mid(+as: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +f: Cd.Body, +bs: R.Cells(), +k: S.Name(), +i: Nat) -> {Si.Sites(Ce.Mid(as, Tc.Held(j, w, p, f), bs), k, i) == Mids(Si.Sites(bs, k, i), Si.Calls(Tc.Bw(f), j, k, i), Si.Sites(as, k, i)) : Si.Piece()}:
  %Si.held.site(j, w, p, f, k, i) : {Si.Sites(Ce.Mid(as, Tc.Held(j, w, p, f), bs), k, i) == Mids(Si.Sites(bs, k, i), _, Si.Sites(as, k, i)) : Si.Piece()}
  sites.mid(as, Tc.Held(j, w, p, f), bs, k, i)

def hollow.mid(+as: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +bs: R.Cells(), +k: S.Name(), +i: Nat, +x: Si.Piece(), e: {x == Si.Sites(Ce.Mid(as, Tc.Hollow(j, w, p), bs), k, i) : Si.Piece()}) -> {x == Mids(Si.Sites(bs, k, i), None{}, Si.Sites(as, k, i)) : Si.Piece()}:
  Equal.trans(Si.Piece(), x, Si.Sites(Ce.Mid(as, Tc.Hollow(j, w, p), bs), k, i), Mids(Si.Sites(bs, k, i), None{}, Si.Sites(as, k, i)), e,
    (%Si.hollow.site(j, w, p, k, i) : {Si.Sites(Ce.Mid(as, Tc.Hollow(j, w, p), bs), k, i) == Mids(Si.Sites(bs, k, i), _, Si.Sites(as, k, i)) : Si.Piece()}; sites.mid(as, Tc.Hollow(j, w, p), bs, k, i)))

# without its function the cell has no site
def out(+b: Si.Piece(), +a: Si.Piece(), +c: Si.Piece(), h: Where<b, a, c>) -> {Si.But(c, Mids(b, c, a)) == Mids(b, None{}, a) : Si.Piece()}:
  match h:
    case Where.here{eb, ea}:
      %Equal.sym(Si.Piece(), b, None{}, eb) : {Si.But(c, Mids(_, c, a)) == Mids(_, None{}, a) : Si.Piece()}
      %Equal.sym(Si.Piece(), a, None{}, ea) : {Si.But(c, Mids(None{}, c, _)) == Mids(None{}, None{}, _) : Si.Piece()}
      out.none(c)
    case Where.not{ec}:
      %Equal.sym(Si.Piece(), c, None{}, ec) : {Si.But(_, Mids(b, _, a)) == Mids(b, None{}, a) : Si.Piece()}
      {==}

def into(+b: Si.Piece(), +a: Si.Piece(), +c: Si.Piece(), h: Where<b, a, c>) -> {Si.Else(c, Mids(b, None{}, a)) == Mids(b, c, a) : Si.Piece()}:
  match h:
    case Where.here{eb, ea}:
      %Equal.sym(Si.Piece(), b, None{}, eb) : {Si.Else(c, Mids(_, None{}, a)) == Mids(_, c, a) : Si.Piece()}
      %Equal.sym(Si.Piece(), a, None{}, ea) : {Si.Else(c, Mids(None{}, None{}, _)) == Mids(None{}, c, _) : Si.Piece()}
      {==}
    case Where.not{ec}:
      %Equal.sym(Si.Piece(), c, None{}, ec) : {Si.Else(_, Mids(b, None{}, a)) == Mids(b, _, a) : Si.Piece()}
      {==}

# The sites of a trace
# --------------------

# one function more, in a cell that was free
def fill.at(+as: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +f: Cd.Body, +bs: R.Cells(), +n: Nat, +small: P.Small(n), +r: R.Row(Ce.Mid(as, Tc.Held(j, w, p, f), bs), 0n, n), +l: Rl.Callers(), +k: S.Name(), +i: Nat, +fi: Fits(i),
  +ih: {At(l, k, i) == Si.Sites(Ce.Mid(as, Tc.Hollow(j, w, p), bs), k, i) : Si.Piece()}) -> {At(Tc.Added(f, j, l), k, i) == Si.Sites(Ce.Mid(as, Tc.Held(j, w, p, f), bs), k, i) : Si.Piece()}:
  +a = Si.Sites(as, k, i)
  +b = Si.Sites(bs, k, i)
  +c = Si.Calls(Tc.Bw(f), j, k, i)
  %Equal.sym(Si.Piece(), At(Tc.Added(f, j, l), k, i), Si.Else(c, At(l, k, i)), words.at(Tc.Bw(f), Nil{}, j, 0n, 0n, 0n, 0n, l, Bt.BitTree.none{}, k, i, n, small, fi, held.le(as, j, w, p, f, bs, n, r))) :
    {_ == Si.Sites(Ce.Mid(as, Tc.Held(j, w, p, f), bs), k, i) : Si.Piece()}
  %Equal.sym(Si.Piece(), At(l, k, i), Mids(b, None{}, a), hollow.mid(as, j, w, p, bs, k, i, At(l, k, i), ih)) : {Si.Else(c, _) == Si.Sites(Ce.Mid(as, Tc.Held(j, w, p, f), bs), k, i) : Si.Piece()}
  %Equal.sym(Si.Piece(), Si.Sites(Ce.Mid(as, Tc.Held(j, w, p, f), bs), k, i), Mids(b, c, a), held.mid(as, j, w, p, f, bs, k, i)) : {Si.Else(c, Mids(b, None{}, a)) == _ : Si.Piece()}
  into(b, a, c, spot(as, j, w, p, f, bs, n, r, k, i))

def free.at(+as: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +f: Cd.Body, +bs: R.Cells(), +n: Nat, +small: P.Small(n), +r: R.Row(Ce.Mid(as, Tc.Held(j, w, p, f), bs), 0n, n), +l: Rl.Callers(), +k: S.Name(), +i: Nat, +fi: Fits(i),
  +ih: {At(l, k, i) == Si.Sites(Ce.Mid(as, Tc.Held(j, w, p, f), bs), k, i) : Si.Piece()}) -> {At(Tc.Dropped(f, j, l), k, i) == Si.Sites(Ce.Mid(as, Tc.Hollow(j, w, p), bs), k, i) : Si.Piece()}:
  +a = Si.Sites(as, k, i)
  +b = Si.Sites(bs, k, i)
  +c = Si.Calls(Tc.Bw(f), j, k, i)
  %Equal.sym(Si.Piece(), At(Tc.Dropped(f, j, l), k, i), Si.But(c, At(l, k, i)), drop.at(Tc.Bw(f), j, l, k, i, n, small, fi, held.le(as, j, w, p, f, bs, n, r))) :
    {_ == Si.Sites(Ce.Mid(as, Tc.Hollow(j, w, p), bs), k, i) : Si.Piece()}
  %Equal.sym(Si.Piece(), At(l, k, i), Mids(b, c, a), Equal.trans(Si.Piece(), At(l, k, i), Si.Sites(Ce.Mid(as, Tc.Held(j, w, p, f), bs), k, i), Mids(b, c, a), ih, held.mid(as, j, w, p, f, bs, k, i))) :
    {Si.But(c, _) == Si.Sites(Ce.Mid(as, Tc.Hollow(j, w, p), bs), k, i) : Si.Piece()}
  %Equal.sym(Si.Piece(), Si.Sites(Ce.Mid(as, Tc.Hollow(j, w, p), bs), k, i), Mids(b, None{}, a), hollow.mid(as, j, w, p, bs, k, i, Si.Sites(Ce.Mid(as, Tc.Hollow(j, w, p), bs), k, i), {==})) : {Si.But(c, Mids(b, c, a)) == _ : Si.Piece()}
  out(b, a, c, spot(as, j, w, p, f, bs, n, r, k, i))

# LAW: the callers of a trace are the sites of its row
def callers.are(-names: R.Names(), -cl: Rl.Callers(), -cs: R.Cells(), +k: S.Name(), +i: Nat, +fi: Fits(i), h: Tc.Trace<names, cl, cs>) -> {At(cl, k, i) == Si.Sites(cs, k, i) : Si.Piece()}:
  match h:
    case Tc.Trace.none{_, c, e}:
      %c : {At(_, k, i) == Si.Sites(cs, k, i) : Si.Piece()}
      %e : {At(Nm.Trie.empty{}, k, i) == Si.Sites(_, k, i) : Si.Piece()}
      Btp.get32.none(Rl.Fragment, U32.from_nat(i))
    case Tc.Trace.end{+m, +l, +ds, +j, +w, +p, +f, +n, +small, +r, prev, _, _, c, e}:
      %c : {At(_, k, i) == Si.Sites(cs, k, i) : Si.Piece()}
      %e : {At(Tc.Added(f, j, l), k, i) == Si.Sites(_, k, i) : Si.Piece()}
      fill.at(ds, j, w, p, f, Nil{}, n, small, r, l, k, i, fi, Equal.trans(Si.Piece(), At(l, k, i), Si.Sites(ds, k, i), Si.Sites(Ce.Mid(ds, Tc.Hollow(j, w, p), Nil{}), k, i),
        callers.are(m, l, ds, k, i, fi, prev), Equal.sym(Si.Piece(), Si.Sites(Ce.Mid(ds, Tc.Hollow(j, w, p), Nil{}), k, i), Si.Sites(ds, k, i),
          hollow.mid(ds, j, w, p, Nil{}, k, i, Si.Sites(Ce.Mid(ds, Tc.Hollow(j, w, p), Nil{}), k, i), {==}))))
    case Tc.Trace.free{+m, +l, +as, +bs, +j, +w, +p, +f, +n, +small, +r, prev, _, c, e}:
      %c : {At(_, k, i) == Si.Sites(cs, k, i) : Si.Piece()}
      %e : {At(Tc.Dropped(f, j, l), k, i) == Si.Sites(_, k, i) : Si.Piece()}
      free.at(as, j, w, p, f, bs, n, small, r, l, k, i, fi, callers.are(m, l, Ce.Mid(as, Tc.Held(j, w, p, f), bs), k, i, fi, prev))
    case Tc.Trace.fill{+m, +l, +as, +bs, +j, +w, +p, +f, +n, +small, +r, prev, _, _, c, e}:
      %c : {At(_, k, i) == Si.Sites(cs, k, i) : Si.Piece()}
      %e : {At(Tc.Added(f, j, l), k, i) == Si.Sites(_, k, i) : Si.Piece()}
      fill.at(as, j, w, p, f, bs, n, small, r, l, k, i, fi, callers.are(m, l, Ce.Mid(as, Tc.Hollow(j, w, p), bs), k, i, fi, prev))
    case Tc.Trace.again{+m, +l, +as, +bs, +j, +w, +p, +o, +f, +n, +small, +old, +r, prev, _, _, c, e}:
      %c : {At(_, k, i) == Si.Sites(cs, k, i) : Si.Piece()}
      %e : {At(Tc.Added(f, j, Tc.Dropped(o, j, l)), k, i) == Si.Sites(_, k, i) : Si.Piece()}
      fill.at(as, j, w, p, f, bs, n, small, r, Tc.Dropped(o, j, l), k, i, fi, free.at(as, j, w, p, o, bs, n, small, old, l, k, i, fi, callers.are(m, l, Ce.Mid(as, Tc.Held(j, w, p, o), bs), k, i, fi, prev)))
