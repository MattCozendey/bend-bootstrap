# The pieces that a turn writes
# =============================
#
# X are the pieces at the start of a turn, m0 the names then. Each piece of the row now is marked with its words, or it is one
# of X and its call goes to the same slot as then. While a function moves, the calls of its name q wait.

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
import ./callers.bend as Cl
import ./cell_table.bend as Ce
import ./cells_row.bend as R
import ./edit.bend as J
import ./first_slots.bend as S
import ./pieces.bend as P
import ./pieces_tree.bend as T
import ./sites.bend as Si
import ./trace.bend as Tc

# Trees that are well formed
# --------------------------

def wf.pair(lo: T.Tree(), hi: T.Tree(), +p: Nat, a: {Btp.Wf(Rl.Fragment, lo, p) == True{} : Bool}, b: {Btp.Wf(Rl.Fragment, hi, p) == True{} : Bool}) -> {Btp.Wf(Rl.Fragment, Bt.BitTree.pair(Rl.Fragment, lo, hi), 1n+p) == True{} : Bool}:
  match lo hi:
    case Bt.BitTree.none{} Bt.BitTree.none{}:
      {==}
    case Bt.BitTree.none{} Bt.BitTree.leaf{_}:
      b
    case Bt.BitTree.none{} Bt.BitTree.node{_, _}:
      b
    case Bt.BitTree.leaf{+v} +h:
      K.and.i(Btp.Wf(Rl.Fragment, Bt.BitTree.leaf{v}, p), Btp.Wf(Rl.Fragment, h, p), a, b)
    case Bt.BitTree.node{+x, +y} +h:
      K.and.i(Btp.Wf(Rl.Fragment, Bt.BitTree.node{x, y}, p), Btp.Wf(Rl.Fragment, h, p), a, b)

def wf.del(d: Nat, w: Word(d), t: T.Tree(), +h: {Btp.Wf(Rl.Fragment, t, d) == True{} : Bool}) -> {Btp.Wf(Rl.Fragment, Bt.BitTree.del(Rl.Fragment, d, w, t), d) == True{} : Bool}:
  match d w t:
    case 0n WNil{} _:
      {==}
    case 1n++p WCon{False{}, +r} Bt.BitTree.node{+lo, +hi}:
      wf.pair(Bt.BitTree.del(Rl.Fragment, p, r, lo), hi, p, wf.del(p, r, lo, K.and.l(Btp.Wf(Rl.Fragment, lo, p), Btp.Wf(Rl.Fragment, hi, p), h)), K.and.r(Btp.Wf(Rl.Fragment, lo, p), Btp.Wf(Rl.Fragment, hi, p), h))
    case 1n++p WCon{True{}, +r} Bt.BitTree.node{+lo, +hi}:
      wf.pair(lo, Bt.BitTree.del(Rl.Fragment, p, r, hi), p, K.and.l(Btp.Wf(Rl.Fragment, lo, p), Btp.Wf(Rl.Fragment, hi, p), h), wf.del(p, r, hi, K.and.r(Btp.Wf(Rl.Fragment, lo, p), Btp.Wf(Rl.Fragment, hi, p), h)))
    case 1n+_ WCon{False{}, _} Bt.BitTree.none{}:
      {==}
    case 1n+_ WCon{True{}, _} Bt.BitTree.none{}:
      {==}
    case 1n+_ WCon{False{}, _} Bt.BitTree.leaf{_}:
      {==}
    case 1n+_ WCon{True{}, _} Bt.BitTree.leaf{_}:
      {==}

def keep.wf(t: T.Tree(), h: T.Wf(t)) -> T.WfAt(Rl.Changes.keep(t)):
  match t:
    case Bt.BitTree.none{}:
      Unit{}
    case Bt.BitTree.leaf{_}:
      h
    case Bt.BitTree.node{_, _}:
      h

def del.wf(i: U32, +t: T.Tree(), +h: T.Wf(t)) -> T.WfAt(Rl.Changes.del(i, t)):
  match i:
    case U32{+w}:
      keep.wf(Bt.BitTree.del(Rl.Fragment, Nu.n32(), w, t), wf.del(Nu.n32(), w, t, h))

def sites.drop(ws: P.Ws(), +j: Nat, +cl: Rl.Callers(), +w: T.Sites(cl)) -> T.Sites(Rl.Callers.drop(ws, j, cl)):
  match ws:
    case Nil{}:
      w
    case Con{Cd.Word32.fn{+f}, +rest}:
      +k = Lk.Fn.key(f)
      +v = Rl.Changes.del(U32.from_nat(1n+j), Rl.Callers.get(cl, k))
      sites.drop(rest, 1n+1n+j, Nm.Trie.set(T.Tree(), k, v, cl), T.sites.set(k, v, cl, w, del.wf(U32.from_nat(1n+j), Rl.Callers.get(cl, k), T.sites.get(cl, k, w))))
    case Con{Cd.Word32.k{_}, +rest}:
      sites.drop(rest, j, cl, w)
    case Con{Cd.Word32.label{_}, +rest}:
      sites.drop(rest, j, cl, w)
    case Con{Cd.Word32.high{_, _}, +rest}:
      sites.drop(rest, j, cl, w)

def added.wf(+b: Cd.Body, +j: Nat, +l: Rl.Callers(), +w: T.Sites(l)) -> T.Sites(Tc.Added(b, j, l)):
  T.sites.words(Tc.Bw(b), Nil{}, j, 0n, 0n, 0n, 0n, l, Bt.BitTree.none{}, w)

# the callers of a trace are well formed
def trace.wf(-names: R.Names(), -cl: Rl.Callers(), -cs: R.Cells(), h: Tc.Trace<names, cl, cs>) -> T.Sites(cl):
  match h:
    case Tc.Trace.none{_, c, _}:
      %c : T.Sites(_)
      Unit{}
    case Tc.Trace.end{+m, +l, +ds, +j, _, _, +f, _, _, _, prev, _, _, c, _}:
      %c : T.Sites(_)
      added.wf(f, j, l, trace.wf(m, l, ds, prev))
    case Tc.Trace.free{+m, +l, +as, +bs, +j, +w, +p, +f, _, _, _, prev, _, c, _}:
      %c : T.Sites(_)
      sites.drop(Tc.Bw(f), j, l, trace.wf(m, l, Ce.Mid(as, Tc.Held(j, w, p, f), bs), prev))
    case Tc.Trace.fill{+m, +l, +as, +bs, +j, +w, +p, +f, _, _, _, prev, _, _, c, _}:
      %c : T.Sites(_)
      added.wf(f, j, l, trace.wf(m, l, Ce.Mid(as, Tc.Hollow(j, w, p), bs), prev))
    case Tc.Trace.again{+m, +l, +as, +bs, +j, +w, +p, +o, +f, _, _, _, _, prev, _, _, c, _}:
      %c : T.Sites(_)
      added.wf(f, j, Tc.Dropped(o, j, l), sites.drop(Tc.Bw(o), j, l, trace.wf(m, l, Ce.Mid(as, Tc.Held(j, w, p, o), bs), prev)))

# One piece
# ---------

def Idx(x: Rl.Fragment) -> Nat:
  match x:
    case Rl.Fragment{j, _, _, _}:
      j

def Fw(x: Rl.Fragment) -> P.Ws():
  match x:
    case Rl.Fragment{_, _, _, ws}:
      ws

def Find(xs: P.Fs(), +i: Nat) -> Si.Piece():
  match xs:
    case Nil{}:
      None{}
    case Con{+x, rest}:
      Si.Else(Si.Hits(Nat.is_eq(i, Idx(x)), x), Find(rest, i))

# whether a piece calls q
def Names(ws: P.Ws(), +q: S.Name()) -> Bool:
  match ws:
    case Con{Cd.Word32.fn{f}, Nil{}}:
      Sd.Name.is_eq(q, Lk.Fn.key(f))
    case _:
      False{}

def Same(+ws: P.Ws(), +m0: R.Names(), +m: R.Names()) -> Data:
  {Rl.Fragment.words(ws, m0) == Rl.Fragment.words(ws, m) : P.Ws()}

def Unless(b: Bool, +ws: P.Ws(), +m0: R.Names(), +m: R.Names()) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      Same(ws, m0, m)

def Keep(+ws: P.Ws(), +m0: R.Names(), +m: R.Names(), q: Maybe<&2, S.Name()>) -> Data:
  match q:
    case None{}:
      Same(ws, m0, m)
    case Some{+k}:
      Unless(Names(ws, k), ws, m0, m)

# what is marked at the piece y
def Good(g: Si.Piece(), +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +q: Maybe<&2, S.Name()>, +y: Rl.Fragment) -> Data:
  match g:
    case Some{x}:
      {x == y : Rl.Fragment}
    case None{}:
      K.P2({Find(xs, Idx(y)) == Some{y} : Si.Piece()}, Keep(Fw(y), m0, m, q))

def Marked(ys: P.Fs(), +js: Cl.Tr(), +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +q: Maybe<&2, S.Name()>) -> Data:
  match ys:
    case Nil{}:
      Unit
    case Con{+y, rest}:
      K.P2(Good(Cl.Get(js, Idx(y)), xs, m0, m, q, y), Marked(rest, js, xs, m0, m, q))

def marked.app(ys: P.Fs(), +zs: P.Fs(), +js: Cl.Tr(), +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +q: Maybe<&2, S.Name()>, a: Marked(ys, js, xs, m0, m, q), b: Marked(zs, js, xs, m0, m, q)) -> Marked(K.app(Rl.Fragment, ys, zs), js, xs, m0, m, q):
  match ys a:
    case Nil{} _:
      b
    case Con{+y, +rest} Tuple{e, more}:
      (e, marked.app(rest, zs, js, xs, m0, m, q, more, b))

def pair.in(-A: Data, -B: Data, -C: Data, a: A, h: K.P2(B, C)) -> K.P2(K.P2(A, B), C):
  (b, c) = h
  ((a, b), c)

def marked.split(ys: P.Fs(), +zs: P.Fs(), +js: Cl.Tr(), +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +q: Maybe<&2, S.Name()>, a: Marked(K.app(Rl.Fragment, ys, zs), js, xs, m0, m, q)) -> K.P2(Marked(ys, js, xs, m0, m, q), Marked(zs, js, xs, m0, m, q)):
  match ys:
    case Nil{}:
      (Unit{}, a)
    case Con{+y, +rest}:
      (e, more) = a
      pair.in(Good(Cl.Get(js, Idx(y)), xs, m0, m, q, y), Marked(rest, js, xs, m0, m, q), Marked(zs, js, xs, m0, m, q), e, marked.split(rest, zs, js, xs, m0, m, q, more))

# The words of a piece
# --------------------

def words.other(ws: P.Ws(), +k: S.Name(), +v: Maybe<&2, Nat>, +m: R.Names(), +e: {Names(ws, k) == False{} : Bool}) -> {Rl.Fragment.words(ws, Nm.Trie.set(Nat, k, v, m)) == Rl.Fragment.words(ws, m) : P.Ws()}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{+f}, Nil{}}:
      Equal.cong(Maybe<&2, Nat>, P.Ws(), i => [Rl.Fragment.target(i)], Nm.Trie.get(Nat, Lk.Fn.key(f), Nm.Trie.set(Nat, k, v, m)), Nm.Trie.get(Nat, Lk.Fn.key(f), m),
        Np.get.other(Nat, Lk.Fn.key(f), k, v, m, Np.name.sym(k, Lk.Fn.key(f), e)))
    case Con{Cd.Word32.fn{_}, Con{_, _}}:
      {==}
    case Con{Cd.Word32.k{_}, _}:
      {==}
    case Con{Cd.Word32.label{_}, _}:
      {==}
    case Con{Cd.Word32.high{_, _}, _}:
      {==}

def own.is(b: Bool, y: Rl.Fragment, +k: S.Name(), +e: {Names(Fw(y), k) == b : Bool}) -> {Si.Own(y, k, Idx(y)) == Si.Hits(b, y) : Si.Piece()}:
  match y:
    case Rl.Fragment{+j, +w, +t, Nil{}}:
      %e : {None{} == Si.Hits(_, Rl.Fragment{j, w, t, Nil{}}) : Si.Piece()}
      {==}
    case Rl.Fragment{+j, +w, +t, Con{Cd.Word32.fn{+f}, Nil{}}}:
      %e : {Si.Hits(Sd.Name.is_eq(k, Lk.Fn.key(f)) && Nat.is_eq(j, j), Rl.Fragment{j, w, t, [Cd.Word32.fn{f}]}) == Si.Hits(_, Rl.Fragment{j, w, t, [Cd.Word32.fn{f}]}) : Si.Piece()}
      %Equal.sym(Bool, Nat.is_eq(j, j), True{}, K.eq.refl(j)) : {Si.Hits(Sd.Name.is_eq(k, Lk.Fn.key(f)) && _, Rl.Fragment{j, w, t, [Cd.Word32.fn{f}]}) == Si.Hits(Sd.Name.is_eq(k, Lk.Fn.key(f)), Rl.Fragment{j, w, t, [Cd.Word32.fn{f}]}) : Si.Piece()}
      Equal.cong(Bool, Si.Piece(), c => Si.Hits(c, Rl.Fragment{j, w, t, [Cd.Word32.fn{f}]}), Bool.and(Sd.Name.is_eq(k, Lk.Fn.key(f)), True{}), Sd.Name.is_eq(k, Lk.Fn.key(f)), K.and.t(Sd.Name.is_eq(k, Lk.Fn.key(f))))
    case Rl.Fragment{+j, +w, +t, Con{Cd.Word32.fn{+f}, Con{+a, +r}}}:
      %e : {None{} == Si.Hits(_, Rl.Fragment{j, w, t, Con{Cd.Word32.fn{f}, Con{a, r}}}) : Si.Piece()}
      {==}
    case Rl.Fragment{+j, +w, +t, Con{Cd.Word32.k{+a}, +r}}:
      %e : {None{} == Si.Hits(_, Rl.Fragment{j, w, t, Con{Cd.Word32.k{a}, r}}) : Si.Piece()}
      {==}
    case Rl.Fragment{+j, +w, +t, Con{Cd.Word32.label{+a}, +r}}:
      %e : {None{} == Si.Hits(_, Rl.Fragment{j, w, t, Con{Cd.Word32.label{a}, r}}) : Si.Piece()}
      {==}
    case Rl.Fragment{+j, +w, +t, Con{Cd.Word32.high{+a, +b0}, +r}}:
      %e : {None{} == Si.Hits(_, Rl.Fragment{j, w, t, Con{Cd.Word32.high{a, b0}, r}}) : Si.Piece()}
      {==}

# One change of a name
# --------------------

def keep.wait(b: Bool, +ws: P.Ws(), +m0: R.Names(), +m: R.Names(), h: Same(ws, m0, m)) -> Unless(b, ws, m0, m):
  match b:
    case True{}:
      Unit{}
    case False{}:
      h

# the callers of k are marked, so its new slot makes no other piece wrong
def good.new(g: Si.Piece(), b: Bool, +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +k: S.Name(), +v: Maybe<&2, Nat>, +y: Rl.Fragment, +e: {Names(Fw(y), k) == b : Bool}, h: Good(g, xs, m0, m, Some{k}, y)) ->
  Good(Si.Else(g, Si.Hits(b, y)), xs, m0, Nm.Trie.set(Nat, k, v, m), None{}, y):
  match g b:
    case Some{_} _:
      h
    case None{} True{}:
      {==}
    case None{} False{}:
      (old, keep) = h
      +same = {(%e : Unless(_, Fw(y), m0, m); keep) : Same(Fw(y), m0, m)}
      (old, Equal.trans(P.Ws(), Rl.Fragment.words(Fw(y), m0), Rl.Fragment.words(Fw(y), m), Rl.Fragment.words(Fw(y), Nm.Trie.set(Nat, k, v, m)), same,
        Equal.sym(P.Ws(), Rl.Fragment.words(Fw(y), Nm.Trie.set(Nat, k, v, m)), Rl.Fragment.words(Fw(y), m), words.other(Fw(y), k, v, m, e))))

def good.wait(g: Si.Piece(), +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +k: S.Name(), +y: Rl.Fragment, h: Good(g, xs, m0, m, None{}, y)) -> Good(g, xs, m0, m, Some{k}, y):
  match g:
    case Some{_}:
      h
    case None{}:
      (old, keep) = h
      (old, keep.wait(Names(Fw(y), k), Fw(y), m0, m, keep))

def wait.if(b: Bool, +ws: P.Ws(), +m0: R.Names(), +m: R.Names(), +k: S.Name(), +v: Maybe<&2, Nat>, +e: {Names(ws, k) == b : Bool}, h: Same(ws, m0, m)) -> Unless(b, ws, m0, Nm.Trie.set(Nat, k, v, m)):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Equal.trans(P.Ws(), Rl.Fragment.words(ws, m0), Rl.Fragment.words(ws, m), Rl.Fragment.words(ws, Nm.Trie.set(Nat, k, v, m)), h,
        Equal.sym(P.Ws(), Rl.Fragment.words(ws, Nm.Trie.set(Nat, k, v, m)), Rl.Fragment.words(ws, m), words.other(ws, k, v, m, e)))

# k loses its slot, and its callers wait
def good.lose(g: Si.Piece(), +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +k: S.Name(), +v: Maybe<&2, Nat>, +y: Rl.Fragment, h: Good(g, xs, m0, m, None{}, y)) -> Good(g, xs, m0, Nm.Trie.set(Nat, k, v, m), Some{k}, y):
  match g:
    case Some{_}:
      h
    case None{}:
      (old, keep) = h
      (old, wait.if(Names(Fw(y), k), Fw(y), m0, m, k, v, {==}, keep))

def set.again(b: Bool, +q: S.Name(), +k: S.Name(), +j: Nat, +m: R.Names(), +e: {Nm.Trie.get(Nat, k, m) == Some{j} : Maybe<&2, Nat>}, +eb: {Sd.Name.is_eq(q, k) == b : Bool}) -> {Nm.Trie.get(Nat, q, Nm.Trie.set(Nat, k, Some{j}, m)) == Nm.Trie.get(Nat, q, m) : Maybe<&2, Nat>}:
  match b:
    case True{}:
      %Equal.sym(S.Name(), q, k, Np.name.eq(q, k, eb)) : {Nm.Trie.get(Nat, _, Nm.Trie.set(Nat, k, Some{j}, m)) == Nm.Trie.get(Nat, _, m) : Maybe<&2, Nat>}
      Equal.trans(Maybe<&2, Nat>, Nm.Trie.get(Nat, k, Nm.Trie.set(Nat, k, Some{j}, m)), Some{j}, Nm.Trie.get(Nat, k, m), Np.get.same(Nat, k, Some{j}, m), Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, k, m), Some{j}, e))
    case False{}:
      Np.get.other(Nat, q, k, Some{j}, m, eb)

def words.set(ws: P.Ws(), +k: S.Name(), +j: Nat, +m: R.Names(), +e: {Nm.Trie.get(Nat, k, m) == Some{j} : Maybe<&2, Nat>}) -> {Rl.Fragment.words(ws, Nm.Trie.set(Nat, k, Some{j}, m)) == Rl.Fragment.words(ws, m) : P.Ws()}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{+f}, Nil{}}:
      Equal.cong(Maybe<&2, Nat>, P.Ws(), i => [Rl.Fragment.target(i)], Nm.Trie.get(Nat, Lk.Fn.key(f), Nm.Trie.set(Nat, k, Some{j}, m)), Nm.Trie.get(Nat, Lk.Fn.key(f), m),
        set.again(Sd.Name.is_eq(Lk.Fn.key(f), k), Lk.Fn.key(f), k, j, m, e, {==}))
    case Con{Cd.Word32.fn{_}, Con{_, _}}:
      {==}
    case Con{Cd.Word32.k{_}, _}:
      {==}
    case Con{Cd.Word32.label{_}, _}:
      {==}
    case Con{Cd.Word32.high{_, _}, _}:
      {==}

# k keeps its slot j
def good.stay(g: Si.Piece(), +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +k: S.Name(), +j: Nat, +y: Rl.Fragment, +e: {Nm.Trie.get(Nat, k, m) == Some{j} : Maybe<&2, Nat>}, h: Good(g, xs, m0, m, None{}, y)) -> Good(g, xs, m0, Nm.Trie.set(Nat, k, Some{j}, m), None{}, y):
  match g:
    case Some{_}:
      h
    case None{}:
      (old, keep) = h
      (old, Equal.trans(P.Ws(), Rl.Fragment.words(Fw(y), m0), Rl.Fragment.words(Fw(y), m), Rl.Fragment.words(Fw(y), Nm.Trie.set(Nat, k, Some{j}, m)), keep,
        Equal.sym(P.Ws(), Rl.Fragment.words(Fw(y), Nm.Trie.set(Nat, k, Some{j}, m)), Rl.Fragment.words(Fw(y), m), words.set(Fw(y), k, j, m, e))))
