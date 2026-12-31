# The pieces that a turn writes, for a whole row
# ==============================================
#
# A change of one cell writes its pieces, and those that call its name when its slot changes. All other pieces stay as they were.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/bittree.bend as Btp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./callers.bend as Cl
import ./cell_table.bend as Ce
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./edit.bend as J
import ./first_slots.bend as S
import ./marks.bend as Mk
import ./pieces.bend as P
import ./pieces_tree.bend as T
import ./sites.bend as Si
import ./trace.bend as Tc

# Trees
# -----

def merge.first(a: Si.Piece(), b: Si.Piece()) -> {Btp.Maybe.merge(~Rl.Fragment, ~(x => y => x), a, b) == Si.Else(a, b) : Si.Piece()}:
  match a b:
    case None{} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case Some{_} None{}:
      {==}
    case Some{_} Some{_}:
      {==}

def merge.at(k: U32, +a: T.Tree(), +b: T.Tree(), +ha: T.Wf(a), +hb: T.Wf(b)) -> {Bt.BitTree.get32(Rl.Fragment, T.Merge(a, b), k) == Si.Else(Bt.BitTree.get32(Rl.Fragment, a, k), Bt.BitTree.get32(Rl.Fragment, b, k)) : Si.Piece()}:
  match k:
    case U32{+w}:
      +ga = Bt.BitTree.get(Rl.Fragment, Nu.n32(), w, a)
      +gb = Bt.BitTree.get(Rl.Fragment, Nu.n32(), w, b)
      Equal.trans(Si.Piece(), Bt.BitTree.get(Rl.Fragment, Nu.n32(), w, T.Merge(a, b)), Btp.Maybe.merge(~Rl.Fragment, ~(x => y => x), ga, gb), Si.Else(ga, gb),
        Btp.get.merge(~Rl.Fragment, ~(x => y => x), Nu.n32(), w, a, b, ha, hb), merge.first(ga, gb))

# writes do not reach what stands behind them
def puts.high(xs: P.Fs(), +t: Cl.Tr(), +i: Nat, +k: Nat, +n: Nat, +small: P.Small(n), +fk: Cl.Fits(k), f: P.Fit(xs, i, n), +le: {Nat.is_le(Nat.add(R.Len(xs), i), k) == True{} : Bool}) -> {Cl.Get(P.Puts(xs, t), k) == Cl.Get(t, k) : Si.Piece()}:
  match xs f:
    case Nil{} _:
      {==}
    case Con{Rl.Fragment{+j, +w, +top, +ws}, +rest} Tuple{+q, +more}:
      +x : Rl.Fragment = Rl.Fragment{j, w, top, ws}
      +le1 : {Nat.is_le(Nat.add(R.Len(rest), 1n+i), k) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(R.Len(rest), 1n+i), 1n+Nat.add(R.Len(rest), i), K.add.succ(R.Len(rest), i)) : {Nat.is_le(_, k) == True{} : Bool}; le)
      +lt = K.le.lt(i, k, K.le.trans(1n+i, Nat.add(R.Len(rest), 1n+i), k, K.le.right(R.Len(rest), 1n+i), le1))
      +fi = N.fits.le(Nu.n32(), i, n, K.lt.weak(i, n, K.le.lt(i, n, P.fit.le(rest, 1n+i, n, more))), small)
      Equal.trans(Si.Piece(), Cl.Get(P.Puts(rest, P.Put(x, t)), k), Cl.Get(P.Put(x, t), k), Cl.Get(t, k), puts.high(rest, P.Put(x, t), 1n+i, k, n, small, fk, more, le1),
        (%Equal.sym(Nat, j, i, q) : {Cl.Get(Rl.Changes.set(t, _, w, top, ws), k) == Cl.Get(t, k) : Si.Piece()};
          Btp.get32.other(Rl.Fragment, U32.from_nat(k), U32.from_nat(i), Rl.Fragment{i, w, top, ws}, t, J.nat.ne.u32(k, i, fk, fi, Si.ne.gt(k, i, lt)))))

# Pieces beside a cell
# --------------------

type Side<-k: Nat, -lo: Nat, -hi: Nat> is Data:
  Side.low{lt: {Nat.is_lt(k, lo) == True{} : Bool}}
  Side.high{le: {Nat.is_le(hi, k) == True{} : Bool}}

# the pieces ys stand beside the indexes from lo to hi
def Far(ys: P.Fs(), +lo: Nat, +hi: Nat) -> Data:
  match ys:
    case Nil{}:
      Unit
    case Con{+y, rest}:
      K.P2(K.P2(Cl.Fits(Mk.Idx(y)), Side<Mk.Idx(y), lo, hi>), Far(rest, lo, hi))

def far.low(ys: P.Fs(), +i: Nat, +lo: Nat, +hi: Nat, +fl: Cl.Fits(lo), m: P.Numbered(ys, i), +le: {Nat.is_le(Nat.add(R.Len(ys), i), lo) == True{} : Bool}) -> Far(ys, lo, hi):
  match ys m:
    case Nil{} _:
      Unit{}
    case Con{Rl.Fragment{+j, _, _, _}, +rest} Tuple{+q, more}:
      +le1 : {Nat.is_le(Nat.add(R.Len(rest), 1n+i), lo) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(R.Len(rest), 1n+i), 1n+Nat.add(R.Len(rest), i), K.add.succ(R.Len(rest), i)) : {Nat.is_le(_, lo) == True{} : Bool}; le)
      +lt = K.le.lt(i, lo, K.le.trans(1n+i, Nat.add(R.Len(rest), 1n+i), lo, K.le.right(R.Len(rest), 1n+i), le1))
      (((%Equal.sym(Nat, j, i, q) : Cl.Fits(_); N.fits.le(Nu.n32(), i, lo, K.lt.weak(i, lo, lt), fl)), Side.low{(%Equal.sym(Nat, j, i, q) : {Nat.is_lt(_, lo) == True{} : Bool}; lt)}), far.low(rest, 1n+i, lo, hi, fl, more, le1))

def far.high(ys: P.Fs(), +i: Nat, +lo: Nat, +hi: Nat, +n: Nat, +small: P.Small(n), m: P.Numbered(ys, i), +ge: {Nat.is_le(hi, i) == True{} : Bool}, +le: {Nat.is_le(Nat.add(R.Len(ys), i), n) == True{} : Bool}) -> Far(ys, lo, hi):
  match ys m:
    case Nil{} _:
      Unit{}
    case Con{Rl.Fragment{+j, _, _, _}, +rest} Tuple{+q, more}:
      +le1 : {Nat.is_le(Nat.add(R.Len(rest), 1n+i), n) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(R.Len(rest), 1n+i), 1n+Nat.add(R.Len(rest), i), K.add.succ(R.Len(rest), i)) : {Nat.is_le(_, n) == True{} : Bool}; le)
      +lt = K.le.lt(i, n, K.le.trans(1n+i, Nat.add(R.Len(rest), 1n+i), n, K.le.right(R.Len(rest), 1n+i), le1))
      (((%Equal.sym(Nat, j, i, q) : Cl.Fits(_); N.fits.le(Nu.n32(), i, n, K.lt.weak(i, n, lt), small)), Side.high{(%Equal.sym(Nat, j, i, q) : {Nat.is_le(hi, _) == True{} : Bool}; ge)}), far.high(rest, 1n+i, lo, hi, n, small, more, K.le.succ(hi, i, ge), le1))

def puts.far(+xs: P.Fs(), +t: Cl.Tr(), +i: Nat, +k: Nat, +n: Nat, +small: P.Small(n), +fk: Cl.Fits(k), +f: P.Fit(xs, i, n), s: Side<k, i, Nat.add(R.Len(xs), i)>) -> {Cl.Get(P.Puts(xs, t), k) == Cl.Get(t, k) : Si.Piece()}:
  match s:
    case Side.low{lt}:
      P.puts.other(xs, t, i, k, n, small, f, lt)
    case Side.high{le}:
      puts.high(xs, t, i, k, n, small, fk, f, le)

# Each piece calls for itself
# ---------------------------

# the callers in fs of k at the pieces ys are these pieces
def Lone(ys: P.Fs(), +fs: P.Fs(), +k: S.Name()) -> Data:
  match ys:
    case Nil{}:
      Unit
    case Con{+y, rest}:
      K.P2({Si.Site(fs, k, Mk.Idx(y)) == Si.Own(y, k, Mk.Idx(y)) : Si.Piece()}, Lone(rest, fs, k))

def lone.split(ys: P.Fs(), +zs: P.Fs(), +fs: P.Fs(), +k: S.Name(), h: Lone(K.app(Rl.Fragment, ys, zs), fs, k)) -> K.P2(Lone(ys, fs, k), Lone(zs, fs, k)):
  match ys:
    case Nil{}:
      (Unit{}, h)
    case Con{+y, +rest}:
      (e, more) = h
      Mk.pair.in({Si.Site(fs, k, Mk.Idx(y)) == Si.Own(y, k, Mk.Idx(y)) : Si.Piece()}, Lone(rest, fs, k), Lone(zs, fs, k), e, lone.split(rest, zs, fs, k, more))

def own.far(x: Rl.Fragment, +k: S.Name(), +i: Nat, e: {Nat.is_eq(i, Mk.Idx(x)) == False{} : Bool}) -> {Si.Own(x, k, i) == None{} : Si.Piece()}:
  match x:
    case Rl.Fragment{_, _, _, Nil{}}:
      {==}
    case Rl.Fragment{+j, +w, +t, Con{Cd.Word32.fn{+f}, Nil{}}}:
      +x : Rl.Fragment = Rl.Fragment{j, w, t, [Cd.Word32.fn{f}]}
      %Equal.sym(Bool, Nat.is_eq(i, j), False{}, e) : {Si.Hits(Sd.Name.is_eq(k, Lk.Fn.key(f)) && _, x) == None{} : Si.Piece()}
      %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Lk.Fn.key(f)), False{}), False{}, K.and.f(Sd.Name.is_eq(k, Lk.Fn.key(f)))) : {Si.Hits(_, x) == None{} : Si.Piece()}
      {==}
    case Rl.Fragment{_, _, _, Con{Cd.Word32.fn{_}, Con{_, _}}}:
      {==}
    case Rl.Fragment{_, _, _, Con{Cd.Word32.k{_}, _}}:
      {==}
    case Rl.Fragment{_, _, _, Con{Cd.Word32.label{_}, _}}:
      {==}
    case Rl.Fragment{_, _, _, Con{Cd.Word32.high{_, _}, _}}:
      {==}

def site.before(xs: P.Fs(), +i: Nat, +k: S.Name(), +h: Nat, m: P.Numbered(xs, i), +lt: {Nat.is_lt(h, i) == True{} : Bool}) -> {Si.Site(xs, k, h) == None{} : Si.Piece()}:
  match xs m:
    case Nil{} _:
      {==}
    case Con{Rl.Fragment{+j, +w, +t, +ws}, +rest} Tuple{+q, more}:
      Si.none.two(Si.Site(rest, k, h), Si.Own(Rl.Fragment{j, w, t, ws}, k, h), site.before(rest, 1n+i, k, h, more, K.lt.succ(h, i, lt)),
        own.far(Rl.Fragment{j, w, t, ws}, k, h, (%Equal.sym(Nat, j, i, q) : {Nat.is_eq(h, _) == False{} : Bool}; K.lt.ne(h, i, lt))))

# one piece more in front of fs
def lone.next(ys: P.Fs(), +a: Nat, +x: Rl.Fragment, +fs: P.Fs(), +k: S.Name(), m: P.Numbered(ys, a), +lt: {Nat.is_lt(Mk.Idx(x), a) == True{} : Bool}, h: Lone(ys, fs, k)) -> Lone(ys, Con{x, fs}, k):
  match ys m h:
    case Nil{} _ _:
      Unit{}
    case Con{Rl.Fragment{+j, +w, +t, +ws}, +rest} Tuple{+q, more} Tuple{+e, others}:
      +y : Rl.Fragment = Rl.Fragment{j, w, t, ws}
      ((%Equal.sym(Si.Piece(), Si.Own(x, k, j), None{}, own.far(x, k, j, (%Equal.sym(Nat, j, a, q) : {Nat.is_eq(_, Mk.Idx(x)) == False{} : Bool}; Si.ne.gt(a, Mk.Idx(x), lt)))) : {Si.Else(Si.Site(fs, k, j), _) == Si.Own(y, k, j) : Si.Piece()};
        %Equal.sym(Si.Piece(), Si.Else(Si.Site(fs, k, j), None{}), Si.Site(fs, k, j), Si.or.none(Si.Site(fs, k, j))) : {_ == Si.Own(y, k, j) : Si.Piece()}; e),
        lone.next(rest, 1n+a, x, fs, k, more, K.lt.succ(Mk.Idx(x), a, lt), others))

def lone.all(xs: P.Fs(), +i: Nat, +k: S.Name(), +m: P.Numbered(xs, i)) -> Lone(xs, xs, k):
  match xs m:
    case Nil{} _:
      Unit{}
    case Con{Rl.Fragment{+j, +w, +t, +ws}, +rest} Tuple{+q, +more}:
      +x : Rl.Fragment = Rl.Fragment{j, w, t, ws}
      +lt : {Nat.is_lt(j, 1n+i) == True{} : Bool} = (%Equal.sym(Nat, j, i, q) : {Nat.is_lt(_, 1n+i) == True{} : Bool}; K.lt.next(i))
      ((%Equal.sym(Si.Piece(), Si.Site(rest, k, j), None{}, site.before(rest, 1n+i, k, j, more, lt)) : {Si.Else(_, Si.Own(x, k, j)) == Si.Own(x, k, j) : Si.Piece()}; {==}),
        lone.next(rest, 1n+i, x, rest, k, more, lt, lone.all(rest, 1n+i, k, more)))

# The pieces beside a change
# --------------------------

# a new slot of k: its callers are marked
def beside.new(ys: P.Fs(), +c: P.Fs(), +j: Nat, +n: Nat, +small: P.Small(n), +f: P.Fit(c, j, n), +js: Cl.Tr(), +wj: T.Wf(js), -names: R.Names(), +cl: Rl.Callers(), +cs: R.Cells(), +tr: Tc.Trace<names, cl, cs>, +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +k: S.Name(), +v: Maybe<&2, Nat>,
  far: Far(ys, j, Nat.add(R.Len(c), j)), lone: Lone(ys, R.Frags(cs), k), h: Mk.Marked(ys, js, xs, m0, m, Some{k})) -> Mk.Marked(ys, P.Puts(c, T.Merge(js, Rl.Callers.get(cl, k))), xs, m0, Nm.Trie.set(Nat, k, v, m), None{}):
  match ys far lone h:
    case Nil{} _ _ _:
      Unit{}
    case Con{+y, +rest} Tuple{Tuple{+fk, side}, farther} Tuple{+one, others} Tuple{e, more}:
      +i = Mk.Idx(y)
      +st = Rl.Callers.get(cl, k)
      +t = T.Merge(js, st)
      +b = Mk.Names(Mk.Fw(y), k)
      +own : {Cl.Get(st, i) == Si.Hits(b, y) : Si.Piece()} = K.trans3(Si.Piece(), Cl.Get(st, i), Si.Site(R.Frags(cs), k, i), Si.Own(y, k, i), Si.Hits(b, y), Cl.callers.are(names, cl, cs, k, i, fk, tr), one, Mk.own.is(b, y, k, {==}))
      +got : {Cl.Get(P.Puts(c, t), i) == Si.Else(Cl.Get(js, i), Si.Hits(b, y)) : Si.Piece()} = Equal.trans(Si.Piece(), Cl.Get(P.Puts(c, t), i), Cl.Get(t, i), Si.Else(Cl.Get(js, i), Si.Hits(b, y)), puts.far(c, t, j, i, n, small, fk, f, side),
        (%own : {Cl.Get(t, i) == Si.Else(Cl.Get(js, i), _) : Si.Piece()}; merge.at(U32.from_nat(i), js, st, wj, T.sites.get(cl, k, Mk.trace.wf(names, cl, cs, tr)))))
      ((%Equal.sym(Si.Piece(), Cl.Get(P.Puts(c, t), i), Si.Else(Cl.Get(js, i), Si.Hits(b, y)), got) : Mk.Good(_, xs, m0, Nm.Trie.set(Nat, k, v, m), None{}, y);
        Mk.good.new(Cl.Get(js, i), b, xs, m0, m, k, v, y, {==}, e)),
        beside.new(rest, c, j, n, small, f, js, wj, names, cl, cs, tr, xs, m0, m, k, v, farther, others, more))

def beside.lose(ys: P.Fs(), +c: P.Fs(), +j: Nat, +n: Nat, +small: P.Small(n), +f: P.Fit(c, j, n), +js: Cl.Tr(), +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +k: S.Name(), +v: Maybe<&2, Nat>,
  far: Far(ys, j, Nat.add(R.Len(c), j)), h: Mk.Marked(ys, js, xs, m0, m, None{})) -> Mk.Marked(ys, P.Puts(c, js), xs, m0, Nm.Trie.set(Nat, k, v, m), Some{k}):
  match ys far h:
    case Nil{} _ _:
      Unit{}
    case Con{+y, +rest} Tuple{Tuple{+fk, side}, farther} Tuple{e, more}:
      +i = Mk.Idx(y)
      ((%Equal.sym(Si.Piece(), Cl.Get(P.Puts(c, js), i), Cl.Get(js, i), puts.far(c, js, j, i, n, small, fk, f, side)) : Mk.Good(_, xs, m0, Nm.Trie.set(Nat, k, v, m), Some{k}, y); Mk.good.lose(Cl.Get(js, i), xs, m0, m, k, v, y, e)),
        beside.lose(rest, c, j, n, small, f, js, xs, m0, m, k, v, farther, more))

def beside.stay(ys: P.Fs(), +c: P.Fs(), +j: Nat, +n: Nat, +small: P.Small(n), +f: P.Fit(c, j, n), +js: Cl.Tr(), +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +k: S.Name(), +s: Nat, +es: {Nm.Trie.get(Nat, k, m) == Some{s} : Maybe<&2, Nat>},
  far: Far(ys, j, Nat.add(R.Len(c), j)), h: Mk.Marked(ys, js, xs, m0, m, None{})) -> Mk.Marked(ys, P.Puts(c, js), xs, m0, Nm.Trie.set(Nat, k, Some{s}, m), None{}):
  match ys far h:
    case Nil{} _ _:
      Unit{}
    case Con{+y, +rest} Tuple{Tuple{+fk, side}, farther} Tuple{e, more}:
      +i = Mk.Idx(y)
      ((%Equal.sym(Si.Piece(), Cl.Get(P.Puts(c, js), i), Cl.Get(js, i), puts.far(c, js, j, i, n, small, fk, f, side)) : Mk.Good(_, xs, m0, Nm.Trie.set(Nat, k, Some{s}, m), None{}, y); Mk.good.stay(Cl.Get(js, i), xs, m0, m, k, s, y, es, e)),
        beside.stay(rest, c, j, n, small, f, js, xs, m0, m, k, s, es, farther, more))

def marked.wait(ys: P.Fs(), +js: Cl.Tr(), +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +k: S.Name(), h: Mk.Marked(ys, js, xs, m0, m, None{})) -> Mk.Marked(ys, js, xs, m0, m, Some{k}):
  match ys h:
    case Nil{} _:
      Unit{}
    case Con{+y, +rest} Tuple{e, more}:
      (Mk.good.wait(Cl.Get(js, Mk.Idx(y)), xs, m0, m, k, y, e), marked.wait(rest, js, xs, m0, m, k, more))

# the pieces of the change itself
def marked.self(ys: P.Fs(), +i: Nat, +js: Cl.Tr(), +xs: P.Fs(), +m0: R.Names(), +m: R.Names(), +q: Maybe<&2, S.Name()>, m1: P.Numbered(ys, i), h: P.Holds(js, i, ys)) -> Mk.Marked(ys, js, xs, m0, m, q):
  match ys m1 h:
    case Nil{} _ _:
      Unit{}
    case Con{Rl.Fragment{+j, +w, +t, +ws}, +rest} Tuple{+e, more} Tuple{+got, others}:
      +y : Rl.Fragment = Rl.Fragment{j, w, t, ws}
      ((%Equal.sym(Nat, j, i, e) : Mk.Good(Cl.Get(js, _), xs, m0, m, q, y); %Equal.sym(Si.Piece(), Cl.Get(js, i), Some{y}, got) : Mk.Good(_, xs, m0, m, q, y); {==}), marked.self(rest, 1n+i, js, xs, m0, m, q, more, others))
