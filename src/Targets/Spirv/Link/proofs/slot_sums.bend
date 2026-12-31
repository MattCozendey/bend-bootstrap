# The words and the largest frame of all slots
# ============================================
#
# The tree of the slots keeps both. A slot that was not there adds its words, and its frame when
# that is larger.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/bittree.bend as Btp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./edit.bend as J
import ./pieces.bend as P
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./first_slots.bend as S

def Zero() -> Ed.Measure:
  Ed.Measure{8n, 0n}

def Sum(t: Ed.Bodies.Tree()) -> Ed.Measure:
  Ed.Bodies.measure(t)

def Get(d: Nat, w: Word(d), t: Ed.Bodies.Tree()) -> Maybe<&2, Ed.Slot>:
  Bt.MonTree.get(Ed.Measure, Ed.Slot, d, w, t)

def Put(d: Nat, w: Word(d), s: Ed.Slot, t: Ed.Bodies.Tree()) -> Ed.Bodies.Tree():
  Bt.MonTree.set(~Ed.Measure, ~Ed.Slot, ~Ed.Measure{8n, 0n}, ~(s => Ed.Slot.measure(s)), ~(a => b => Ed.Measure.join(a, b)), d, w, s, t)

# a tree of the depth d, whose nodes have the sums of their sides
def Ok(t: Ed.Bodies.Tree(), +d: Nat) -> Data:
  match t:
    case Bt.MonTree.none{}:
      Unit
    case Bt.MonTree.leaf{_}:
      {d == 0n : Nat}
    case Bt.MonTree.node{m, +lo, +hi}:
      match d:
        case 0n:
          {False{} == True{} : Bool}
        case 1n++p:
          K.P2({m == Ed.Measure.join(Sum(lo), Sum(hi)) : Ed.Measure}, K.P2(Ok(lo, p), Ok(hi, p)))

# Joins
# -----

def max.comm(a: Nat, b: Nat) -> {Nat.max(a, b) == Nat.max(b, a) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n++p 1n++q:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.max(p, q), Nat.max(q, p), max.comm(p, q))

def join.eq(-a: Nat, -b: Nat, -c: Nat, -d: Nat, e: {a == b : Nat}, f: {c == d : Nat}) -> {Ed.Measure{a, c} == Ed.Measure{b, d} : Ed.Measure}:
  K.cong2(Nat, Nat, Ed.Measure, x => y => Ed.Measure{x, y}, a, b, c, d, e, f)

def join.comm(a: Ed.Measure, b: Ed.Measure) -> {Ed.Measure.join(a, b) == Ed.Measure.join(b, a) : Ed.Measure}:
  match a b:
    case Ed.Measure{+k, +m} Ed.Measure{+l, +n}:
      join.eq(Nat.max(k, l), Nat.max(l, k), Nat.add(m, n), Nat.add(n, m), max.comm(k, l), K.add.comm(m, n))

def join.assoc(a: Ed.Measure, b: Ed.Measure, c: Ed.Measure) -> {Ed.Measure.join(a, Ed.Measure.join(b, c)) == Ed.Measure.join(Ed.Measure.join(a, b), c) : Ed.Measure}:
  match a b c:
    case Ed.Measure{+k, +m} Ed.Measure{+l, +n} Ed.Measure{+j, +o}:
      join.eq(Nat.max(k, Nat.max(l, j)), Nat.max(Nat.max(k, l), j), Nat.add(m, Nat.add(n, o)), Nat.add(Nat.add(m, n), o), Mx.max.assoc(k, l, j),
        Equal.sym(Nat, Nat.add(Nat.add(m, n), o), Nat.add(m, Nat.add(n, o)), K.add.assoc(m, n, o)))

def join.zero(s: Ed.Measure, e: {Nat.is_le(8n, Ed.Measure.top(s)) == True{} : Bool}) -> {Ed.Measure.join(Zero(), s) == s : Ed.Measure}:
  match s:
    case Ed.Measure{+k, +m}:
      join.eq(Nat.max(8n, k), k, m, m, Mx.max.less(8n, k, e), {==})

def slot.top(s: Ed.Slot) -> {Nat.is_le(8n, Ed.Measure.top(Ed.Slot.measure(s))) == True{} : Bool}:
  match s:
    case Ed.Slot{None{}, _}:
      {==}
    case Ed.Slot{Some{Cd.Body{_, +k, _, _}}, _}:
      Mx.max.r(k, 8n)

# a new measure c moves past the other side
def join.last(+a: Ed.Measure, +b: Ed.Measure, +c: Ed.Measure) -> {Ed.Measure.join(Ed.Measure.join(a, c), b) == Ed.Measure.join(Ed.Measure.join(a, b), c) : Ed.Measure}:
  %join.assoc(a, c, b) : {_ == Ed.Measure.join(Ed.Measure.join(a, b), c) : Ed.Measure}
  %join.comm(b, c) : {Ed.Measure.join(a, _) == Ed.Measure.join(Ed.Measure.join(a, b), c) : Ed.Measure}
  join.assoc(a, b, c)

# One slot more
# -------------

def ok.sum(-m: Ed.Measure, -lo: Ed.Bodies.Tree(), -hi: Ed.Bodies.Tree(), -p: Nat, h: Ok(Bt.MonTree.node{m, lo, hi}, 1n+p)) -> {m == Ed.Measure.join(Sum(lo), Sum(hi)) : Ed.Measure}:
  (x, _) = h
  x

def ok.lo(-m: Ed.Measure, -lo: Ed.Bodies.Tree(), -hi: Ed.Bodies.Tree(), -p: Nat, h: Ok(Bt.MonTree.node{m, lo, hi}, 1n+p)) -> Ok(lo, p):
  (_, (x, _)) = h
  x

def ok.hi(-m: Ed.Measure, -lo: Ed.Bodies.Tree(), -hi: Ed.Bodies.Tree(), -p: Nat, h: Ok(Bt.MonTree.node{m, lo, hi}, 1n+p)) -> Ok(hi, p):
  (_, (_, x)) = h
  x

def succ.zero(-G: Type, -p: Nat, e: {1n+p == 0n : Nat}) -> G:
  K.ff(G, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 1n+p, 0n, e))

def some.none(-G: Type, -s: Ed.Slot, e: {Some{s} == None{} : Maybe<&2, Ed.Slot>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, Ed.Slot>, Bool, x => Maybe.is_none(&2, Ed.Slot, x), Some{s}, None{}, e))

def ok.put(d: Nat, w: Word(d), +s: Ed.Slot, t: Ed.Bodies.Tree(), +h: Ok(t, d)) -> Ok(Put(d, w, s, t), d):
  match d w t:
    case 0n WNil{} _:
      {==}
    case 1n++p WCon{False{}, +r} Bt.MonTree.none{}:
      ({==}, (ok.put(p, r, s, Bt.MonTree.none{}, Unit{}), Unit{}))
    case 1n++p WCon{True{}, +r} Bt.MonTree.none{}:
      ({==}, (Unit{}, ok.put(p, r, s, Bt.MonTree.none{}, Unit{})))
    case 1n++p WCon{False{}, +r} Bt.MonTree.leaf{_}:
      ({==}, (ok.put(p, r, s, Bt.MonTree.none{}, Unit{}), Unit{}))
    case 1n++p WCon{True{}, +r} Bt.MonTree.leaf{_}:
      ({==}, (Unit{}, ok.put(p, r, s, Bt.MonTree.none{}, Unit{})))
    case 1n++p WCon{False{}, +r} Bt.MonTree.node{+m, +lo, +hi}:
      ({==}, (ok.put(p, r, s, lo, ok.lo(m, lo, hi, p, h)), ok.hi(m, lo, hi, p, h)))
    case 1n++p WCon{True{}, +r} Bt.MonTree.node{+m, +lo, +hi}:
      ({==}, (ok.lo(m, lo, hi, p, h), ok.put(p, r, s, hi, ok.hi(m, lo, hi, p, h))))

# a slot that was not there joins the sum
def sum.new(d: Nat, w: Word(d), +s: Ed.Slot, t: Ed.Bodies.Tree(), +h: Ok(t, d), +e: {Get(d, w, t) == None{} : Maybe<&2, Ed.Slot>}) ->
  {Sum(Put(d, w, s, t)) == Ed.Measure.join(Sum(t), Ed.Slot.measure(s)) : Ed.Measure}:
  match d w t:
    case 0n WNil{} Bt.MonTree.none{}:
      Equal.sym(Ed.Measure, Ed.Measure.join(Zero(), Ed.Slot.measure(s)), Ed.Slot.measure(s), join.zero(Ed.Slot.measure(s), slot.top(s)))
    case 0n WNil{} Bt.MonTree.leaf{+v}:
      some.none({Ed.Slot.measure(s) == Ed.Measure.join(Ed.Slot.measure(v), Ed.Slot.measure(s)) : Ed.Measure}, v, e)
    case 0n WNil{} Bt.MonTree.node{+m, _, _}:
      K.ff({Ed.Slot.measure(s) == Ed.Measure.join(m, Ed.Slot.measure(s)) : Ed.Measure}, h)
    case 1n++p WCon{False{}, +r} Bt.MonTree.none{}:
      +one = Ed.Measure.join(Zero(), Ed.Slot.measure(s))
      %Equal.sym(Ed.Measure, Sum(Put(p, r, s, Bt.MonTree.none{})), one, sum.new(p, r, s, Bt.MonTree.none{}, Unit{}, Btp.mon.get.none(Ed.Measure, Ed.Slot, p, r))) :
        {Ed.Measure.join(_, Zero()) == one : Ed.Measure}
      join.last(Zero(), Zero(), Ed.Slot.measure(s))
    case 1n++p WCon{True{}, +r} Bt.MonTree.none{}:
      +one = Ed.Measure.join(Zero(), Ed.Slot.measure(s))
      %Equal.sym(Ed.Measure, Sum(Put(p, r, s, Bt.MonTree.none{})), one, sum.new(p, r, s, Bt.MonTree.none{}, Unit{}, Btp.mon.get.none(Ed.Measure, Ed.Slot, p, r))) :
        {Ed.Measure.join(Zero(), _) == one : Ed.Measure}
      join.assoc(Zero(), Zero(), Ed.Slot.measure(s))
    case 1n++p WCon{+b, +r} Bt.MonTree.leaf{+v}:
      succ.zero({Sum(Put(1n+p, WCon{b, r}, s, Bt.MonTree.leaf{v})) == Ed.Measure.join(Ed.Slot.measure(v), Ed.Slot.measure(s)) : Ed.Measure}, p, h)
    case 1n++p WCon{False{}, +r} Bt.MonTree.node{+m, +lo, +hi}:
      +x = Ed.Slot.measure(s)
      %Equal.sym(Ed.Measure, m, Ed.Measure.join(Sum(lo), Sum(hi)), ok.sum(m, lo, hi, p, h)) : {Ed.Measure.join(Sum(Put(p, r, s, lo)), Sum(hi)) == Ed.Measure.join(_, x) : Ed.Measure}
      %Equal.sym(Ed.Measure, Sum(Put(p, r, s, lo)), Ed.Measure.join(Sum(lo), x), sum.new(p, r, s, lo, ok.lo(m, lo, hi, p, h), e)) :
        {Ed.Measure.join(_, Sum(hi)) == Ed.Measure.join(Ed.Measure.join(Sum(lo), Sum(hi)), x) : Ed.Measure}
      join.last(Sum(lo), Sum(hi), x)
    case 1n++p WCon{True{}, +r} Bt.MonTree.node{+m, +lo, +hi}:
      +x = Ed.Slot.measure(s)
      %Equal.sym(Ed.Measure, m, Ed.Measure.join(Sum(lo), Sum(hi)), ok.sum(m, lo, hi, p, h)) : {Ed.Measure.join(Sum(lo), Sum(Put(p, r, s, hi))) == Ed.Measure.join(_, x) : Ed.Measure}
      %Equal.sym(Ed.Measure, Sum(Put(p, r, s, hi)), Ed.Measure.join(Sum(hi), x), sum.new(p, r, s, hi, ok.hi(m, lo, hi, p, h), e)) :
        {Ed.Measure.join(Sum(lo), _) == Ed.Measure.join(Ed.Measure.join(Sum(lo), Sum(hi)), x) : Ed.Measure}
      join.assoc(Sum(lo), Sum(hi), x)

# All pieces
# ----------

def Raw(t: Ed.Bodies.Tree(), k: U32) -> Maybe<&2, Ed.Slot>:
  match k:
    case U32{w}:
      Get(Nu.n32(), w, t)

def All(+t: Ed.Bodies.Tree()) -> Data:
  Ok(t, Nu.n32())

def all.set(k: U32, +b: Cd.Body, +t: Ed.Bodies.Tree(), +h: All(t)) -> All(Ed.Bodies.set.u32(t, k, Some{b})):
  match k:
    case U32{+w}:
      ok.put(Nu.n32(), w, Ed.Slot.of(Some{b}), t, h)

def all.sum(k: U32, +b: Cd.Body, +t: Ed.Bodies.Tree(), +h: All(t), +e: {Raw(t, k) == None{} : Maybe<&2, Ed.Slot>}) ->
  {Sum(Ed.Bodies.set.u32(t, k, Some{b})) == Ed.Measure.join(Sum(t), Ed.Slot.measure(Ed.Slot.of(Some{b}))) : Ed.Measure}:
  match k:
    case U32{+w}:
      sum.new(Nu.n32(), w, Ed.Slot.of(Some{b}), t, h, e)

def raw.other(i: U32, j: U32, +t: Ed.Bodies.Tree(), +b: Cd.Body, ne: {U32.is_eq(i, j) == False{} : Bool}) -> {Raw(Ed.Bodies.set.u32(t, j, Some{b}), i) == Raw(t, i) : Maybe<&2, Ed.Slot>}:
  match i j:
    case U32{+a} U32{+c}:
      Btp.mon.get.other(~Ed.Measure, ~Ed.Slot, ~Ed.Measure{8n, 0n}, ~(s => Ed.Slot.measure(s)), ~(x => y => Ed.Measure.join(x, y)), Nu.n32(), a, c, Ed.Slot.of(Some{b}), t, ne)

def raw.none(k: U32) -> {Raw(Bt.MonTree.none{}, k) == None{} : Maybe<&2, Ed.Slot>}:
  match k:
    case U32{+w}:
      Btp.mon.get.none(Ed.Measure, Ed.Slot, Nu.n32(), w)

# no slot from i on is there
def Free(xs: P.Fs(), +i: Nat, +t: Ed.Bodies.Tree()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{_, rest}:
      K.P2({Raw(t, U32.from_nat(i)) == None{} : Maybe<&2, Ed.Slot>}, Free(rest, 1n+i, t))

def free.none(xs: P.Fs(), +i: Nat) -> Free(xs, i, Bt.MonTree.none{}):
  match xs:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      (raw.none(U32.from_nat(i)), free.none(rest, 1n+i))

def free.set(xs: P.Fs(), +i: Nat, +j: Nat, +n: Nat, +small: P.Small(n), +t: Ed.Bodies.Tree(), +b: Cd.Body, f: P.Fit(xs, j, n), +lt: {Nat.is_lt(i, j) == True{} : Bool}, a: Free(xs, j, t)) ->
  Free(xs, j, Ed.Bodies.set(t, i, Some{b})):
  match xs f a:
    case Nil{} _ _:
      Unit{}
    case Con{Rl.Fragment{_, _, _, _}, +rest} Tuple{_, +more} Tuple{+e, +others}:
      +le = K.lt.weak(j, n, K.le.lt(j, n, P.fit.le(rest, 1n+j, n, more)))
      (Equal.trans(Maybe<&2, Ed.Slot>, Raw(Ed.Bodies.set(t, i, Some{b}), U32.from_nat(j)), Raw(t, U32.from_nat(j)), None{},
        raw.other(U32.from_nat(j), U32.from_nat(i), t, b, Q.eq.sym(U32.from_nat(i), U32.from_nat(j), False{}, S.index.ne(i, j, n, small, lt, le))), e),
        free.set(rest, i, 1n+j, n, small, t, b, more, K.lt.succ(i, j, lt), others))

# the sum after the pieces xs
def Fold(xs: P.Fs(), +names: R.Names(), m: Ed.Measure) -> Ed.Measure:
  match xs:
    case Nil{}:
      m
    case Con{x, rest}:
      Fold(rest, names, Ed.Measure.join(m, Ed.Slot.measure(Ed.Slot.of(Some{S.Slot.body(x, names)}))))

def tree.sum(xs: P.Fs(), +i: Nat, +names: R.Names(), +t: Ed.Bodies.Tree(), +n: Nat, +small: P.Small(n), f: P.Fit(xs, i, n), +h: All(t), a: Free(xs, i, t)) ->
  {Sum(S.Tree(xs, i, names, t)) == Fold(xs, names, Sum(t)) : Ed.Measure}:
  match xs f a:
    case Nil{} _ _:
      {==}
    case Con{Rl.Fragment{+j, +w, +top, +ws}, +rest} Tuple{_, +more} Tuple{+e, +others}:
      +b = S.Slot.body(Rl.Fragment{j, w, top, ws}, names)
      %all.sum(U32.from_nat(i), b, t, h, e) : {Sum(S.Tree(rest, 1n+i, names, Ed.Bodies.set(t, i, Some{b}))) == Fold(rest, names, _) : Ed.Measure}
      tree.sum(rest, 1n+i, names, Ed.Bodies.set(t, i, Some{b}), n, small, more, all.set(U32.from_nat(i), b, t, h), free.set(rest, i, 1n+i, n, small, t, b, more, K.lt.next(i), others))

# The totals of a row
# -------------------

def Tops(xs: P.Fs(), +m: Nat) -> Nat:
  match xs:
    case Nil{}:
      m
    case Con{Rl.Fragment{_, _, k, _}, rest}:
      Tops(rest, Nat.max(m, Nat.max(k, 8n)))

# the number of words that link gives is the number that the tree counts
def link.len(ws: P.Ws(), +ps: Pl.Places, +ls: Lb.Labels, +r: List<&2, U32>) -> {List.length(&2, U32, Lk.Words.link(ws, ps, ls, r)) == Nat.add(List.length(&2, Cd.Word32, ws), List.length(&2, U32, r)) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, U32, Lk.Words.link(rest, ps, ls, r)), Nat.add(List.length(&2, Cd.Word32, rest), List.length(&2, U32, r)), link.len(rest, ps, ls, r))

def fold.is(xs: P.Fs(), +names: R.Names(), +ps: Pl.Places, +ls: Lb.Labels, +k: Nat, +m: Nat) ->
  {Fold(xs, names, Ed.Measure{k, m}) == Ed.Measure{Tops(xs, k), Nat.add(m, List.length(&2, U32, Lk.Bodies.link(S.Slots.of(xs, names), ps, ls)))} : Ed.Measure}:
  match xs:
    case Nil{}:
      join.eq(k, k, m, Nat.add(m, 0n), {==}, Equal.sym(Nat, Nat.add(m, 0n), m, K.add.zero(m)))
    case Con{Rl.Fragment{+i, +w, +top, +ws}, +rest}:
      +vs = Rl.Fragment.words(ws, names)
      +l = List.length(&2, Cd.Word32, vs)
      +more = Lk.Bodies.link(S.Slots.of(rest, names), ps, ls)
      +k1 = Nat.max(k, Nat.max(top, 8n))
      %Equal.sym(Ed.Measure, Fold(rest, names, Ed.Measure{k1, Nat.add(m, l)}), Ed.Measure{Tops(rest, k1), Nat.add(Nat.add(m, l), List.length(&2, U32, more))}, fold.is(rest, names, ps, ls, k1, Nat.add(m, l))) :
        {_ == Ed.Measure{Tops(rest, k1), Nat.add(m, List.length(&2, U32, Lk.Words.link(vs, ps, ls, more)))} : Ed.Measure}
      %Equal.sym(Nat, List.length(&2, U32, Lk.Words.link(vs, ps, ls, more)), Nat.add(l, List.length(&2, U32, more)), link.len(vs, ps, ls, more)) :
        {Ed.Measure{Tops(rest, k1), Nat.add(Nat.add(m, l), List.length(&2, U32, more))} == Ed.Measure{Tops(rest, k1), Nat.add(m, _)} : Ed.Measure}
      join.eq(Tops(rest, k1), Tops(rest, k1), Nat.add(Nat.add(m, l), List.length(&2, U32, more)), Nat.add(m, Nat.add(l, List.length(&2, U32, more))), {==}, K.add.assoc(m, l, List.length(&2, U32, more)))

# Frames
# ------

def tops.app(xs: P.Fs(), +ys: P.Fs(), +m: Nat) -> {Tops(K.app(Rl.Fragment, xs, ys), m) == Tops(ys, Tops(xs, m)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Rl.Fragment{_, _, +k, _}, +rest}:
      tops.app(rest, ys, Nat.max(m, Nat.max(k, 8n)))

def max.eight(+m: Nat, +e: {Nat.is_le(8n, m) == True{} : Bool}) -> {Nat.max(m, 8n) == m : Nat}:
  Mx.max.more(m, 8n, e)

# pieces after the first one have no frame
def Bare(xs: P.Fs()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Rl.Fragment{_, _, k, _}, rest}:
      K.P2({k == 0n : Nat}, Bare(rest))

def bare.tops(xs: P.Fs(), +m: Nat, +e: {Nat.is_le(8n, m) == True{} : Bool}, h: Bare(xs)) -> {Tops(xs, m) == m : Nat}:
  match xs h:
    case Nil{} _:
      {==}
    case Con{Rl.Fragment{_, _, +k, _}, +rest} Tuple{+q, +more}:
      %Equal.sym(Nat, k, 0n, q) : {Tops(rest, Nat.max(m, Nat.max(_, 8n))) == m : Nat}
      %Equal.sym(Nat, Nat.max(m, 8n), m, max.eight(m, e)) : {Tops(rest, _) == m : Nat}
      bare.tops(rest, m, e, more)

def empties.bare(n: Nat, +i: Nat) -> Bare(P.Empties(n, i)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      ({==}, empties.bare(p, 1n+i))

def First(xs: P.Fs(), k: Nat) -> Data:
  match xs:
    case Nil{}:
      {False{} == True{} : Bool}
    case Con{Rl.Fragment{_, _, j, _}, rest}:
      K.P2({j == k : Nat}, Bare(rest))

def first.bare(xs: P.Fs(), h: First(xs, 0n)) -> Bare(xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Rl.Fragment{_, _, _, _}, _}:
      h

def split.first(ws: P.Ws(), +rev: P.Ws(), +j: Nat, +w: Nat, +k: Nat, +pad: Nat, +u: Nat) -> First(P.Split(ws, rev, j, w, k, pad, u), k):
  match ws:
    case Nil{}:
      ({==}, empties.bare(u, 1n+j))
    case Con{Cd.Word32.fn{+f}, +rest}:
      ({==}, ({==}, first.bare(P.Split(rest, Nil{}, 1n+1n+j, 0n, 0n, pad, u), split.first(rest, Nil{}, 1n+1n+j, 0n, 0n, pad, u))))
    case Con{Cd.Word32.k{+x}, +rest}:
      split.first(rest, Con{Cd.Word32.k{x}, rev}, j, w, k, pad, u)
    case Con{Cd.Word32.label{+x}, +rest}:
      split.first(rest, Con{Cd.Word32.label{x}, rev}, j, w, k, pad, u)
    case Con{Cd.Word32.high{+x, +a}, +rest}:
      split.first(rest, Con{Cd.Word32.high{x, a}, rev}, j, w, k, pad, u)

def first.tops(xs: P.Fs(), +k: Nat, +m: Nat, +e: {Nat.is_le(8n, m) == True{} : Bool}, h: First(xs, k)) -> {Tops(xs, m) == Nat.max(k, m) : Nat}:
  match xs h:
    case Nil{} g:
      K.ff({m == Nat.max(k, m) : Nat}, g)
    case Con{Rl.Fragment{_, _, +j, _}, +rest} Tuple{+q, +more}:
      +a = Nat.max(k, m)
      +ea = K.le.trans(8n, m, a, e, Mx.max.r(k, m))
      %Equal.sym(Nat, j, k, q) : {Tops(rest, Nat.max(m, Nat.max(_, 8n))) == a : Nat}
      %Equal.sym(Nat, Nat.max(m, Nat.max(k, 8n)), Nat.max(Nat.max(m, k), 8n), Mx.max.assoc(m, k, 8n)) : {Tops(rest, _) == a : Nat}
      %max.comm(k, m) : {Tops(rest, Nat.max(_, 8n)) == a : Nat}
      %Equal.sym(Nat, Nat.max(a, 8n), a, max.eight(a, ea)) : {Tops(rest, _) == a : Nat}
      bare.tops(rest, a, ea, more)

# LAW: the largest frame of the slots is that of the functions
def tops.same(cs: R.Cells(), +m: Nat, +e: {Nat.is_le(8n, m) == True{} : Bool}) -> {Tops(R.Frags(cs), m) == Lk.Bodies.top(Sa.Funs(cs), m) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{Rl.Cell{+j, +w, +p, Some{Cd.Body{+f, +k, +n, +ws}}}, +rest}:
      +xs = R.Frags.cell(Rl.Cell{j, w, p, Some{Cd.Body{f, k, n, ws}}})
      %Equal.sym(Nat, Tops(K.app(Rl.Fragment, xs, R.Frags(rest)), m), Tops(R.Frags(rest), Tops(xs, m)), tops.app(xs, R.Frags(rest), m)) : {_ == Lk.Bodies.top(Sa.Funs(rest), Nat.max(k, m)) : Nat}
      %Equal.sym(Nat, Tops(xs, m), Nat.max(k, m), first.tops(xs, k, m, e, split.first(ws, Nil{}, j, w, k, Nat.sub(w, U32.to_nat(n)), Nat.sub(p, Rl.Pieces.count(ws, 1n))))) :
        {Tops(R.Frags(rest), _) == Lk.Bodies.top(Sa.Funs(rest), Nat.max(k, m)) : Nat}
      tops.same(rest, Nat.max(k, m), K.le.trans(8n, m, Nat.max(k, m), e, Mx.max.r(k, m)))
    case Con{Rl.Cell{+j, +w, +p, None{}}, +rest}:
      +xs = R.Frags.cell(Rl.Cell{j, w, p, None{}})
      %Equal.sym(Nat, Tops(K.app(Rl.Fragment, xs, R.Frags(rest)), m), Tops(R.Frags(rest), Tops(xs, m)), tops.app(xs, R.Frags(rest), m)) : {_ == Lk.Bodies.top(Sa.Funs(rest), m) : Nat}
      %Equal.sym(Nat, Tops(xs, m), m, bare.tops(xs, m, e, ({==}, empties.bare(Nat.sub(p, 1n), 1n+j)))) : {Tops(R.Frags(rest), _) == Lk.Bodies.top(Sa.Funs(rest), m) : Nat}
      tops.same(rest, m, e)
