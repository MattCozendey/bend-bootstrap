# lanes: what one lane writes is nothing for the others
# =====================================================
#
# A lane writes only in some places ls: its spans (S.Space.spans), or more, when it gets more memory at its end. When these are
# apart from the cells that another lane holds and from the shown ones, all words of that lane hold what they held.
#
# What a lane did to the memory is the list of its writes, S.Wrote.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ./lanes_state.bend as S
import ./lanes_holds.bend as H

# Writes
# ------

# each of the places ps is apart from each one of ls
def Apart(ps: H.Spots(), +ls: H.Spots()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Hp.Spots.apart(ls, a, n), Apart(rest, ls))

def in.apart(ls: H.Spots(), +a: Nat, +b: Nat, +n: Nat, h: Hp.Spots.apart(ls, b, n), g: S.In(ls, a, 1n)) -> Gc.Alt(Gc.Le(Nat.add(n, b), a), Gc.Le(1n+a, b)):
  match ls h g:
    case Nil{} _ e:
      match e:
    case Con{Gc.Spot{+x, +k}, _} Tuple{Inl{+c}, _} Inl{Tuple{+l, _}}:
      Inl{K.le.trans(Nat.add(n, b), x, a, c, l)}
    case Con{Gc.Spot{+x, +k}, _} Tuple{Inr{+c}, _} Inl{Tuple{_, +r}}:
      Inr{K.le.trans(1n+a, Nat.add(k, x), b, r, c)}
    case Con{Gc.Spot{+x, +k}, rest} Tuple{_, h1} Inr{g1}:
      in.apart(rest, a, b, n, h1, g1)

def set.same(+m: H.Mem(), +a: Nat, +w: Nt.Wd, +b: Nat, +n: Nat, h: Gc.Alt(Gc.Le(Nat.add(n, b), a), Gc.Le(1n+a, b))) -> {Hp.Mem.words(n, Nt.Wds.set(m, a, w), b) == Hp.Mem.words(n, m, b) : List<&2, Nt.Wd>}:
  match h:
    case Inl{+c}:
      M.words.low(n, m, a, w, b, c)
    case Inr{+c}:
      M.words.high(n, m, a, w, b, c)

# LAW: writes in ls do not change a word that is apart from ls
def puts.same(vs: List<&2, S.Put>, +m: H.Mem(), +ls: H.Spots(), +b: Nat, +n: Nat, +h: Hp.Spots.apart(ls, b, n), g: S.Puts.in(vs, ls)) -> {Hp.Mem.words(n, S.Puts.on(vs, m), b) == Hp.Mem.words(n, m, b) : List<&2, Nt.Wd>}:
  match vs g:
    case Nil{} _:
      {==}
    case Con{S.Put{+a, +w}, +rest} Tuple{p, t}:
      Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, S.Puts.on(rest, Nt.Wds.set(m, a, w)), b), Hp.Mem.words(n, Nt.Wds.set(m, a, w), b), Hp.Mem.words(n, m, b),
        puts.same(rest, Nt.Wds.set(m, a, w), ls, b, n, h, t), set.same(m, a, w, b, n, in.apart(ls, a, b, n, h, p)))

def puts.spots(ps: H.Spots(), +vs: List<&2, S.Put>, +m: H.Mem(), +ls: H.Spots(), h: Apart(ps, ls), +g: S.Puts.in(vs, ls)) -> Hp.Spots.same(ps, m, S.Puts.on(vs, m)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+b, +n}, rest} Tuple{+a, t}:
      (puts.same(vs, m, ls, b, n, a, g), puts.spots(rest, vs, m, ls, t, g))

# one list of writes after another
def puts.app(vs: List<&2, S.Put>, +us: List<&2, S.Put>, +m: H.Mem()) -> {S.Puts.on(List.append(&2, S.Put, vs, us), m) == S.Puts.on(us, S.Puts.on(vs, m)) : H.Mem()}:
  match vs:
    case Nil{}:
      {==}
    case Con{S.Put{+a, +w}, rest}:
      puts.app(rest, us, Nt.Wds.set(m, a, w))

def puts.in.app(vs: List<&2, S.Put>, +us: List<&2, S.Put>, +ls: H.Spots(), h: S.Puts.in(vs, ls), g: S.Puts.in(us, ls)) -> S.Puts.in(List.append(&2, S.Put, vs, us), ls):
  match vs h:
    case Nil{} _:
      g
    case Con{S.Put{_, _}, rest} Tuple{a, t}:
      (a, puts.in.app(rest, us, ls, t, g))

def wrote.refl(+m: H.Mem(), +ls: H.Spots()) -> S.Wrote(m, m, ls):
  (Nil{}, ({==}, Unit{}))

def wrote.one(+m: H.Mem(), +a: Nat, +w: Nt.Wd, +ls: H.Spots(), h: S.In(ls, a, 1n)) -> S.Wrote(m, Nt.Wds.set(m, a, w), ls):
  ([S.Put{a, w}], ({==}, (h, Unit{})))

def wrote.trans(+m: H.Mem(), +k: H.Mem(), +o: H.Mem(), +ls: H.Spots(), h: S.Wrote(m, k, ls), g: S.Wrote(k, o, ls)) -> S.Wrote(m, o, ls):
  (+vs, (+e, a)) = h
  (+us, (+f, b)) = g
  (List.append(&2, S.Put, vs, us), (Equal.trans(H.Mem(), o, S.Puts.on(us, k), S.Puts.on(List.append(&2, S.Put, vs, us), m), f,
    (%Equal.sym(H.Mem(), k, S.Puts.on(vs, m), e) : {S.Puts.on(us, _) == S.Puts.on(List.append(&2, S.Put, vs, us), m) : H.Mem()}; Equal.sym(H.Mem(), S.Puts.on(List.append(&2, S.Put, vs, us), m), S.Puts.on(us, S.Puts.on(vs, m)), puts.app(vs, us, m)))),
    puts.in.app(vs, us, ls, a, b)))

# Cells in a span
# ---------------

# each of ps lies between lo and hi
def Within(ps: H.Spots(), +lo: Nat, +hi: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Gc.And(Gc.Le(lo, a), Gc.Le(Nat.add(n, a), hi)), Within(rest, lo, hi))

def within.up(ps: H.Spots(), +lo: Nat, +mid: Nat, +hi: Nat, +le: Gc.Le(mid, hi), h: Within(ps, lo, mid)) -> Within(ps, lo, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{Tuple{l, r}, t}:
      ((l, K.le.trans(Nat.add(n, a), mid, hi, r, le)), within.up(rest, lo, mid, hi, le, t))

def fit.le(ps: H.Spots(), +lo: Nat, +hi: Nat, h: Gc.Spots.fit(ps, lo, hi)) -> Gc.Le(lo, hi):
  match ps h:
    case Nil{} e:
      e
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{_, Tuple{+r, t}}:
      K.le.trans(lo, a, hi, fit.le(rest, lo, a, t), K.le.trans(a, Nat.add(n, a), hi, K.le.right(n, a), r))

def fit.within(ps: H.Spots(), +lo: Nat, +hi: Nat, h: Gc.Spots.fit(ps, lo, hi)) -> Within(ps, lo, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{_, Tuple{+r, +t}}:
      ((fit.le(rest, lo, a, t), r), within.up(rest, lo, a, hi, K.le.trans(a, Nat.add(n, a), hi, K.le.right(n, a), r), fit.within(rest, lo, a, t)))

def aged.le(ps: H.Spots(), +lo: Nat, +hi: Nat, +b: Nat, h: Gc.Spots.aged(ps, lo, hi, b)) -> Gc.Le(lo, hi):
  match ps h:
    case Nil{} Tuple{_, e}:
      e
    case Con{Gc.Spot{+a, 0n}, +rest} Tuple{_, Tuple{r, t}}:
      K.le.trans(lo, a, hi, fit.le(rest, lo, a, t), r)
    case Con{Gc.Spot{+a, 1n+(+n)}, +rest} Tuple{+r, t}:
      K.le.trans(lo, a, hi, aged.le(rest, lo, a, b, t), K.le.trans(a, Nat.add(1n+n, a), hi, K.le.right(1n+n, a), r))

def aged.within(ps: H.Spots(), +lo: Nat, +hi: Nat, +b: Nat, h: Gc.Spots.aged(ps, lo, hi, b)) -> Within(ps, lo, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, 0n}, +rest} Tuple{_, Tuple{+r, +t}}:
      ((fit.le(rest, lo, a, t), r), within.up(rest, lo, a, hi, r, fit.within(rest, lo, a, t)))
    case Con{Gc.Spot{+a, 1n+(+n)}, +rest} Tuple{+r, +t}:
      ((aged.le(rest, lo, a, b, t), r), within.up(rest, lo, a, hi, K.le.trans(a, Nat.add(1n+n, a), hi, K.le.right(1n+n, a), r), aged.within(rest, lo, a, b, t)))

# where the lane may write new cells ends; and the memory for its old space
def Space.near(+y: Rt.Layout, s: S.Space) -> Nat:
  match s:
    case S.Space{_, lim, _, _, _, _}:
      Nat.add(Rt.Layout.spare(y), lim)

def Space.start(s: S.Space) -> Nat:
  match s:
    case S.Space{start, _, _, _, _, _}:
      start

def Space.old(s: S.Space) -> Nat:
  match s:
    case S.Space{_, _, _, old, _, _}:
      old

def Space.end(s: S.Space) -> Nat:
  match s:
    case S.Space{_, _, _, _, r, _}:
      Gc.Regs.end(r)

def Lay.new(y: S.Lay) -> H.Spots():
  match y:
    case S.Lay{new, _}:
      new

def Lay.old(y: S.Lay) -> H.Spots():
  match y:
    case S.Lay{_, old}:
      old

# LAW: the cells of the nursery and of the old space of a lane are where S.Space.spans says
def inside(+y: Rt.Layout, s: S.Space, h: S.Space.fit(y, s)) ->
  Gc.And(Within(Lay.new(S.Space.lay(s)), Space.start(s), Space.near(y, s)), Within(Lay.old(S.Space.lay(s)), Space.old(s), Space.end(s))):
  match s h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, +full, +end, +next}, S.Lay{+new, +olds}} Tuple{_, Inl{Tuple{_, Tuple{fit, Tuple{+near, Tuple{Tuple{_, Tuple{_, aged}}, +far}}}}}}:
      (within.up(new, start, hp, Nat.add(Rt.Layout.spare(y), lim), near, fit.within(new, start, hp, fit)), within.up(olds, old, top, end, far, aged.within(olds, old, top, Gc.Wd.place(from), aged)))
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, +full, +end, +next}, S.Lay{+new, +olds}} Tuple{_, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{+e, Tuple{Tuple{_, Tuple{_, aged}}, Tuple{+near, Tuple{+far, _}}}}}}}}}:
      ((%Equal.sym(H.Spots(), new, Nil{}, e) : Within(_, start, Nat.add(Rt.Layout.spare(y), lim)); Unit{}),
        within.up(olds, old, hp, end, K.le.trans(hp, Nat.add(Rt.Layout.spare(y), l), end, near, far), aged.within(olds, old, hp, Gc.Wd.place(from), aged)))

# Apart
# -----

def one.within(+lo: Nat, +hi: Nat, +k: Nat, +a: Nat, +n: Nat, ls: H.Spots(), +l: Gc.Le(lo, a), +r: Gc.Le(Nat.add(n, a), hi), +le: Gc.Le(hi, Nat.add(k, lo)), h: Hp.Spots.apart(ls, lo, k)) -> Hp.Spots.apart(ls, a, n):
  match ls h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+x, +j}, rest} Tuple{Inl{+c}, t}:
      (Inl{K.le.trans(Nat.add(n, a), hi, x, r, K.le.trans(hi, Nat.add(k, lo), x, le, c))}, one.within(lo, hi, k, a, n, rest, l, r, le, t))
    case Con{Gc.Spot{+x, +j}, rest} Tuple{Inr{+c}, t}:
      (Inr{K.le.trans(Nat.add(j, x), lo, a, c, l)}, one.within(lo, hi, k, a, n, rest, l, r, le, t))

# what lies in a place that is apart is apart
def apart.within(ps: H.Spots(), +lo: Nat, +hi: Nat, +k: Nat, +ls: H.Spots(), +le: Gc.Le(hi, Nat.add(k, lo)), +h: Hp.Spots.apart(ls, lo, k), g: Within(ps, lo, hi)) -> Apart(ps, ls):
  match ps g:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{Tuple{+l, +r}, t}:
      (one.within(lo, hi, k, a, n, ls, l, r, le, h), apart.within(rest, lo, hi, k, ls, le, h, t))

def or.case(a: Bool, -b: Bool, h: {Bool.or(a, b) == True{} : Bool}) -> Gc.Alt({a == True{} : Bool}, {b == True{} : Bool}):
  match a:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{h}

def spot.apart(+a: Nat, +n: Nat, +x: Nat, +k: Nat, h: Gc.Alt(Gc.Le(Nat.add(a, n), x), Gc.Le(Nat.add(x, k), a))) -> Gc.Alt(Gc.Le(Nat.add(n, a), x), Gc.Le(Nat.add(k, x), a)):
  match h:
    case Inl{e}:
      Inl{(%K.add.comm(a, n) : Gc.Le(_, x); e)}
    case Inr{e}:
      Inr{(%K.add.comm(x, k) : Gc.Le(_, a); e)}

def miss.apart(ls: H.Spots(), +a: Nat, +n: Nat, +h: S.Yes(S.Spots.miss(ls, Gc.Spot{a, n}))) -> Hp.Spots.apart(ls, a, n):
  match ls:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+x, +k}, +rest}:
      +b = S.Spot.is_apart(Gc.Spot{a, n}, Gc.Spot{x, k})
      (spot.apart(a, n, x, k, or.case(Nat.is_le(Nat.add(a, n), x), Nat.is_le(Nat.add(x, k), a), K.and.l(b, S.Spots.miss(rest, Gc.Spot{a, n}), h))),
        miss.apart(rest, a, n, K.and.r(b, S.Spots.miss(rest, Gc.Spot{a, n}), h)))

def app(xs: H.Spots(), ys: H.Spots()) -> H.Spots():
  List.append(&2, Gc.Spot, xs, ys)

def apart.app(xs: H.Spots(), +ys: H.Spots(), +a: Nat, +n: Nat, h: Hp.Spots.apart(app(xs, ys), a, n)) -> Gc.And(Hp.Spots.apart(xs, a, n), Hp.Spots.apart(ys, a, n)):
  match xs h:
    case Nil{} g:
      (Unit{}, g)
    case Con{Gc.Spot{+x, +k}, rest} Tuple{c, t}:
      +r = apart.app(rest, ys, a, n, t)
      ((c, L.fst(Hp.Spots.apart(rest, a, n), Hp.Spots.apart(ys, a, n), r)), L.snd(Hp.Spots.apart(rest, a, n), Hp.Spots.apart(ys, a, n), r))

# the places of a list that has no two that overlap
def are.app(xs: H.Spots(), +ys: H.Spots(), +h: S.Yes(S.Spots.are_apart(app(xs, ys)))) -> Gc.And(S.Yes(S.Spots.are_apart(ys)), Apart(xs, ys)):
  match xs:
    case Nil{}:
      (h, Unit{})
    case Con{Gc.Spot{+a, +n}, +rest}:
      +m = S.Spots.miss(app(rest, ys), Gc.Spot{a, n})
      +r = are.app(rest, ys, K.and.r(m, S.Spots.are_apart(app(rest, ys)), h))
      (L.fst(S.Yes(S.Spots.are_apart(ys)), Apart(rest, ys), r), (L.snd(Hp.Spots.apart(rest, a, n), Hp.Spots.apart(ys, a, n), apart.app(rest, ys, a, n, miss.apart(app(rest, ys), a, n, K.and.l(m, S.Spots.are_apart(app(rest, ys)), h)))), L.snd(S.Yes(S.Spots.are_apart(ys)), Apart(rest, ys), r)))

def apart.right(ps: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), h: Apart(ps, app(xs, ys))) -> Gc.And(Apart(ps, xs), Apart(ps, ys)):
  match ps h:
    case Nil{} _:
      (Unit{}, Unit{})
    case Con{Gc.Spot{+a, +n}, rest} Tuple{c, t}:
      +r = apart.app(xs, ys, a, n, c)
      +q = apart.right(rest, xs, ys, t)
      ((L.fst(Hp.Spots.apart(xs, a, n), Hp.Spots.apart(ys, a, n), r), L.fst(Apart(rest, xs), Apart(rest, ys), q)), (L.snd(Hp.Spots.apart(xs, a, n), Hp.Spots.apart(ys, a, n), r), L.snd(Apart(rest, xs), Apart(rest, ys), q)))

def swap(-A: Data, -B: Data, h: Gc.Alt(A, B)) -> Gc.Alt(B, A):
  match h:
    case Inl{a}:
      Inr{a}
    case Inr{b}:
      Inl{b}

def apart.head(ps: H.Spots(), +a: Nat, +n: Nat, +ls: H.Spots(), h: Apart(ps, Con{Gc.Spot{a, n}, ls})) -> Gc.And(Hp.Spots.apart(ps, a, n), Apart(ps, ls)):
  match ps h:
    case Nil{} _:
      (Unit{}, Unit{})
    case Con{Gc.Spot{+b, +k}, rest} Tuple{Tuple{c, d}, t}:
      +r = apart.head(rest, a, n, ls, t)
      ((swap(Gc.Le(Nat.add(k, b), a), Gc.Le(Nat.add(n, a), b), c), L.fst(Hp.Spots.apart(rest, a, n), Apart(rest, ls), r)), (d, L.snd(Hp.Spots.apart(rest, a, n), Apart(rest, ls), r)))

def apart.sym(+ps: H.Spots(), ls: H.Spots(), h: Apart(ps, ls)) -> Apart(ls, ps):
  match ls:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      +r = apart.head(ps, a, n, rest, h)
      (L.fst(Hp.Spots.apart(ps, a, n), Apart(ps, rest), r), apart.sym(ps, rest, L.snd(Hp.Spots.apart(ps, a, n), Apart(ps, rest), r)))

# Two lanes
# ---------

def Of(+ss: List<&2, S.Lane>, +l: Nat, +s: S.Space) -> Data:
  {S.Spaces.of(ss, l) == Some{s} : Maybe<&2, S.Space>}

def Next(+ss: List<&2, S.Lane>, +l: Nat, +s0: S.Space, +s: S.Space, b: Bool) -> Data:
  {Bool.pick(Maybe<&2, S.Space>, b, Some{s0}, S.Spaces.of(ss, l)) == Some{s} : Maybe<&2, S.Space>}

def spans.pick(b: Bool, +rest: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s0: S.Space, +s: S.Space, +ps: H.Spots(), e: Next(rest, l, s0, s, b), a: Apart(ps, S.Space.spans(y, s0)), ih: Of(rest, l, s) -> Apart(ps, S.Space.spans(y, s))) ->
  Apart(ps, S.Space.spans(y, s)):
  match b:
    case True{}:
      %K.some.inj(S.Space, s0, s, e) : Apart(ps, S.Space.spans(y, _))
      a
    case False{}:
      ih(e)

# the spans of one of the lanes ss
def spans.of(ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s: S.Space, +ps: H.Spots(), e: Of(ss, l, s), h: Apart(ps, S.Spaces.spans(ss, y))) -> Apart(ps, S.Space.spans(y, s)):
  match ss:
    case Nil{}:
      K.none.some(S.Space, Apart(ps, S.Space.spans(y, s)), s, e)
    case Con{S.Lane{+k, +s0}, +rest}:
      +r = apart.right(ps, S.Space.spans(y, s0), S.Spaces.spans(rest, y), h)
      spans.pick(Nat.is_eq(k, l), rest, y, l, s0, s, ps, e, L.fst(Apart(ps, S.Space.spans(y, s0)), Apart(ps, S.Spaces.spans(rest, y)), r), e0 => spans.of(rest, y, l, s, ps, e0, L.snd(Apart(ps, S.Space.spans(y, s0)), Apart(ps, S.Spaces.spans(rest, y)), r)))

def Other(+y: Rt.Layout, +sl: S.Space, +sh: S.Space) -> Data:
  Apart(S.Space.spans(y, sh), S.Space.spans(y, sl))

def both.no(b: Bool, c: Bool, +k: Nat, +l: Nat, +h: Nat, ne: {Nat.is_eq(l, h) == False{} : Bool}, eb: {Nat.is_eq(k, l) == b : Bool}, ec: {Nat.is_eq(k, h) == c : Bool}) -> {Bool.and(b, c) == False{} : Bool}:
  match b c:
    case True{} True{}:
      %ec : {_ == False{} : Bool}
      %Equal.sym(Nat, k, l, K.eq.nat(k, l, eb)) : {Nat.is_eq(_, h) == False{} : Bool}
      ne
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def two.pick(b: Bool, c: Bool, +rest: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +h: Nat, +s0: S.Space, +sl: S.Space, +sh: S.Space, no: {Bool.and(b, c) == False{} : Bool}, el: Next(rest, l, s0, sl, b), eh: Next(rest, h, s0, sh, c),
  a: Apart(S.Space.spans(y, s0), S.Spaces.spans(rest, y)), ih: Of(rest, l, sl) -> Of(rest, h, sh) -> Other(y, sl, sh)) -> Other(y, sl, sh):
  match b c:
    case True{} True{}:
      K.ff(Other(y, sl, sh), Equal.sym(Bool, True{}, False{}, no))
    case True{} False{}:
      apart.sym(S.Space.spans(y, sl), S.Space.spans(y, sh), spans.of(rest, y, h, sh, S.Space.spans(y, sl), eh, (%K.some.inj(S.Space, s0, sl, el) : Apart(S.Space.spans(y, _), S.Spaces.spans(rest, y)); a)))
    case False{} True{}:
      spans.of(rest, y, l, sl, S.Space.spans(y, sh), el, (%K.some.inj(S.Space, s0, sh, eh) : Apart(S.Space.spans(y, _), S.Spaces.spans(rest, y)); a))
    case False{} False{}:
      ih(el, eh)

# the spans of two lanes do not overlap
def two(ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +h: Nat, +sl: S.Space, +sh: S.Space, +ne: {Nat.is_eq(l, h) == False{} : Bool}, el: Of(ss, l, sl), eh: Of(ss, h, sh), are: S.Yes(S.Spots.are_apart(S.Spaces.spans(ss, y)))) -> Other(y, sl, sh):
  match ss:
    case Nil{}:
      K.none.some(S.Space, Other(y, sl, sh), sl, el)
    case Con{S.Lane{+k, +s0}, +rest}:
      +r = are.app(S.Space.spans(y, s0), S.Spaces.spans(rest, y), are)
      two.pick(Nat.is_eq(k, l), Nat.is_eq(k, h), rest, y, l, h, s0, sl, sh, both.no(Nat.is_eq(k, l), Nat.is_eq(k, h), k, l, h, ne, {==}, {==}), el, eh, L.snd(S.Yes(S.Spots.are_apart(S.Spaces.spans(rest, y))), Apart(S.Space.spans(y, s0), S.Spaces.spans(rest, y)), r), e => f => two(rest, y, l, h, sl, sh, ne, e, f, L.fst(S.Yes(S.Spots.are_apart(S.Spaces.spans(rest, y))), Apart(S.Space.spans(y, s0), S.Spaces.spans(rest, y)), r)))

# what S.Cells.fine says of the places
def places(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) ->
  Gc.And(S.Yes(S.Spots.are_apart(app(shown, app(notes, S.Spaces.spans(ss, y))))), Hp.Spots.apart(app(shown, app(notes, S.Spaces.spans(ss, y))), 0n, 4n)):
  (_, (_, +are)) = fine
  +ls = app(shown, app(notes, S.Spaces.spans(ss, y)))
  (K.and.r(S.Spots.miss(ls, S.Low.words()), S.Spots.are_apart(ls), are), miss.apart(ls, 0n, 4n, K.and.l(S.Spots.miss(ls, S.Low.words()), S.Spots.are_apart(ls), are)))

def places.are(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> S.Yes(S.Spots.are_apart(app(shown, app(notes, S.Spaces.spans(ss, y))))):
  L.fst(S.Yes(S.Spots.are_apart(app(shown, app(notes, S.Spaces.spans(ss, y))))), Hp.Spots.apart(app(shown, app(notes, S.Spaces.spans(ss, y))), 0n, 4n), places(y, m, shown, notes, ss, fine))

def places.low(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> Hp.Spots.apart(app(shown, app(notes, S.Spaces.spans(ss, y))), 0n, 4n):
  L.snd(S.Yes(S.Spots.are_apart(app(shown, app(notes, S.Spaces.spans(ss, y))))), Hp.Spots.apart(app(shown, app(notes, S.Spaces.spans(ss, y))), 0n, 4n), places(y, m, shown, notes, ss, fine))

# LAW: each word of the memory has one lane that may write it. The spans of the lane l are apart from what is shown, from the notes, and from the
# spans of any other lane h
def alone(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +h: Nat, +sl: S.Space, +sh: S.Space, ne: {Nat.is_eq(l, h) == False{} : Bool}, +el: Of(ss, l, sl), eh: Of(ss, h, sh),
  fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> Gc.And(Apart(shown, S.Space.spans(y, sl)), Gc.And(Apart(notes, S.Space.spans(y, sl)), Other(y, sl, sh))):
  +are = places.are(y, m, shown, notes, ss, fine)
  +all = S.Spaces.spans(ss, y)
  +r = are.app(shown, app(notes, all), are)
  +q = are.app(notes, all, L.fst(S.Yes(S.Spots.are_apart(app(notes, all))), Apart(shown, app(notes, all)), r))
  (spans.of(ss, y, l, sl, shown, el, L.snd(Apart(shown, notes), Apart(shown, all), apart.right(shown, notes, all, L.snd(S.Yes(S.Spots.are_apart(app(notes, all))), Apart(shown, app(notes, all)), r)))),
    (spans.of(ss, y, l, sl, notes, el, L.snd(S.Yes(S.Spots.are_apart(all)), Apart(notes, all), q)), two(ss, y, l, h, sl, sh, ne, el, eh, L.fst(S.Yes(S.Spots.are_apart(all)), Apart(notes, all), q))))

# What the others keep
# --------------------

def end.up.of(+a: Nat, +b: Nat, h: Gc.Alt(Gc.Le(a, b), Gc.Le(1n+b, a))) -> Gc.Le(b, Nat.add(Nat.sub(b, a), a)):
  match h:
    case Inl{+e}:
      %K.add.comm(a, Nat.sub(b, a)) : Gc.Le(b, _)
      %Equal.sym(Nat, Nat.add(a, Nat.sub(b, a)), b, K.le.sub(a, b, e)) : Gc.Le(b, _)
      K.le.refl(b)
    case Inr{e}:
      K.le.trans(b, a, Nat.add(Nat.sub(b, a), a), K.le.trans(b, 1n+b, a, K.le.succ(b, b, K.le.refl(b)), e), K.le.right(Nat.sub(b, a), a))

def end.up(+a: Nat, +b: Nat) -> Gc.Le(b, Nat.add(Nat.sub(b, a), a)):
  end.up.of(a, b, M.le.or(a, b))

def spans.new(+y: Rt.Layout, s: S.Space, +ls: H.Spots(), h: Apart(S.Space.spans(y, s), ls)) -> Hp.Spots.apart(ls, Space.start(s), Nat.sub(Space.near(y, s), Space.start(s))):
  match s h:
    case S.Space{_, _, _, _, _, _} Tuple{_, Tuple{a, _}}:
      a

def spans.old(+y: Rt.Layout, s: S.Space, +ls: H.Spots(), h: Apart(S.Space.spans(y, s), ls)) -> Hp.Spots.apart(ls, Space.old(s), Nat.sub(Space.end(s), Space.old(s))):
  match s h:
    case S.Space{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

# the cells of a lane whose spans are apart from ls
def spans.cells(+y: Rt.Layout, +s: S.Space, +ls: H.Spots(), fit: S.Space.fit(y, s), +h: Apart(S.Space.spans(y, s), ls)) -> Gc.And(Apart(Lay.new(S.Space.lay(s)), ls), Apart(Lay.old(S.Space.lay(s)), ls)):
  +r = inside(y, s, fit)
  (apart.within(Lay.new(S.Space.lay(s)), Space.start(s), Space.near(y, s), Nat.sub(Space.near(y, s), Space.start(s)), ls, end.up(Space.start(s), Space.near(y, s)), spans.new(y, s, ls, h), L.fst(Within(Lay.new(S.Space.lay(s)), Space.start(s), Space.near(y, s)), Within(Lay.old(S.Space.lay(s)), Space.old(s), Space.end(s)), r)),
    apart.within(Lay.old(S.Space.lay(s)), Space.old(s), Space.end(s), Nat.sub(Space.end(s), Space.old(s)), ls, end.up(Space.old(s), Space.end(s)), spans.old(y, s, ls, h), L.snd(Within(Lay.new(S.Space.lay(s)), Space.start(s), Space.near(y, s)), Within(Lay.old(S.Space.lay(s)), Space.old(s), Space.end(s)), r)))

def keeps.of(+m: H.Mem(), y: S.Lay, +shown: H.Spots(), +shown2: H.Spots(), +ls: H.Spots(), a: Gc.And(Apart(Lay.new(y), ls), Apart(Lay.old(y), ls)), b: Apart(shown, ls), low: Hp.Spots.apart(ls, Rt.Bottom.frame(), 2n), more: Hp.Spots.more(shown, shown2),
  +vs: List<&2, S.Put>, +g: S.Puts.in(vs, ls)) -> H.Keeps(m, y, shown, S.Puts.on(vs, m), y, shown2):
  match y a:
    case S.Lay{+new, +old} Tuple{an, ao}:
      ((puts.spots(new, vs, m, ls, an, g), (puts.spots(old, vs, m, ls, ao, g), (Kp.more.refl(new), (Kp.more.refl(old), puts.same(vs, m, ls, Rt.Bottom.frame(), 2n, low, g))))), (puts.spots(shown, vs, m, ls, b, g), more))

# LAW: a lane writes in the places ls, which are apart from the spans of the lane with the memory s, from what is shown and from the bottom frame, and shows more. Then
# each word of that lane, and each shown one, holds what it held: lanes_holds.bend, keep and keep.plain
def others(+y: Rt.Layout, +s: S.Space, +m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +shown2: H.Spots(), +ls: H.Spots(), fit: S.Space.fit(y, s), a: Apart(S.Space.spans(y, s), ls), b: Apart(shown, ls), low: Hp.Spots.apart(ls, Rt.Bottom.frame(), 2n),
  more: Hp.Spots.more(shown, shown2), w: S.Wrote(m, k, ls)) -> H.Keeps(m, S.Space.lay(s), shown, k, S.Space.lay(s), shown2):
  (+vs, (e, g)) = w
  %Equal.sym(H.Mem(), k, S.Puts.on(vs, m), e) : H.Keeps(m, S.Space.lay(s), shown, _, S.Space.lay(s), shown2)
  keeps.of(m, S.Space.lay(s), shown, shown2, ls, spans.cells(y, s, ls, fit, a), b, low, more, vs, g)

# LAW: what the lane l writes in its spans changes nothing that the lane h holds, also when l shows its own cells y1 in the same dispatch
def others.lane(+y: Rt.Layout, +m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +h: Nat, +sl: S.Space, +sh: S.Space, +y1: S.Lay, ne: {Nat.is_eq(l, h) == False{} : Bool}, +el: Of(ss, l, sl), eh: Of(ss, h, sh),
  +fit: S.Space.fit(y, sh), +low: Hp.Spots.apart(S.Space.spans(y, sl), Rt.Bottom.frame(), 2n), fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +w: S.Wrote(m, k, S.Space.spans(y, sl))) ->
  Gc.And(H.Keeps(m, S.Space.lay(sh), shown, k, S.Space.lay(sh), shown), H.Keeps(m, S.Space.lay(sh), shown, k, S.Space.lay(sh), H.Show.of(y1, shown))):
  +sp = S.Space.spans(y, sl)
  +r = alone(y, m, shown, notes, ss, l, h, sl, sh, ne, el, eh, fine)
  +a = L.fst(Apart(shown, sp), Gc.And(Apart(notes, sp), Other(y, sl, sh)), r)
  +b = L.snd(Apart(notes, sp), Other(y, sl, sh), L.snd(Apart(shown, sp), Gc.And(Apart(notes, sp), Other(y, sl, sh)), r))
  (others(y, sh, m, k, shown, shown, sp, fit, b, a, low, Kp.more.refl(shown), w), others(y, sh, m, k, shown, H.Show.of(y1, shown), sp, fit, b, a, low, H.show.more(y1, shown), w))
