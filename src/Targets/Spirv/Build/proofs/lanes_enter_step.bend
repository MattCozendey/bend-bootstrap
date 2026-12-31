# What a lane that takes an offer does to the cells
# =================================================
#
# Cells.step of ./lanes_rest.bend, for the two cases of ./lanes_enter_join.bend. The first work in an epoch takes the piece of the lane out of the notes, and the lane has a space there. A later work gives it another space at the same
# places. Nothing new is shown, and all writes are in the places of the lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_show.bend as Shw
import ./lanes_clean.bend as Cl
import ./lanes_rest.bend as Re
import ./lanes_enter_again.bend as Ea
import ./lanes_enter_first.bend as Ef

def Lanes() -> Data:
  List<&2, S.Lane>

# One lane of the order
# ---------------------

def Order(+y: Rt.Layout, s: S.Space) -> Data:
  match s:
    case S.Space{+start, +lim, +base, +old, _, _}:
      Gc.And(Gc.Le(base, start), Gc.Le(Nat.add(Rt.Layout.spare(y), lim), old))

def order.in(+y: Rt.Layout, +k: Nat, s: S.Space, +rest: Lanes(), o: Order(y, s), r: N.Spaces.order(rest, y)) -> N.Spaces.order(Con{S.Lane{k, s}, rest}, y):
  match s:
    case S.Space{_, _, _, _, _, _}:
      (o, r)

def order.out(+y: Rt.Layout, +k: Nat, s: S.Space, +rest: Lanes(), h: N.Spaces.order(Con{S.Lane{k, s}, rest}, y)) -> Gc.And(Order(y, s), N.Spaces.order(rest, y)):
  match s:
    case S.Space{_, _, _, _, _, _}:
      h

# A space more
# ------------

def put.less.if(q: Bool, +k: Nat, +l: Nat, +u: S.Space, +s: S.Space, +rest: Lanes(), +e: {Nat.is_eq(k, l) == q : Bool}, i: {P.Lanes.less(P.Lanes.put(rest, l, s), l) == P.Lanes.less(rest, l) : Lanes()}) ->
  {P.Lanes.less(Bool.pick(Lanes(), q, Con{S.Lane{l, s}, rest}, Con{S.Lane{k, u}, P.Lanes.put(rest, l, s)}), l) == Bool.pick(Lanes(), q, rest, Con{S.Lane{k, u}, P.Lanes.less(rest, l)}) : Lanes()}:
  match q:
    case True{}:
      %Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)) : {Bool.pick(Lanes(), _, rest, Con{S.Lane{l, s}, P.Lanes.less(rest, l)}) == rest : Lanes()}
      {==}
    case False{}:
      %Equal.sym(Bool, Nat.is_eq(k, l), False{}, e) : {Bool.pick(Lanes(), _, P.Lanes.put(rest, l, s), Con{S.Lane{k, u}, P.Lanes.less(P.Lanes.put(rest, l, s), l)}) == Con{S.Lane{k, u}, P.Lanes.less(rest, l)} : Lanes()}
      Equal.cong(Lanes(), Lanes(), z => Con{S.Lane{k, u}, z}, P.Lanes.less(P.Lanes.put(rest, l, s), l), P.Lanes.less(rest, l), i)

# LEMMA: all other lanes stay
def put.less(ss: Lanes(), +l: Nat, +s: S.Space) -> {P.Lanes.less(P.Lanes.put(ss, l, s), l) == P.Lanes.less(ss, l) : Lanes()}:
  match ss:
    case Nil{}:
      %Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)) : {Bool.pick(Lanes(), _, Nil{}, Con{S.Lane{l, s}, Nil{}}) == Nil{} : Lanes()}
      {==}
    case Con{S.Lane{+k, +u}, +rest}:
      put.less.if(Nat.is_eq(k, l), k, l, u, s, rest, {==}, put.less(rest, l, s))

def put.order.if(q: Bool, +y: Rt.Layout, +k: Nat, +l: Nat, +u: S.Space, +s: S.Space, +rest: Lanes(), o: Order(y, s), h: Gc.And(Order(y, u), N.Spaces.order(rest, y)), i: N.Spaces.order(P.Lanes.put(rest, l, s), y)) -> N.Spaces.order(Bool.pick(Lanes(), q, Con{S.Lane{l, s}, rest}, Con{S.Lane{k, u}, P.Lanes.put(rest, l, s)}), y):
  match q:
    case True{}:
      (_, r) = h
      order.in(y, l, s, rest, o, r)
    case False{}:
      (a, _) = h
      order.in(y, k, u, P.Lanes.put(rest, l, s), a, i)

def put.order(ss: Lanes(), +y: Rt.Layout, +l: Nat, +s: S.Space, +o: Order(y, s), +h: N.Spaces.order(ss, y)) -> N.Spaces.order(P.Lanes.put(ss, l, s), y):
  match ss:
    case Nil{}:
      order.in(y, l, s, Nil{}, o, Unit{})
    case Con{S.Lane{+k, +u}, +rest}:
      +z = {order.out(y, k, u, rest, h) : Gc.And(Order(y, u), N.Spaces.order(rest, y))}
      put.order.if(Nat.is_eq(k, l), y, k, l, u, s, rest, o, z, put.order(rest, y, l, s, o, K.p2.snd(Order(y, u), N.Spaces.order(rest, y), z)))

def put.few.if(q: Bool, +k: Nat, +l: Nat, +u: S.Space, +s: S.Space, +rest: Lanes(), f: Gc.Le(1n+l, N.Lanes.most()), h: Gc.And(Gc.Le(1n+k, N.Lanes.most()), N.Spaces.few(rest)), i: N.Spaces.few(P.Lanes.put(rest, l, s))) -> N.Spaces.few(Bool.pick(Lanes(), q, Con{S.Lane{l, s}, rest}, Con{S.Lane{k, u}, P.Lanes.put(rest, l, s)})):
  match q:
    case True{}:
      (_, r) = h
      (f, r)
    case False{}:
      (a, _) = h
      (a, i)

def put.few(ss: Lanes(), +l: Nat, +s: S.Space, +f: Gc.Le(1n+l, N.Lanes.most()), +h: N.Spaces.few(ss)) -> N.Spaces.few(P.Lanes.put(ss, l, s)):
  match ss:
    case Nil{}:
      (f, Unit{})
    case Con{S.Lane{+k, +u}, +rest}:
      put.few.if(Nat.is_eq(k, l), k, l, u, s, rest, f, h, put.few(rest, l, s, f, K.p2.snd(Gc.Le(1n+k, N.Lanes.most()), N.Spaces.few(rest), h)))

# Another space
# -------------

def swap.less.if(q: Bool, +k: Nat, +l: Nat, +u: S.Space, +s: S.Space, +rest: Lanes(), +e: {Nat.is_eq(k, l) == q : Bool}, i: {P.Lanes.less(Ea.Swap(rest, l, s), l) == P.Lanes.less(rest, l) : Lanes()}) ->
  {P.Lanes.less(Bool.pick(Lanes(), q, Con{S.Lane{k, s}, rest}, Con{S.Lane{k, u}, Ea.Swap(rest, l, s)}), l) == Bool.pick(Lanes(), q, rest, Con{S.Lane{k, u}, P.Lanes.less(rest, l)}) : Lanes()}:
  match q:
    case True{}:
      %Equal.sym(Bool, Nat.is_eq(k, l), True{}, e) : {Bool.pick(Lanes(), _, rest, Con{S.Lane{k, s}, P.Lanes.less(rest, l)}) == rest : Lanes()}
      {==}
    case False{}:
      %Equal.sym(Bool, Nat.is_eq(k, l), False{}, e) : {Bool.pick(Lanes(), _, Ea.Swap(rest, l, s), Con{S.Lane{k, u}, P.Lanes.less(Ea.Swap(rest, l, s), l)}) == Con{S.Lane{k, u}, P.Lanes.less(rest, l)} : Lanes()}
      Equal.cong(Lanes(), Lanes(), z => Con{S.Lane{k, u}, z}, P.Lanes.less(Ea.Swap(rest, l, s), l), P.Lanes.less(rest, l), i)

# LEMMA: all other lanes stay
def swap.less(ss: Lanes(), +l: Nat, +s: S.Space) -> {P.Lanes.less(Ea.Swap(ss, l, s), l) == P.Lanes.less(ss, l) : Lanes()}:
  match ss:
    case Nil{}:
      {==}
    case Con{S.Lane{+k, +u}, +rest}:
      swap.less.if(Nat.is_eq(k, l), k, l, u, s, rest, {==}, swap.less(rest, l, s))

def swap.order.if(q: Bool, +y: Rt.Layout, +k: Nat, +l: Nat, +u: S.Space, +s: S.Space, +rest: Lanes(), o: Order(y, s), h: Gc.And(Order(y, u), N.Spaces.order(rest, y)), i: N.Spaces.order(Ea.Swap(rest, l, s), y)) -> N.Spaces.order(Bool.pick(Lanes(), q, Con{S.Lane{k, s}, rest}, Con{S.Lane{k, u}, Ea.Swap(rest, l, s)}), y):
  match q:
    case True{}:
      (_, r) = h
      order.in(y, k, s, rest, o, r)
    case False{}:
      (a, _) = h
      order.in(y, k, u, Ea.Swap(rest, l, s), a, i)

def swap.order(ss: Lanes(), +y: Rt.Layout, +l: Nat, +s: S.Space, +o: Order(y, s), +h: N.Spaces.order(ss, y)) -> N.Spaces.order(Ea.Swap(ss, l, s), y):
  match ss:
    case Nil{}:
      Unit{}
    case Con{S.Lane{+k, +u}, +rest}:
      +z = {order.out(y, k, u, rest, h) : Gc.And(Order(y, u), N.Spaces.order(rest, y))}
      swap.order.if(Nat.is_eq(k, l), y, k, l, u, s, rest, o, z, swap.order(rest, y, l, s, o, K.p2.snd(Order(y, u), N.Spaces.order(rest, y), z)))

def swap.few.if(q: Bool, +k: Nat, +l: Nat, +u: S.Space, +s: S.Space, +rest: Lanes(), f: Gc.Le(1n+l, N.Lanes.most()), h: Gc.And(Gc.Le(1n+k, N.Lanes.most()), N.Spaces.few(rest)), i: N.Spaces.few(Ea.Swap(rest, l, s))) -> N.Spaces.few(Bool.pick(Lanes(), q, Con{S.Lane{k, s}, rest}, Con{S.Lane{k, u}, Ea.Swap(rest, l, s)})):
  match q:
    case True{}:
      (a, r) = h
      (a, r)
    case False{}:
      (a, _) = h
      (a, i)

def swap.few(ss: Lanes(), +l: Nat, +s: S.Space, +f: Gc.Le(1n+l, N.Lanes.most()), +h: N.Spaces.few(ss)) -> N.Spaces.few(Ea.Swap(ss, l, s)):
  match ss:
    case Nil{}:
      Unit{}
    case Con{S.Lane{+k, +u}, +rest}:
      swap.few.if(Nat.is_eq(k, l), k, l, u, s, rest, f, h, swap.few(rest, l, s, f, K.p2.snd(Gc.Le(1n+k, N.Lanes.most()), N.Spaces.few(rest), h)))

# The notes
# ---------

def more(ps: H.Spots(), +qs: H.Spots(), +x: Gc.Spot, h: Re.All.had(ps, qs)) -> Re.All.had(ps, Con{x, qs}):
  match ps x h:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{_, _}, +rest} Gc.Spot{+b, +m} Tuple{a, r}:
      (Inr{a}, more(rest, qs, Gc.Spot{b, m}, r))

def all.self(ps: H.Spots()) -> Re.All.had(ps, ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      (Inl{({==}, {==})}, more(rest, rest, Gc.Spot{a, n}, all.self(rest)))

def has.left(ps: H.Spots(), +qs: H.Spots(), +a: Nat, +n: Nat, h: Gc.Spots.has(ps, a, n)) -> Gc.Spots.has(Ap.app(ps, qs), a, n):
  match ps h:
    case Nil{} e:
      Empty.absurd(Gc.Spots.has(qs, a, n), e)
    case Con{Gc.Spot{_, _}, _} Inl{e}:
      Inl{e}
    case Con{Gc.Spot{_, _}, +rest} Inr{e}:
      Inr{has.left(rest, qs, a, n, e)}

def has.right(ps: H.Spots(), +qs: H.Spots(), +a: Nat, +n: Nat, h: Gc.Spots.has(qs, a, n)) -> Gc.Spots.has(Ap.app(ps, qs), a, n):
  match ps:
    case Nil{}:
      h
    case Con{Gc.Spot{_, _}, +rest}:
      Inr{has.right(rest, qs, a, n, h)}

def left.of(ps: H.Spots(), +qs: H.Spots(), +rs: H.Spots(), h: Re.All.had(ps, qs)) -> Re.All.had(ps, Ap.app(qs, rs)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{x, r}:
      (has.left(qs, rs, a, n, x), left.of(rest, qs, rs, r))

# a list with one place taken out, and that place behind it
def out.all(xs: H.Spots(), +g: Gc.Spot, +ys: H.Spots()) -> Re.All.had(Ap.app(xs, Con{g, ys}), Ap.app(Ap.app(xs, ys), [g])):
  match xs g:
    case Nil{} Gc.Spot{+b, +j}:
      (has.right(ys, [Gc.Spot{b, j}], b, j, Inl{({==}, {==})}), left.of(ys, ys, [Gc.Spot{b, j}], all.self(ys)))
    case Con{Gc.Spot{+a, +n}, +rest} +g0:
      (Inl{({==}, {==})}, more(Ap.app(rest, Con{g0, ys}), Ap.app(Ap.app(rest, ys), [g0]), Gc.Spot{a, n}, out.all(rest, g0, ys)))

def out.less(xs: H.Spots(), +g: Gc.Spot, +ys: H.Spots()) -> Re.All.had(Ap.app(xs, ys), Ap.app(xs, Con{g, ys})):
  match xs g:
    case Nil{} Gc.Spot{+b, +j}:
      more(ys, ys, Gc.Spot{b, j}, all.self(ys))
    case Con{Gc.Spot{+a, +n}, +rest} +g0:
      (Inl{({==}, {==})}, more(Ap.app(rest, ys), Ap.app(rest, Con{g0, ys}), Gc.Spot{a, n}, out.less(rest, g0, ys)))

def out.has(xs: H.Spots(), +b: Nat, +j: Nat, +ys: H.Spots()) -> Gc.Spots.has(Ap.app(xs, Con{Gc.Spot{b, j}, ys}), b, j):
  match xs:
    case Nil{}:
      Inl{({==}, {==})}
    case Con{Gc.Spot{_, _}, +rest}:
      Inr{out.has(rest, b, j, ys)}

# The writes
# ----------

def in.left(ps: H.Spots(), +qs: H.Spots(), +a: Nat, h: S.In(ps, a, 1n)) -> S.In(Ap.app(ps, qs), a, 1n):
  match ps h:
    case Nil{} e:
      Empty.absurd(S.In(qs, a, 1n), e)
    case Con{Gc.Spot{_, _}, _} Inl{e}:
      Inl{e}
    case Con{Gc.Spot{_, _}, +rest} Inr{e}:
      Inr{in.left(rest, qs, a, e)}

def in.right(ps: H.Spots(), +qs: H.Spots(), +a: Nat, h: S.In(qs, a, 1n)) -> S.In(Ap.app(ps, qs), a, 1n):
  match ps:
    case Nil{}:
      h
    case Con{Gc.Spot{_, _}, +rest}:
      Inr{in.right(rest, qs, a, h)}

def puts.wide(vs: List<&2, S.Put>, +ps: H.Spots(), +qs: H.Spots(), +rs: H.Spots(), h: S.Puts.in(vs, qs)) -> S.Puts.in(vs, Ap.app(ps, Ap.app(qs, rs))):
  match vs h:
    case Nil{} _:
      Unit{}
    case Con{S.Put{+a, _}, +rest} Tuple{x, r}:
      (in.right(ps, Ap.app(qs, rs), a, in.left(qs, rs, a, x)), puts.wide(rest, ps, qs, rs, r))

def wrote.wide(+m: H.Mem(), +k: H.Mem(), +ps: H.Spots(), +qs: H.Spots(), +rs: H.Spots(), h: S.Wrote(m, k, qs)) -> S.Wrote(m, k, Ap.app(ps, Ap.app(qs, rs))):
  (+vs, (e, g)) = h
  (vs, (e, puts.wide(vs, ps, qs, rs, g)))

# The steps
# ---------

# LEMMA. The piece of the lane was a note. m2: the memory after the turn
def first(+y: Rt.Layout, +l: Nat, +s: S.Space, +m: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +xs: H.Spots(), +b: Nat, +j: Nat, +ys: H.Spots(), +ss: Lanes(), +fine: S.Cells.fine(y, S.Cells{m, shown, Ap.app(xs, Con{Gc.Spot{b, j}, ys}), ss}), +fine2: S.Cells.fine(y, S.Cells{m2, shown, Ap.app(xs, ys), P.Lanes.put(ss, l, s)}),
  +le: Gc.Le(1n+l, N.Lanes.most()), +o: Order(y, s), +od: N.Spaces.order(ss, y), +fw: N.Spaces.few(ss), +ap: Hp.Spots.apart(Ap.app(xs, ys), b, j), w: S.Wrote(m, m2, [Gc.Spot{b, j}])) ->
  Re.Cells.step(y, l, Nil{}, [Gc.Spot{b, j}], S.Cells{m, shown, Ap.app(xs, Con{Gc.Spot{b, j}, ys}), ss}, S.Cells{m2, shown, Ap.app(xs, ys), P.Lanes.put(ss, l, s)}):
  +g = {Gc.Spot{b, j} : Gc.Spot}
  ((fine, fine2), (((Nil{}, ({==}, Unit{})), Equal.sym(Lanes(), P.Lanes.less(P.Lanes.put(ss, l, s), l), P.Lanes.less(ss, l), put.less(ss, l, s))),
    ((((Nil{}, (Ap.app(xs, ys), ({==}, (Unit{}, out.less(xs, g, ys))))), out.all(xs, g, ys)), ((out.has(xs, b, j, ys), Unit{}), (ap, Unit{}))), ((put.order(ss, y, l, s, o, od), put.few(ss, l, s, le, fw)), wrote.wide(m, m2, Re.Own.spans(ss, l, y), [g], Nil{}, w)))))

# the spans of the lane alone
def own.if(q: Bool, +y: Rt.Layout, +k: Nat, +l: Nat, +u: S.Space, +s: S.Space, +rest: Lanes(), h: {Bool.pick(Maybe<&2, S.Space>, q, Some{u}, S.Spaces.of(rest, l)) == Some{s} : Maybe<&2, S.Space>}, i: @_: Ap.Of(rest, l, s) -> {S.Spaces.spans(Re.Lanes.only(rest, l), y) == Ap.app(S.Space.spans(y, s), Nil{}) : H.Spots()}) ->
  {S.Spaces.spans(Bool.pick(Lanes(), q, [S.Lane{k, u}], Re.Lanes.only(rest, l)), y) == Ap.app(S.Space.spans(y, s), Nil{}) : H.Spots()}:
  match q:
    case True{}:
      %K.some.inj(S.Space, u, s, h) : {Ap.app(S.Space.spans(y, u), Nil{}) == Ap.app(S.Space.spans(y, _), Nil{}) : H.Spots()}
      {==}
    case False{}:
      i(h)

def own(ss: Lanes(), +y: Rt.Layout, +l: Nat, +s: S.Space, h: Ap.Of(ss, l, s)) -> {Re.Own.spans(ss, l, y) == Ap.app(S.Space.spans(y, s), Nil{}) : H.Spots()}:
  match ss:
    case Nil{}:
      K.none.some(S.Space, {Nil{} == Ap.app(S.Space.spans(y, s), Nil{}) : H.Spots()}, s, h)
    case Con{S.Lane{+k, +u}, +rest}:
      own.if(Nat.is_eq(k, l), y, k, l, u, s, rest, h, e => own(rest, y, l, s, e))

# LEMMA. The lane has its piece: another space at the same places
def again(+y: Rt.Layout, +l: Nat, +s0: S.Space, +s: S.Space, +m: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +fine2: S.Cells.fine(y, S.Cells{m2, shown, notes, Ea.Swap(ss, l, s)}), +of: Ap.Of(ss, l, s0),
  +le: Gc.Le(1n+l, N.Lanes.most()), +o: Order(y, s), +od: N.Spaces.order(ss, y), +fw: N.Spaces.few(ss), w: S.Wrote(m, m2, S.Space.spans(y, s0))) ->
  Re.Cells.step(y, l, Nil{}, Nil{}, S.Cells{m, shown, notes, ss}, S.Cells{m2, shown, notes, Ea.Swap(ss, l, s)}):
  +e = {own(ss, y, l, s0, of) : {Re.Own.spans(ss, l, y) == Ap.app(S.Space.spans(y, s0), Nil{}) : H.Spots()}}
  ((fine, fine2), (((Nil{}, ({==}, Unit{})), Equal.sym(Lanes(), P.Lanes.less(Ea.Swap(ss, l, s), l), P.Lanes.less(ss, l), swap.less(ss, l, s))),
    ((((Nil{}, (notes, ({==}, (Unit{}, all.self(notes))))), left.of(notes, notes, Nil{}, all.self(notes))), (Unit{}, Unit{})), ((swap.order(ss, y, l, s, o, od), swap.few(ss, l, s, le, fw)),
      (%Equal.sym(H.Spots(), Re.Own.spans(ss, l, y), Ap.app(S.Space.spans(y, s0), Nil{}), e) : S.Wrote(m, m2, Ap.app(_, Nil{})); wrote.wide(m, m2, Nil{}, Ap.app(S.Space.spans(y, s0), Nil{}), Nil{}, wrote.wide(m, m2, Nil{}, S.Space.spans(y, s0), Nil{}, w)))))))
