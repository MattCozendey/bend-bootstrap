# The jobs of the lanes in a table
# ================================
#
# For the progress of the lanes (handover/progress.txt, part Work). A row is a job by its number, and c: the steps of Flow that it has left. It weighs 10^c. The table may have more rows than there are jobs. FACT spent: a row gets fewer
# steps, and at most 8 new rows come, none with more steps than the row has now: the table weighs less, and all rows with other numbers are still there. FACT dropped: a row goes away.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bits.bend as B
import ./lanes_state.bend as S

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

type Row is Data:
  Row{id: Nat, c: Nat}

def Rows() -> Data:
  List<&2, Row>

def Ids() -> Data:
  List<&2, Nat>

def Row.id(x: Row) -> Nat:
  match x:
    case Row{i, _}:
      i

# Weights
# -------

def Eight(+w: Nat) -> Nat:
  Nat.mul(8n, w)

def Weight(c: Nat) -> Nat:
  match c:
    case 0n:
      1n
    case 1n+(+m):
      Nat.add(Weight(m), Nat.add(Weight(m), Eight(Weight(m))))

def weight.one(c: Nat) -> Le(1n, Weight(c)):
  match c:
    case 0n:
      {==}
    case 1n+(+m):
      K.le.trans(1n, Weight(m), Weight(1n+m), weight.one(m), K.le.add(Weight(m), Nat.add(Weight(m), Eight(Weight(m)))))

def mul.le(n: Nat, +a: Nat, +b: Nat, +h: Le(a, b)) -> Le(Nat.mul(n, a), Nat.mul(n, b)):
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      B.le.add2(a, Nat.mul(m, a), b, Nat.mul(m, b), h, mul.le(m, a, b, h))

def weight.le(c: Nat, d: Nat, h: Le(c, d)) -> Le(Weight(c), Weight(d)):
  match c d:
    case 0n +d0:
      weight.one(d0)
    case 1n+(+c0) 1n+(+d0):
      +i = {weight.le(c0, d0, h) : Le(Weight(c0), Weight(d0))}
      B.le.add2(Weight(c0), Nat.add(Weight(c0), Eight(Weight(c0))), Weight(d0), Nat.add(Weight(d0), Eight(Weight(d0))), i, B.le.add2(Weight(c0), Eight(Weight(c0)), Weight(d0), Eight(Weight(d0)), i, mul.le(8n, Weight(c0), Weight(d0), i)))
    case 1n+(+c0) 0n:
      K.ff(Le(Weight(1n+c0), 1n), h)

# c2 steps are left of c, and x comes, which is at most 8 rows as heavy
def weight.new(+c2: Nat, +c: Nat, +x: Nat, h: Le(1n+c2, c), l: Le(x, Eight(Weight(c2)))) -> Le(1n+Nat.add(x, Weight(c2)), Weight(c)):
  +w = Weight(c2)
  K.le.trans(1n+Nat.add(x, w), Weight(1n+c2), Weight(c), B.le.add2(1n, Nat.add(x, w), w, Nat.add(w, Eight(w)), weight.one(c2), (%K.add.comm(w, x) : Le(_, Nat.add(w, Eight(w))); B.le.add2(w, x, w, Eight(w), K.le.refl(w), l))), weight.le(1n+c2, c, h))

def Sum(t: Rows()) -> Nat:
  match t:
    case Nil{}:
      0n
    case Con{Row{_, c}, rest}:
      Nat.add(Weight(c), Sum(rest))

def On(xs: Rows(), +ys: Rows()) -> Rows():
  List.append(&2, Row, xs, ys)

def sum.on(xs: Rows(), +ys: Rows()) -> {Sum(On(xs, ys)) == Nat.add(Sum(xs), Sum(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Row{+i, +c}, +r}:
      Equal.trans(Nat, Nat.add(Weight(c), Sum(On(r, ys))), Nat.add(Weight(c), Nat.add(Sum(r), Sum(ys))), Nat.add(Nat.add(Weight(c), Sum(r)), Sum(ys)),
        Equal.cong(Nat, Nat, z => Nat.add(Weight(c), z), Sum(On(r, ys)), Nat.add(Sum(r), Sum(ys)), sum.on(r, ys)),
        Equal.sym(Nat, Nat.add(Nat.add(Weight(c), Sum(r)), Sum(ys)), Nat.add(Weight(c), Nat.add(Sum(r), Sum(ys))), K.add.assoc(Weight(c), Sum(r), Sum(ys))))

# at most n rows, and none with more than k steps
def Few(xs: Rows(), n: Nat, +k: Nat) -> Data:
  match xs n:
    case Nil{} _:
      Unit
    case Con{Row{_, c}, rest} 1n+m:
      K.P2(Le(c, k), Few(rest, m, k))
    case Con{_, _} 0n:
      {False{} == True{} : Bool}

def few.sum(xs: Rows(), n: Nat, +k: Nat, h: Few(xs, n, k)) -> Le(Sum(xs), Nat.mul(n, Weight(k))):
  match xs n:
    case Nil{} +n0:
      K.le.of_zero(Nat.mul(n0, Weight(k)))
    case Con{Row{+i, +c}, +rest} 1n+(+m):
      (a, b) = h
      B.le.add2(Weight(c), Sum(rest), Weight(k), Nat.mul(m, Weight(k)), weight.le(c, k, a), few.sum(rest, m, k, b))
    case Con{Row{+i, +c}, +rest} 0n:
      K.ff(Le(Sum(Con{Row{i, c}, rest}), 0n), h)

# Rows
# ----

def In(t: Rows(), +x: Row) -> Data:
  match t:
    case Nil{}:
      {False{} == True{} : Bool}
    case Con{y, rest}:
      Either<&2, &2, {y == x : Row}, In(rest, x)>

def in.right(xs: Rows(), +ys: Rows(), +x: Row, h: In(ys, x)) -> In(On(xs, ys), x):
  match xs:
    case Nil{}:
      h
    case Con{_, +r}:
      Inr{in.right(r, ys, x, h)}

def in.left(xs: Rows(), +ys: Rows(), +x: Row, h: In(xs, x)) -> In(On(xs, ys), x):
  match xs h:
    case Nil{} +h0:
      K.ff(In(ys, x), h0)
    case Con{_, +r} Inl{e}:
      Inl{e}
    case Con{_, +r} Inr{i}:
      Inr{in.left(r, ys, x, i)}

# Each row of t is in u, but for those with a number of ids
def Keep(t: Rows(), +ids: Ids(), +u: Rows()) -> Data:
  match t:
    case Nil{}:
      Unit
    case Con{Row{+i, +c}, rest}:
      K.P2(Either<&2, &2, {S.Nats.has(ids, i) == True{} : Bool}, In(u, Row{i, c})>, Keep(rest, ids, u))

def No(+ids: Ids(), +i: Nat) -> Data:
  {S.Nats.has(ids, i) == False{} : Bool}

def kept.here(+ids: Ids(), +i: Nat, +j: Nat, +c: Nat, +d: Nat, +u: Rows(), h: Either<&2, &2, {S.Nats.has(ids, j) == True{} : Bool}, In(u, Row{j, d})>, n: No(ids, i), +e: {Row{j, d} == Row{i, c} : Row}) -> In(u, Row{i, c}):
  match h:
    case Inl{g}:
      K.ff(In(u, Row{i, c}), Equal.trans(Bool, False{}, S.Nats.has(ids, i), True{}, Equal.sym(Bool, S.Nats.has(ids, i), False{}, n), (%Equal.cong(Row, Nat, z => Row.id(z), Row{j, d}, Row{i, c}, e) : {S.Nats.has(ids, _) == True{} : Bool}; g)))
    case Inr{g}:
      (%e : In(u, _); g)

# a row that nobody took
def kept(t: Rows(), +ids: Ids(), +u: Rows(), +i: Nat, +c: Nat, x: In(t, Row{i, c}), h: Keep(t, ids, u), n: No(ids, i)) -> In(u, Row{i, c}):
  match t x:
    case Nil{} +x0:
      K.ff(In(u, Row{i, c}), x0)
    case Con{Row{+j, +d}, +r} Inl{+e}:
      (g, _) = h
      kept.here(ids, i, j, c, d, u, g, n, e)
    case Con{Row{+j, +d}, +r} Inr{y}:
      (_, k) = h
      kept(r, ids, u, i, c, y, k, n)

# what is kept two times
def has.on.if(b: Bool, -p: Bool, -q: Bool, -r: Bool, h: {p == Bool.or(q, r) : Bool}) -> {Bool.or(b, p) == Bool.or(Bool.or(b, q), r) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def has.on(xs: Ids(), +ys: Ids(), +i: Nat) -> {S.Nats.has(List.append(&2, Nat, xs, ys), i) == Bool.or(S.Nats.has(xs, i), S.Nats.has(ys, i)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      has.on.if(Nat.is_eq(i, x), S.Nats.has(List.append(&2, Nat, r, ys), i), S.Nats.has(r, i), S.Nats.has(ys, i), has.on(r, ys, i))

def or.left(-a: Bool, b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {Bool.or(_, b) == True{} : Bool}
  {==}

def or.right(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def has.left(+xs: Ids(), +ys: Ids(), +i: Nat, h: {S.Nats.has(xs, i) == True{} : Bool}) -> {S.Nats.has(List.append(&2, Nat, xs, ys), i) == True{} : Bool}:
  %Equal.sym(Bool, S.Nats.has(List.append(&2, Nat, xs, ys), i), Bool.or(S.Nats.has(xs, i), S.Nats.has(ys, i)), has.on(xs, ys, i)) : {_ == True{} : Bool}
  or.left(S.Nats.has(xs, i), S.Nats.has(ys, i), h)

def has.right(+xs: Ids(), +ys: Ids(), +i: Nat, h: {S.Nats.has(ys, i) == True{} : Bool}) -> {S.Nats.has(List.append(&2, Nat, xs, ys), i) == True{} : Bool}:
  %Equal.sym(Bool, S.Nats.has(List.append(&2, Nat, xs, ys), i), Bool.or(S.Nats.has(xs, i), S.Nats.has(ys, i)), has.on(xs, ys, i)) : {_ == True{} : Bool}
  or.right(S.Nats.has(xs, i), S.Nats.has(ys, i), h)

def Kept(+ids: Ids(), +i: Nat, +c: Nat, +u: Rows()) -> Data:
  Either<&2, &2, {S.Nats.has(ids, i) == True{} : Bool}, In(u, Row{i, c})>

def keep.one(b: Bool, +ids: Ids(), +js: Ids(), +i: Nat, +c: Nat, +u: Rows(), +v: Rows(), q: {S.Nats.has(js, i) == b : Bool}, h: Kept(ids, i, c, u), k: Keep(u, js, v)) -> Kept(List.append(&2, Nat, ids, js), i, c, v):
  match b h:
    case _ Inl{g}:
      Inl{has.left(ids, js, i, g)}
    case True{} Inr{_}:
      Inl{has.right(ids, js, i, q)}
    case False{} Inr{x}:
      Inr{kept(u, js, v, i, c, x, k, q)}

def keep.then(t: Rows(), +ids: Ids(), +js: Ids(), +u: Rows(), +v: Rows(), h: Keep(t, ids, u), +k: Keep(u, js, v)) -> Keep(t, List.append(&2, Nat, ids, js), v):
  match t:
    case Nil{}:
      Unit{}
    case Con{Row{+i, +c}, +r}:
      (a, b) = h
      (keep.one(S.Nats.has(js, i), ids, js, i, c, u, v, {==}, a, k), keep.then(r, ids, js, u, v, b, k))

# all of t is among the rows us of u
def All.in(t: Rows(), +u: Rows()) -> Data:
  match t:
    case Nil{}:
      Unit
    case Con{x, rest}:
      K.P2(In(u, x), All.in(rest, u))

def in.more(t: Rows(), +u: Rows(), +y: Row, h: All.in(t, u)) -> All.in(t, Con{y, u}):
  match t:
    case Nil{}:
      Unit{}
    case Con{+x, +r}:
      (a, b) = h
      (Inr{a}, in.more(r, u, y, b))

def in.all(t: Rows()) -> All.in(t, t):
  match t:
    case Nil{}:
      Unit{}
    case Con{+x, +r}:
      (Inl{{==}}, in.more(r, r, x, in.all(r)))

def in.behind(t: Rows(), +u: Rows(), +ls: Rows(), h: All.in(t, u)) -> All.in(t, On(ls, u)):
  match t:
    case Nil{}:
      Unit{}
    case Con{+x, +r}:
      (a, b) = h
      (in.right(ls, u, x, a), in.behind(r, u, ls, b))

def in.front(t: Rows(), +u: Rows(), +ls: Rows(), h: All.in(t, u)) -> All.in(t, On(u, ls)):
  match t:
    case Nil{}:
      Unit{}
    case Con{+x, +r}:
      (a, b) = h
      (in.left(u, ls, x, a), in.front(r, u, ls, b))

def all.keep(t: Rows(), +ids: Ids(), +u: Rows(), h: All.in(t, u)) -> Keep(t, ids, u):
  match t:
    case Nil{}:
      Unit{}
    case Con{Row{+i, +c}, +r}:
      (a, b) = h
      (Inr{a}, all.keep(r, ids, u, b))

def keep.all(+t: Rows(), +ids: Ids()) -> Keep(t, ids, t):
  all.keep(t, ids, t, in.all(t))

# A row changes
# -------------

# the row x of t at its place
def Cut(+t: Rows(), +x: Row) -> Data:
  Sigma<&2, &2, Rows(), xs => Sigma<&2, &2, Rows(), ys => {t == On(xs, Con{x, ys}) : Rows()}>>

def cut.up(+t: Rows(), +x: Row, +y: Row, h: Cut(t, x)) -> Cut(Con{y, t}, x):
  (+xs, (+ys, e)) = h
  (Con{y, xs}, (ys, Equal.cong(Rows(), Rows(), z => Con{y, z}, t, On(xs, Con{x, ys}), e)))

def cut(t: Rows(), +x: Row, h: In(t, x)) -> Cut(t, x):
  match t h:
    case Nil{} +h0:
      K.ff(Cut(Nil{}, x), h0)
    case Con{+y, +r} Inl{e}:
      (Nil{}, (r, Equal.cong(Row, Rows(), z => Con{z, r}, y, x, e)))
    case Con{+y, +r} Inr{i}:
      cut.up(r, x, y, cut(r, x, i))

def eq.refl.has(+i: Nat) -> {S.Nats.has(Con{i, Nil{}}, i) == True{} : Bool}:
  or.left(Nat.is_eq(i, i), False{}, K.eq.refl(i))

def on.assoc(xs: Rows(), +ys: Rows(), +zs: Rows()) -> {On(On(xs, ys), zs) == On(xs, On(ys, zs)) : Rows()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.cong(Rows(), Rows(), l => Con{x, l}, On(On(r, ys), zs), On(r, On(ys, zs)), on.assoc(r, ys, zs))

def keep.cut(xs: Rows(), +i: Nat, +c: Nat, +zs: Rows(), +ys: Rows(), +ls: Rows(), +v: Rows(), +e: {On(ls, On(xs, On(zs, ys))) == v : Rows()}) -> Keep(On(xs, Con{Row{i, c}, ys}), Con{i, Nil{}}, v):
  match xs:
    case Nil{}:
      (Inl{eq.refl.has(i)}, (%e : Keep(ys, Con{i, Nil{}}, _); all.keep(ys, Con{i, Nil{}}, On(ls, On(zs, ys)), in.behind(ys, On(zs, ys), ls, in.behind(ys, ys, zs, in.all(ys))))))
    case Con{Row{+j, +d}, +r}:
      (Inr{(%e : In(_, Row{j, d}); in.right(ls, Con{Row{j, d}, On(r, On(zs, ys))}, Row{j, d}, Inl{{==}}))},
        keep.cut(r, i, c, zs, ys, On(ls, Con{Row{j, d}, Nil{}}), v, Equal.trans(Rows(), On(On(ls, Con{Row{j, d}, Nil{}}), On(r, On(zs, ys))), On(ls, Con{Row{j, d}, On(r, On(zs, ys))}), v, on.assoc(ls, Con{Row{j, d}, Nil{}}, On(r, On(zs, ys))), e)))

# the rows between xs and ys weigh less by k
def swap(xs: Rows(), +old: Rows(), +new: Rows(), +ys: Rows(), +k: Nat, +h: Le(Nat.add(k, Sum(new)), Sum(old))) -> Le(Nat.add(k, Sum(On(xs, On(new, ys)))), Sum(On(xs, On(old, ys)))):
  match xs:
    case Nil{}:
      %Equal.sym(Nat, Sum(On(new, ys)), Nat.add(Sum(new), Sum(ys)), sum.on(new, ys)) : Le(Nat.add(k, _), Sum(On(old, ys)))
      %Equal.sym(Nat, Sum(On(old, ys)), Nat.add(Sum(old), Sum(ys)), sum.on(old, ys)) : Le(Nat.add(k, Nat.add(Sum(new), Sum(ys))), _)
      %K.add.assoc(k, Sum(new), Sum(ys)) : Le(_, Nat.add(Sum(old), Sum(ys)))
      B.le.add2(Nat.add(k, Sum(new)), Sum(ys), Sum(old), Sum(ys), h, K.le.refl(Sum(ys)))
    case Con{Row{+i, +c}, +r}:
      %K.add.swap(k, Weight(c), Sum(On(r, On(new, ys)))) : Le(_, Nat.add(Weight(c), Sum(On(r, On(old, ys)))))
      K.le.mono(Weight(c), Nat.add(k, Sum(On(r, On(new, ys)))), Sum(On(r, On(old, ys))), swap(r, old, new, ys, k, h))

# u is t with the row i, c changed to the rows new
def Swapped(+t: Rows(), +i: Nat, +new: Rows(), +k: Nat) -> Data:
  Sigma<&2, &2, Rows(), u => K.P2(All.in(new, u), K.P2(Keep(t, Con{i, Nil{}}, u), Le(Nat.add(k, Sum(u)), Sum(t))))>

def change.of(+t: Rows(), +i: Nat, +c: Nat, +new: Rows(), +k: Nat, +h: Le(Nat.add(k, Sum(new)), Sum(Con{Row{i, c}, Nil{}})), w: Cut(t, Row{i, c})) -> Swapped(t, i, new, k):
  (+xs, (+ys, +e)) = w
  %Equal.sym(Rows(), t, On(xs, Con{Row{i, c}, ys}), e) : Swapped(_, i, new, k)
  (On(xs, On(new, ys)), (in.behind(new, On(new, ys), xs, in.front(new, new, ys, in.all(new))), (keep.cut(xs, i, c, new, ys, Nil{}, On(xs, On(new, ys)), {==}), swap(xs, Con{Row{i, c}, Nil{}}, new, ys, k, h))))

def change(+t: Rows(), +i: Nat, +c: Nat, +new: Rows(), +k: Nat, +h: Le(Nat.add(k, Sum(new)), Sum(Con{Row{i, c}, Nil{}})), x: In(t, Row{i, c})) -> Swapped(t, i, new, k):
  change.of(t, i, c, new, k, h, cut(t, Row{i, c}, x))

# FACT
def spent(+t: Rows(), +i: Nat, +c: Nat, +c2: Nat, +ls: Rows(), x: In(t, Row{i, c}), l: Le(1n+c2, c), f: Few(ls, 8n, c2)) -> Swapped(t, i, On(ls, Con{Row{i, c2}, Nil{}}), 1n):
  change(t, i, c, On(ls, Con{Row{i, c2}, Nil{}}), 1n, (%Equal.sym(Nat, Sum(On(ls, Con{Row{i, c2}, Nil{}})), Nat.add(Sum(ls), Nat.add(Weight(c2), 0n)), sum.on(ls, Con{Row{i, c2}, Nil{}})) : Le(1n+_, Nat.add(Weight(c), 0n));
    %K.add.assoc(Sum(ls), Weight(c2), 0n) : Le(1n+_, Nat.add(Weight(c), 0n)); B.le.add2(1n+Nat.add(Sum(ls), Weight(c2)), 0n, Weight(c), 0n, weight.new(c2, c, Sum(ls), l, few.sum(ls, 8n, c2, f)), {==})), x)

# FACT
def dropped(+t: Rows(), +i: Nat, +c: Nat, x: In(t, Row{i, c})) -> Swapped(t, i, Nil{}, 1n):
  change(t, i, c, Nil{}, 1n, B.le.add2(1n, 0n, Weight(c), 0n, weight.one(c), {==}), x)
