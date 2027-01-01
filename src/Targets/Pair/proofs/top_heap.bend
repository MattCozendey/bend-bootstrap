# The bodies of the coordinator and those of nest.bend
# ====================================================
#
# The same number stands for a range here and for bytes there, and the range has these bytes. Two bodies have two places.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../Model/host.bend as H
import ../control.bend as C
import ../link.bend as L
import ../nest.bend as N
import ../role.bend as Ro
import ../top.bend as To
import ../../../Shared/proofs/numop.bend as Q
import ./link/every.bend as Ev
import ./link/tables.bend as Tb
import ./link/keys.bend as Ks
import ./top_mem.bend as M

def Rs() -> Data:
  L.Dict(H.Range)

def Bs() -> Data:
  L.Dict(T.Bytes())

def rat(+x: Rs(), +n: U32) -> Maybe<&2, H.Range>:
  Tr.Tree.get(~H.Range, x, n)

def bat(+y: Bs(), +n: U32) -> Maybe<&2, T.Bytes()>:
  Tr.Tree.get(~T.Bytes(), y, n)

# both have the body, or none
def Cell(+live: H.Regions(), +m: M.Mem(), a: Maybe<&2, H.Range>, b: Maybe<&2, T.Bytes()>) -> Data:
  match a b:
    case None{} None{}: Unit
    case Some{+r} Some{+bs}: M.Has(live, m, r, bs)
    case _ _: Empty

def Far(same: Bool, a: Maybe<&2, H.Range>, b: Maybe<&2, H.Range>) -> Data:
  match same a b:
    case False{} Some{r} Some{q}: {Nat.is_eq(M.region(r), M.region(q)) == False{} : Bool}
    case _ _ _: Unit

def Cells(-live: H.Regions(), -m: M.Mem(), -x: Rs(), -y: Bs()) -> Data:
  Ev.Every(n => Cell(live, m, rat(x, n), bat(y, n)))

def Alone(-x: Rs()) -> Data:
  Ev.Every(n => Ev.Every(k => Far(U32.is_eq(n, k), rat(x, n), rat(x, k))))

type Rel<-A: Data, -B: Data, -C: Data, -D: Data, -E: Data> is Data:
  Rel{names: A, cells: B, alone: C, ok: D, fit: E}

# LAW: x: the heap of the coordinator, y: the one of nest.bend, t, m: the table and the memory of the host
def Same(x: N.Heap<H.Range>, y: N.Heap<T.Bytes()>, +t: C.Table, +m: M.Mem()) -> Data:
  match x y:
    case N.Heap{+a, +rs} N.Heap{+b, +bs}: Rel<{a == b : L.Supply}, Cells(C.Table.live(t), m, rs, bs), Alone(rs), M.Ok(t), Ks.Fit(H.Range, rs)>

# At the start
# ------------

def none.cell(+c: Unit, +h: Unit, +n: U32) -> Cell(Tr.Tree.none{}, Tr.Tree.none{}, rat(Tr.Tree.none{}, n), bat(Tr.Tree.none{}, n)):
  Unit{}

def far.none(b: Bool) -> Far(b, None{}, None{}):
  match b:
    case True{}: Unit{}
    case False{}: Unit{}

def none.far(+n: U32, +h: Unit, +k: U32) -> Far(U32.is_eq(n, k), rat(Tr.Tree.none{}, n), rat(Tr.Tree.none{}, k)):
  far.none(U32.is_eq(n, k))

def none.alone(+c: Unit, +h: Unit, +n: U32) -> Ev.Every(k => Far(U32.is_eq(n, k), rat(Tr.Tree.none{}, n), rat(Tr.Tree.none{}, k))):
  Ev.in(~U32, ~c => Unit, ~n => k => Far(U32.is_eq(n, k), rat(Tr.Tree.none{}, n), rat(Tr.Tree.none{}, k)), ~none.far, n, Unit{})

# LEMMA
def new() -> Same(N.Heap{L.Supply.new(), Tr.Tree.none{}}, N.Heap{L.Supply.new(), Tr.Tree.none{}}, C.Table.new(), Tr.Tree.none{}):
  Rel{{==}, Ev.in(~Unit, ~c => Unit, ~c => n => Cell(Tr.Tree.none{}, Tr.Tree.none{}, rat(Tr.Tree.none{}, n), bat(Tr.Tree.none{}, n)), ~none.cell, Unit{}, Unit{}),
    Ev.in(~Unit, ~c => Unit, ~c => n => Ev.Every(k => Far(U32.is_eq(n, k), rat(Tr.Tree.none{}, n), rat(Tr.Tree.none{}, k))), ~none.alone, Unit{}, Unit{}), M.ok.new(), Unit{}}

# One body more
# -------------

type Add is Data:
  Add{t: C.Table, m: M.Mem(), x: Rs(), y: Bs(), k: U32, bs: T.Bytes()}

def Add.know(c: Add) -> Data:
  match c:
    case Add{+t, +m, +x, +y, _, _}: M.P3<Cells(C.Table.live(t), m, x, y), Alone(x), M.Ok(t)>

def issued(+t: C.Table, +bs: T.Bytes()) -> C.Issued:
  M.grown(t, Ro.size(bs))

def new.live(+t: C.Table, +bs: T.Bytes()) -> H.Regions():
  C.Table.live(M.Issued.t(issued(t, bs)))

def Add.cell(c: Add, k: U32) -> Data:
  match c:
    case Add{+t, +m, +x, +y, +n, +bs}:
      +k = k
      Cell(new.live(t, bs), M.held(m, t, bs), rat(Tr.Tree.add(~H.Range, x, n, M.Issued.r(issued(t, bs))), k), bat(Tr.Tree.add(~T.Bytes(), y, n, bs), k))

def cell.old(+t: C.Table, +m: M.Mem(), +bs: T.Bytes(), a: Maybe<&2, H.Range>, b: Maybe<&2, T.Bytes()>, ok: M.Ok(t), h: Cell(C.Table.live(t), m, a, b)) -> Cell(new.live(t, bs), M.held(m, t, bs), a, b):
  match a b:
    case None{} None{}: Unit{}
    case Some{+r} Some{+cs}: M.grown.old(t, m, Ro.size(bs), bs, r, cs, ok, h)
    case None{} Some{+cs}: Empty.absurd(Cell(new.live(t, bs), M.held(m, t, bs), None{}, Some{cs}), h)
    case Some{+r} None{}: Empty.absurd(Cell(new.live(t, bs), M.held(m, t, bs), Some{r}, None{}), h)

def cell.pick(b: Bool, +t: C.Table, +m: M.Mem(), +bs: T.Bytes(), +a: Maybe<&2, H.Range>, +c: Maybe<&2, T.Bytes()>, ok: M.Ok(t), h: Cell(C.Table.live(t), m, a, c)) ->
  Cell(new.live(t, bs), M.held(m, t, bs), Tb.pick(H.Range, b, Some{M.Issued.r(issued(t, bs))}, a), Tb.pick(T.Bytes(), b, Some{bs}, c)):
  match b:
    case True{}: M.grown.new(t, m, Ro.size(bs), bs, {==})
    case False{}: cell.old(t, m, bs, a, c, ok, h)

def add.cell(+c: Add, +h: Add.know(c), +k: U32) -> Add.cell(c, k):
  match c h:
    case Add{+t, +m, +x, +y, +n, +bs} M.P3{+cells, _, ok}:
      %Equal.sym(Maybe<&2, H.Range>, rat(Tr.Tree.add(~H.Range, x, n, M.Issued.r(issued(t, bs))), k), Tb.pick(H.Range, U32.is_eq(n, k), Some{M.Issued.r(issued(t, bs))}, rat(x, k)), Tb.dict.add(~H.Range, x, n, M.Issued.r(issued(t, bs)), k)) :
        Cell(new.live(t, bs), M.held(m, t, bs), _, bat(Tr.Tree.add(~T.Bytes(), y, n, bs), k))
      %Equal.sym(Maybe<&2, T.Bytes()>, bat(Tr.Tree.add(~T.Bytes(), y, n, bs), k), Tb.pick(T.Bytes(), U32.is_eq(n, k), Some{bs}, bat(y, k)), Tb.dict.add(~T.Bytes(), y, n, bs, k)) :
        Cell(new.live(t, bs), M.held(m, t, bs), Tb.pick(H.Range, U32.is_eq(n, k), Some{M.Issued.r(issued(t, bs))}, rat(x, k)), _)
      cell.pick(U32.is_eq(n, k), t, m, bs, rat(x, k), bat(y, k), ok, Ev.out(n => Cell(C.Table.live(t), m, rat(x, n), bat(y, n)), cells, k))

# the place of the new range is no old one
def new.far(+t: C.Table, +m: M.Mem(), +bs: T.Bytes(), a: Maybe<&2, H.Range>, b: Maybe<&2, T.Bytes()>, ok: M.Ok(t), h: Cell(C.Table.live(t), m, a, b)) -> Far(False{}, Some{M.Issued.r(issued(t, bs))}, a):
  match a b:
    case None{} _: Unit{}
    case Some{+r} Some{+cs}: M.grown.apart(t, m, Ro.size(bs), r, cs, ok, h)
    case Some{+r} None{}: Empty.absurd(Far(False{}, Some{M.Issued.r(issued(t, bs))}, Some{r}), h)

def far.flip(b: Bool, a: Maybe<&2, H.Range>, c: Maybe<&2, H.Range>, h: Far(b, a, c)) -> Far(b, c, a):
  match b a c:
    case False{} Some{r} Some{q}: M.eq.flip(False{}, M.region(r), M.region(q), h)
    case True{} _ _: Unit{}
    case False{} None{} None{}: Unit{}
    case False{} None{} Some{_}: Unit{}
    case False{} Some{_} None{}: Unit{}

def far.same(-a: Maybe<&2, H.Range>, -c: Maybe<&2, H.Range>) -> Far(True{}, a, c):
  Unit{}

def eq.no(+a: U32, +b: U32, +n: U32, ea: {U32.is_eq(n, a) == True{} : Bool}, eb: {U32.is_eq(n, b) == True{} : Bool}) -> {U32.is_eq(a, b) == True{} : Bool}:
  %Q.eq.of(n, a, ea) : {U32.is_eq(_, b) == True{} : Bool}
  eb

def far.any(b: Bool, a: Maybe<&2, H.Range>, c: Maybe<&2, H.Range>, h: Far(False{}, a, c)) -> Far(b, a, c):
  match b:
    case True{}: Unit{}
    case False{}: h

# p, q: whether j and k are the new number
def far.pick(p: Bool, q: Bool, +t: C.Table, +m: M.Mem(), +bs: T.Bytes(), +x: Rs(), +y: Bs(), +n: U32, +j: U32, +k: U32, ep: {U32.is_eq(n, j) == p : Bool}, eq: {U32.is_eq(n, k) == q : Bool}, h: Add.know(Add{t, m, x, y, n, bs})) ->
  Far(U32.is_eq(j, k), Tb.pick(H.Range, p, Some{M.Issued.r(issued(t, bs))}, rat(x, j)), Tb.pick(H.Range, q, Some{M.Issued.r(issued(t, bs))}, rat(x, k))):
  match p q h:
    case True{} True{} _: %Equal.sym(Bool, U32.is_eq(j, k), True{}, eq.no(j, k, n, ep, eq)) : Far(_, Some{M.Issued.r(issued(t, bs))}, Some{M.Issued.r(issued(t, bs))})
      Unit{}
    case True{} False{} M.P3{+cells, _, ok}: far.any(U32.is_eq(j, k), Some{M.Issued.r(issued(t, bs))}, rat(x, k), new.far(t, m, bs, rat(x, k), bat(y, k), ok, Ev.out(n => Cell(C.Table.live(t), m, rat(x, n), bat(y, n)), cells, k)))
    case False{} True{} M.P3{+cells, _, ok}: far.any(U32.is_eq(j, k), rat(x, j), Some{M.Issued.r(issued(t, bs))}, far.flip(False{}, Some{M.Issued.r(issued(t, bs))}, rat(x, j), new.far(t, m, bs, rat(x, j), bat(y, j), ok, Ev.out(n => Cell(C.Table.live(t), m, rat(x, n), bat(y, n)), cells, j))))
    case False{} False{} M.P3{_, +alone, _}: Ev.out(k => Far(U32.is_eq(j, k), rat(x, j), rat(x, k)), Ev.out(n => Ev.Every(k => Far(U32.is_eq(n, k), rat(x, n), rat(x, k))), alone, j), k)

type Addj is Data:
  Addj{c: Add, j: U32}

def Addj.know(c: Addj) -> Data:
  match c:
    case Addj{c, _}: Add.know(c)

def Addj.far(c: Addj, k: U32) -> Data:
  match c:
    case Addj{Add{+t, _, +x, _, +n, +bs}, +j}:
      +k = k
      Far(U32.is_eq(j, k), rat(Tr.Tree.add(~H.Range, x, n, M.Issued.r(issued(t, bs))), j), rat(Tr.Tree.add(~H.Range, x, n, M.Issued.r(issued(t, bs))), k))

def add.far(+c: Addj, +h: Addj.know(c), +k: U32) -> Addj.far(c, k):
  match c:
    case Addj{Add{+t, +m, +x, +y, +n, +bs}, +j}:
      +r: H.Range = M.Issued.r(issued(t, bs))
      %Equal.sym(Maybe<&2, H.Range>, rat(Tr.Tree.add(~H.Range, x, n, r), j), Tb.pick(H.Range, U32.is_eq(n, j), Some{r}, rat(x, j)), Tb.dict.add(~H.Range, x, n, r, j)) : Far(U32.is_eq(j, k), _, rat(Tr.Tree.add(~H.Range, x, n, r), k))
      %Equal.sym(Maybe<&2, H.Range>, rat(Tr.Tree.add(~H.Range, x, n, r), k), Tb.pick(H.Range, U32.is_eq(n, k), Some{r}, rat(x, k)), Tb.dict.add(~H.Range, x, n, r, k)) : Far(U32.is_eq(j, k), Tb.pick(H.Range, U32.is_eq(n, j), Some{r}, rat(x, j)), _)
      far.pick(U32.is_eq(n, j), U32.is_eq(n, k), t, m, bs, x, y, n, j, k, {==}, {==}, h)

def Add.alone(c: Add, j: U32) -> Data:
  +c = c
  +j = j
  Ev.Every(k => Addj.far(Addj{c, j}, k))

def add.alone(+c: Add, +h: Add.know(c), +j: U32) -> Add.alone(c, j):
  Ev.in(~Addj, ~Addj.know, ~Addj.far, ~add.far, Addj{c, j}, h)

def Kept.h(-A: Data, k: N.Kept<A>) -> N.Heap<A>:
  match k:
    case N.Kept{h, _}: h

def Kept.n(-A: Data, k: N.Kept<A>) -> U32:
  match k:
    case N.Kept{_, n}: n

# LEMMA: a new body gets the same number in both, and its range has its bytes
def add(x: N.Heap<H.Range>, y: N.Heap<T.Bytes()>, +t: C.Table, +m: M.Mem(), +bs: T.Bytes(), h: Same(x, y, t, m)) ->
  K.P2(Same(Kept.h(H.Range, N.Heap.add(~H.Range, x, M.Issued.r(issued(t, bs)))), Kept.h(T.Bytes(), N.Heap.add(~T.Bytes(), y, bs)), M.Issued.t(issued(t, bs)), M.held(m, t, bs)),
    {Kept.n(H.Range, N.Heap.add(~H.Range, x, M.Issued.r(issued(t, bs)))) == Kept.n(T.Bytes(), N.Heap.add(~T.Bytes(), y, bs)) : U32}):
  match x y h:
    case N.Heap{+a, +rs} N.Heap{+b, +cs} Rel{+e, +cells, +alone, +ok, fit}:
      %e : K.P2(Rel<{L.Supply.take(a) == L.Supply.take(_) : L.Supply}, Cells(new.live(t, bs), M.held(m, t, bs), Tr.Tree.add(~H.Range, rs, L.Supply.next(a), M.Issued.r(issued(t, bs))), Tr.Tree.add(~T.Bytes(), cs, L.Supply.next(_), bs)), Alone(Tr.Tree.add(~H.Range, rs, L.Supply.next(a), M.Issued.r(issued(t, bs)))), M.Ok(M.Issued.t(issued(t, bs))), Ks.Fit(H.Range, Tr.Tree.add(~H.Range, rs, L.Supply.next(a), M.Issued.r(issued(t, bs))))>, {L.Supply.next(a) == L.Supply.next(_) : U32})
      Tuple{Rel{{==}, Ev.in(~Add, ~Add.know, ~Add.cell, ~add.cell, Add{t, m, rs, cs, L.Supply.next(a), bs}, M.P3{cells, alone, ok}),
        Ev.in(~Add, ~Add.know, ~Add.alone, ~add.alone, Add{t, m, rs, cs, L.Supply.next(a), bs}, M.P3{cells, alone, ok}), M.grown.ok(t, Ro.size(bs), ok), Ks.fit.add(~H.Range, rs, L.Supply.next(a), M.Issued.r(issued(t, bs)), fit)}, {==}}

# Bodies that go
# --------------

def dels(~A: Data, ns: L.Us(), x: L.Dict(A)) -> L.Dict(A):
  match ns:
    case Nil{}: x
    case Con{n, rest}: dels(~A, rest, Tr.Tree.del(~A, x, n))

def dels.fit(ns: L.Us(), +x: Rs(), f: Ks.Fit(H.Range, x)) -> Ks.Fit(H.Range, dels(~H.Range, ns, x)):
  match ns:
    case Nil{}: f
    case Con{+n, +rest}: dels.fit(rest, Tr.Tree.del(~H.Range, x, n), Ks.fit.del(~H.Range, x, n, f))

def gives(ns: L.Us(), a: L.Supply) -> L.Supply:
  match ns:
    case Nil{}: a
    case Con{n, rest}: gives(rest, L.Supply.give(a, n))

def free.is(~A: Data, ns: L.Us(), +a: L.Supply, +x: L.Dict(A)) -> {N.Heap.free(~A, ns, N.Heap{a, x}) == N.Heap{gives(ns, a), dels(~A, ns, x)} : N.Heap<A>}:
  match ns:
    case Nil{}: {==}
    case Con{+n, +rest}: free.is(~A, rest, L.Supply.give(a, n), Tr.Tree.del(~A, x, n))

def In(ns: L.Us(), +k: U32) -> Bool:
  match ns:
    case Nil{}: False{}
    case Con{n, rest}: U32.is_eq(n, k) || In(rest, k)

# each body goes once
def Once(ns: L.Us()) -> Data:
  match ns:
    case Nil{}: Unit
    case Con{+n, +rest}: K.P2({In(rest, n) == False{} : Bool}, Once(rest))

def pick.or(-A: Data, a: Bool, b: Bool, -x: Maybe<&2, A>) -> {Tb.pick(A, b, None{}, Tb.pick(A, a, None{}, x)) == Tb.pick(A, a || b, None{}, x) : Maybe<&2, A>}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def dels.at(~A: Data, ns: L.Us(), +x: L.Dict(A), +k: U32) -> {Tr.Tree.get(~A, dels(~A, ns, x), k) == Tb.pick(A, In(ns, k), None{}, Tr.Tree.get(~A, x, k)) : Maybe<&2, A>}:
  match ns:
    case Nil{}: {==}
    case Con{+n, +rest}:
      Equal.trans(Maybe<&2, A>, Tr.Tree.get(~A, dels(~A, rest, Tr.Tree.del(~A, x, n)), k), Tb.pick(A, In(rest, k), None{}, Tr.Tree.get(~A, Tr.Tree.del(~A, x, n), k)), Tb.pick(A, U32.is_eq(n, k) || In(rest, k), None{}, Tr.Tree.get(~A, x, k)),
        dels.at(~A, rest, Tr.Tree.del(~A, x, n), k),
        (%Equal.sym(Maybe<&2, A>, Tr.Tree.get(~A, Tr.Tree.del(~A, x, n), k), Tb.pick(A, U32.is_eq(n, k), None{}, Tr.Tree.get(~A, x, k)), Tb.dict.del(~A, x, n, k)) :
            {Tb.pick(A, In(rest, k), None{}, _) == Tb.pick(A, U32.is_eq(n, k) || In(rest, k), None{}, Tr.Tree.get(~A, x, k)) : Maybe<&2, A>};
          pick.or(A, U32.is_eq(n, k), In(rest, k), Tr.Tree.get(~A, x, k))))

# the ranges of the bodies ns
def ranges(ns: L.Us(), +x: Rs()) -> List<&2, H.Range>:
  match ns:
    case Nil{}: Nil{}
    case Con{n, rest}: To.Ranges.add(rat(x, n), ranges(rest, x))

def ranges.is(ns: L.Us(), +a: L.Supply, +x: Rs()) -> {To.Heap.ranges(ns, N.Heap{a, x}) == ranges(ns, x) : List<&2, H.Range>}:
  match ns:
    case Nil{}: {==}
    case Con{+n, +rest}: Equal.cong(List<&2, H.Range>, List<&2, H.Range>, z => To.Ranges.add(rat(x, n), z), To.Heap.ranges(rest, N.Heap{a, x}), ranges(rest, x), ranges.is(rest, a, x))

def cell.at(+live: H.Regions(), +m: M.Mem(), +x: Rs(), +y: Bs(), cells: Cells(live, m, x, y), +n: U32) -> Cell(live, m, rat(x, n), bat(y, n)):
  Ev.out(n => Cell(live, m, rat(x, n), bat(y, n)), cells, n)

def far.at(+x: Rs(), alone: Alone(x), +n: U32, +k: U32) -> Far(U32.is_eq(n, k), rat(x, n), rat(x, k)):
  Ev.out(k => Far(U32.is_eq(n, k), rat(x, n), rat(x, k)), Ev.out(n => Ev.Every(k => Far(U32.is_eq(n, k), rat(x, n), rat(x, k))), alone, n), k)

def all.one(+live: H.Regions(), +m: M.Mem(), a: Maybe<&2, H.Range>, b: Maybe<&2, T.Bytes()>, -rs: List<&2, H.Range>, h: Cell(live, m, a, b), more: M.All(rs, live, m)) -> M.All(To.Ranges.add(a, rs), live, m):
  match a b:
    case None{} _: more
    case Some{+r} Some{+bs}: Tuple{Tuple{bs, h}, more}
    case Some{+r} None{}: Empty.absurd(M.All(Con{r, rs}, live, m), h)

def ranges.all(ns: L.Us(), +live: H.Regions(), +m: M.Mem(), +x: Rs(), +y: Bs(), +cells: Cells(live, m, x, y)) -> M.All(ranges(ns, x), live, m):
  match ns:
    case Nil{}: Unit{}
    case Con{+n, +rest}: all.one(live, m, rat(x, n), bat(y, n), ranges(rest, x), cell.at(live, m, x, y, cells, n), ranges.all(rest, live, m, x, y, cells))

def out.one(a: Maybe<&2, H.Range>, +r: H.Range, -rs: List<&2, H.Range>, h: Far(False{}, a, Some{r}), more: M.Out(M.Regions(rs), M.region(r))) -> M.Out(M.Regions(To.Ranges.add(a, rs)), M.region(r)):
  match a:
    case None{}: more
    case Some{q}: Tuple{h, more}

def far.no(-a: Maybe<&2, H.Range>, -c: Maybe<&2, H.Range>, -b: Bool, e: {b == False{} : Bool}, h: Far(b, a, c)) -> Far(False{}, a, c):
  %e : Far(_, a, c)
  h

def or.none.l(a: Bool, b: Bool, h: {(a || b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: h

def or.none.r(a: Bool, b: Bool, h: {(a || b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}: h
    case True{}: K.ft({b == False{} : Bool}, h)

# the range of a body that is not in ns has another place
def ranges.out(ns: L.Us(), +x: Rs(), +alone: Alone(x), +k: U32, +r: H.Range, +at: {rat(x, k) == Some{r} : Maybe<&2, H.Range>}, +no: {In(ns, k) == False{} : Bool}) -> M.Out(M.Regions(ranges(ns, x)), M.region(r)):
  match ns:
    case Nil{}: Unit{}
    case Con{+n, +rest}: out.one(rat(x, n), r, ranges(rest, x), (%at : Far(False{}, rat(x, n), _); far.no(rat(x, n), rat(x, k), U32.is_eq(n, k), or.none.l(U32.is_eq(n, k), In(rest, k), no), far.at(x, alone, n, k))),
      ranges.out(rest, x, alone, k, r, at, or.none.r(U32.is_eq(n, k), In(rest, k), no)))

def distinct.one(a: Maybe<&2, H.Range>, -rs: List<&2, H.Range>, more: M.Distinct(M.Regions(rs)), out: @+r: H.Range -> {a == Some{r} : Maybe<&2, H.Range>} -> M.Out(M.Regions(rs), M.region(r))) -> M.Distinct(M.Regions(To.Ranges.add(a, rs))):
  match a:
    case None{}: more
    case Some{+r}: Tuple{out(r)({==}), more}

def ranges.distinct(ns: L.Us(), +x: Rs(), +alone: Alone(x), o: Once(ns)) -> M.Distinct(M.Regions(ranges(ns, x))):
  match ns o:
    case Nil{} _: Unit{}
    case Con{+n, +rest} Tuple{+no, more}: distinct.one(rat(x, n), ranges(rest, x), ranges.distinct(rest, x, alone, more), +r => e => ranges.out(rest, x, alone, n, r, e, no))

type Free is Data:
  Free{t: C.Table, m: M.Mem(), x: Rs(), y: Bs(), ns: L.Us()}

def Free.know(c: Free) -> Data:
  match c:
    case Free{+t, +m, +x, +y, +ns}: M.P4<Cells(C.Table.live(t), m, x, y), Alone(x), M.Ok(t), Once(ns)>

def Free.cell(c: Free, k: U32) -> Data:
  match c:
    case Free{+t, +m, +x, +y, +ns}:
      +k = k
      Cell(C.Table.live(M.dropped(t, ranges(ns, x))), M.freed(ranges(ns, x), t, m), rat(dels(~H.Range, ns, x), k), bat(dels(~T.Bytes(), ns, y), k))

def cell.keep(+t: C.Table, +m: M.Mem(), +rs: List<&2, H.Range>, a: Maybe<&2, H.Range>, b: Maybe<&2, T.Bytes()>, ok: M.Ok(t), +ds: M.Distinct(M.Regions(rs)), +hs: M.All(rs, C.Table.live(t), m),
  h: Cell(C.Table.live(t), m, a, b), out: @+r: H.Range -> {a == Some{r} : Maybe<&2, H.Range>} -> M.Out(M.Regions(rs), M.region(r))) -> Cell(C.Table.live(M.dropped(t, rs)), M.freed(rs, t, m), a, b):
  match a b:
    case None{} None{}: Unit{}
    case Some{+r} Some{+bs}: M.dropped.old(t, m, rs, r, bs, ok, ds, hs, out(r)({==}), h)
    case None{} Some{+bs}: Empty.absurd(Cell(C.Table.live(M.dropped(t, rs)), M.freed(rs, t, m), None{}, Some{bs}), h)
    case Some{+r} None{}: Empty.absurd(Cell(C.Table.live(M.dropped(t, rs)), M.freed(rs, t, m), Some{r}, None{}), h)

def cell.left(b: Bool, +t: C.Table, +m: M.Mem(), +x: Rs(), +y: Bs(), +ns: L.Us(), +k: U32, +e: {In(ns, k) == b : Bool}, h: Free.know(Free{t, m, x, y, ns})) ->
  Cell(C.Table.live(M.dropped(t, ranges(ns, x))), M.freed(ranges(ns, x), t, m), Tb.pick(H.Range, b, None{}, rat(x, k)), Tb.pick(T.Bytes(), b, None{}, bat(y, k))):
  match b h:
    case True{} _: Unit{}
    case False{} M.P4{+cells, +alone, ok, once}:
      cell.keep(t, m, ranges(ns, x), rat(x, k), bat(y, k), ok, ranges.distinct(ns, x, alone, once), ranges.all(ns, C.Table.live(t), m, x, y, cells), cell.at(C.Table.live(t), m, x, y, cells, k), +r => at => ranges.out(ns, x, alone, k, r, at, e))

def free.cell(+c: Free, +h: Free.know(c), +k: U32) -> Free.cell(c, k):
  match c:
    case Free{+t, +m, +x, +y, +ns}:
      %Equal.sym(Maybe<&2, H.Range>, rat(dels(~H.Range, ns, x), k), Tb.pick(H.Range, In(ns, k), None{}, rat(x, k)), dels.at(~H.Range, ns, x, k)) : Cell(C.Table.live(M.dropped(t, ranges(ns, x))), M.freed(ranges(ns, x), t, m), _, bat(dels(~T.Bytes(), ns, y), k))
      %Equal.sym(Maybe<&2, T.Bytes()>, bat(dels(~T.Bytes(), ns, y), k), Tb.pick(T.Bytes(), In(ns, k), None{}, bat(y, k)), dels.at(~T.Bytes(), ns, y, k)) : Cell(C.Table.live(M.dropped(t, ranges(ns, x))), M.freed(ranges(ns, x), t, m), Tb.pick(H.Range, In(ns, k), None{}, rat(x, k)), _)
      cell.left(In(ns, k), t, m, x, y, ns, k, {==}, h)

def far.gone.l(b: Bool, c: Maybe<&2, H.Range>) -> Far(b, None{}, c):
  match b:
    case True{}: Unit{}
    case False{}: Unit{}

def far.gone.r(b: Bool, a: Maybe<&2, H.Range>) -> Far(b, a, None{}):
  match b a:
    case True{} _: Unit{}
    case False{} None{}: Unit{}
    case False{} Some{_}: Unit{}

def far.left(p: Bool, +q: Bool, +b: Bool, +a: Maybe<&2, H.Range>, +c: Maybe<&2, H.Range>, h: Far(b, a, c)) -> Far(b, Tb.pick(H.Range, p, None{}, a), Tb.pick(H.Range, q, None{}, c)):
  match p q:
    case False{} False{}: h
    case True{} _: far.gone.l(b, Tb.pick(H.Range, q, None{}, c))
    case False{} True{}: far.gone.r(b, a)

type Left is Data:
  Left{x: Rs(), ns: L.Us(), j: U32}

def Left.know(c: Left) -> Data:
  match c:
    case Left{x, _, _}: Alone(x)

def Left.far(c: Left, k: U32) -> Data:
  match c:
    case Left{+x, +ns, +j}:
      +k = k
      Far(U32.is_eq(j, k), rat(dels(~H.Range, ns, x), j), rat(dels(~H.Range, ns, x), k))

def left.far(+c: Left, +h: Left.know(c), +k: U32) -> Left.far(c, k):
  match c:
    case Left{+x, +ns, +j}:
      %Equal.sym(Maybe<&2, H.Range>, rat(dels(~H.Range, ns, x), j), Tb.pick(H.Range, In(ns, j), None{}, rat(x, j)), dels.at(~H.Range, ns, x, j)) : Far(U32.is_eq(j, k), _, rat(dels(~H.Range, ns, x), k))
      %Equal.sym(Maybe<&2, H.Range>, rat(dels(~H.Range, ns, x), k), Tb.pick(H.Range, In(ns, k), None{}, rat(x, k)), dels.at(~H.Range, ns, x, k)) : Far(U32.is_eq(j, k), Tb.pick(H.Range, In(ns, j), None{}, rat(x, j)), _)
      far.left(In(ns, j), In(ns, k), U32.is_eq(j, k), rat(x, j), rat(x, k), far.at(x, h, j, k))

type Two is Data:
  Two{x: Rs(), ns: L.Us()}

def Two.know(c: Two) -> Data:
  match c:
    case Two{x, _}: Alone(x)

def Two.alone(c: Two, j: U32) -> Data:
  match c:
    case Two{+x, +ns}:
      +j = j
      Ev.Every(k => Left.far(Left{x, ns, j}, k))

def left.alone(+c: Two, +h: Two.know(c), +j: U32) -> Two.alone(c, j):
  match c:
    case Two{+x, +ns}: Ev.in(~Left, ~Left.know, ~Left.far, ~left.far, Left{x, ns, j}, h)

def bodies(-A: Data, x: N.Heap<A>) -> L.Dict(A):
  match x:
    case N.Heap{_, d}: d

# the drops of the bodies ns
def drops(ns: L.Us(), x: N.Heap<H.Range>) -> List<&2, H.Range>:
  To.Heap.ranges(ns, x)

# LEMMA: bodies that nobody needs go from both, and their ranges can go
def free(x: N.Heap<H.Range>, y: N.Heap<T.Bytes()>, +t: C.Table, +m: M.Mem(), +ns: L.Us(), h: Same(x, y, t, m), +once: Once(ns)) ->
  K.P2(Same(N.Heap.free(~H.Range, ns, x), N.Heap.free(~T.Bytes(), ns, y), M.dropped(t, drops(ns, x)), M.freed(drops(ns, x), t, m)),
    {C.Table.change(t, H.Change{Nil{}, drops(ns, x)}) == Some{C.Changed{M.dropped(t, drops(ns, x)), M.addrs(drops(ns, x), C.Table.live(t), Nil{})}} : M.Mc()}):
  match x y h:
    case N.Heap{+a, +rs} N.Heap{+b, +cs} Rel{+e, +cells, +alone, +ok, fit}:
      +gs: List<&2, H.Range> = ranges(ns, rs)
      %Equal.sym(List<&2, H.Range>, To.Heap.ranges(ns, N.Heap{a, rs}), gs, ranges.is(ns, a, rs)) :
        K.P2(Same(N.Heap.free(~H.Range, ns, N.Heap{a, rs}), N.Heap.free(~T.Bytes(), ns, N.Heap{b, cs}), M.dropped(t, _), M.freed(_, t, m)), {C.Table.change(t, H.Change{Nil{}, _}) == Some{C.Changed{M.dropped(t, _), M.addrs(_, C.Table.live(t), Nil{})}} : M.Mc()})
      %Equal.sym(N.Heap<H.Range>, N.Heap.free(~H.Range, ns, N.Heap{a, rs}), N.Heap{gives(ns, a), dels(~H.Range, ns, rs)}, free.is(~H.Range, ns, a, rs)) :
        K.P2(Same(_, N.Heap.free(~T.Bytes(), ns, N.Heap{b, cs}), M.dropped(t, gs), M.freed(gs, t, m)), {C.Table.change(t, H.Change{Nil{}, gs}) == Some{C.Changed{M.dropped(t, gs), M.addrs(gs, C.Table.live(t), Nil{})}} : M.Mc()})
      %Equal.sym(N.Heap<T.Bytes()>, N.Heap.free(~T.Bytes(), ns, N.Heap{b, cs}), N.Heap{gives(ns, b), dels(~T.Bytes(), ns, cs)}, free.is(~T.Bytes(), ns, b, cs)) :
        K.P2(Same(N.Heap{gives(ns, a), dels(~H.Range, ns, rs)}, _, M.dropped(t, gs), M.freed(gs, t, m)), {C.Table.change(t, H.Change{Nil{}, gs}) == Some{C.Changed{M.dropped(t, gs), M.addrs(gs, C.Table.live(t), Nil{})}} : M.Mc()})
      +ds: M.Distinct(M.Regions(gs)) = ranges.distinct(ns, rs, alone, once)
      +hs: M.All(gs, C.Table.live(t), m) = ranges.all(ns, C.Table.live(t), m, rs, cs, cells)
      Tuple{Rel{Equal.cong(L.Supply, L.Supply, z => gives(ns, z), a, b, e), Ev.in(~Free, ~Free.know, ~Free.cell, ~free.cell, Free{t, m, rs, cs, ns}, M.P4{cells, alone, ok, once}),
        Ev.in(~Two, ~Two.know, ~Two.alone, ~left.alone, Two{rs, ns}, alone), M.dropped.ok(t, m, gs, ok, ds, hs), dels.fit(ns, rs, fit)}, M.change.is(t, m, gs, ds, hs)}

# A range that is no body: the result of a role
# ---------------------------------------------

type Grow is Data:
  Grow{t: C.Table, m: M.Mem(), x: Rs(), y: Bs(), bs: T.Bytes()}

def Grow.know(c: Grow) -> Data:
  match c:
    case Grow{+t, +m, +x, +y, _}: K.P2(Cells(C.Table.live(t), m, x, y), M.Ok(t))

def Grow.cell(c: Grow, k: U32) -> Data:
  match c:
    case Grow{+t, +m, +x, +y, +bs}:
      +k = k
      Cell(new.live(t, bs), M.held(m, t, bs), rat(x, k), bat(y, k))

def grow.cell(+c: Grow, +h: Grow.know(c), +k: U32) -> Grow.cell(c, k):
  match c h:
    case Grow{+t, +m, +x, +y, +bs} Tuple{+cells, ok}: cell.old(t, m, bs, rat(x, k), bat(y, k), ok, cell.at(C.Table.live(t), m, x, y, cells, k))

# LEMMA
def grow(x: N.Heap<H.Range>, y: N.Heap<T.Bytes()>, +t: C.Table, +m: M.Mem(), +bs: T.Bytes(), h: Same(x, y, t, m)) -> Same(x, y, M.Issued.t(issued(t, bs)), M.held(m, t, bs)):
  match x y h:
    case N.Heap{+a, +rs} N.Heap{+b, +cs} Rel{e, +cells, alone, +ok, fit}: Rel{e, Ev.in(~Grow, ~Grow.know, ~Grow.cell, ~grow.cell, Grow{t, m, rs, cs, bs}, Tuple{cells, ok}), alone, M.grown.ok(t, Ro.size(bs), ok), fit}
