# The ranges of the coordinator and their bytes
# =============================================
#
# The host keeps the bytes of a private range in its own memory. Here: a new range, and ranges that go.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/tree_nat.bend as Tp
import ../../../Shared/proofs/tree_nat_all.bend as Ta
import ../../../Shared/proofs/tree_nat_got.bend as Tg
import ../../shared/target.bend as T
import ../Model/host.bend as H
import ../control.bend as C
import ../role.bend as Ro
import ./fine.bend as F
import ./low_core.bend as Co
import ./drops.bend as D

def Ex(-A: Data, -P: @-x: A -> Data) -> Data:
  Sigma<&2, &2, A, x => P(x)>

def Mem() -> Data:
  Tr.Tree<Maybe<&2, T.Bytes()>>

type P4<-A: Data, -B: Data, -C: Data, -D: Data> is Data:
  P4{a: A, b: B, c: C, d: D}

# the table has the range, with a copy of the bytes bs
def Has(+live: H.Regions(), +m: Mem(), r: H.Range, +bs: T.Bytes()) -> Data:
  match r:
    case H.Range{+i, +g, +o, +n}:
      Ex(Nat, a => P4<{o == 0n : Nat}, {D.Live(live, i) == Some{H.Backing{None{}, g, a, n}} : Maybe<&2, H.Backing>}, {D.Bytes(m, a) == Some{bs} : Maybe<&2, T.Bytes()>}, {Ro.size(bs) == n : Nat}>)

def region(r: H.Range) -> Nat:
  match r:
    case H.Range{i, _, _, _}: i

# The free numbers of the table
# -----------------------------

def Lt(+a: Nat, +b: Nat) -> Data:
  {Nat.is_lt(a, b) == True{} : Bool}

# the number i of a range is below next, and the range is private
def Under(+next: Nat, +i: Nat, b: H.Backing) -> Data:
  K.P2(Lt(i, next), Co.Free(i, b))

def Out(xs: List<&2, Nat>, +i: Nat) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{x, rest}: K.P2({Nat.is_eq(x, i) == False{} : Bool}, Out(rest, i))

type P3<-A: Data, -B: Data, -C: Data> is Data:
  P3{a: A, b: B, c: C}

# each spare number is below next, has no range and stands here once
def Spare(xs: List<&2, Nat>, +live: H.Regions(), +next: Nat) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{+i, +rest}: K.P2(P3<Lt(i, next), {D.Live(live, i) == None{} : Maybe<&2, H.Backing>}, Out(rest, i)>, Spare(rest, live, next))

def Ok(t: C.Table) -> Data:
  match t:
    case C.Table{+live, +spare, +next, +stamp, +top}: P3<F.Table.fine(C.Table{live, spare, next, stamp, top}), Ta.All(H.Backing, live, i => b => Under(next, i, b)), Spare(spare, live, next)>

def ok.new() -> Ok(C.Table.new()):
  P3{Unit{}, Unit{}, Unit{}}

def eq.flip(-b: Bool, a: Nat, c: Nat, h: {Nat.is_eq(a, c) == b : Bool}) -> {Nat.is_eq(c, a) == b : Bool}:
  Equal.trans(Bool, Nat.is_eq(c, a), Nat.is_eq(a, c), b, D.eq.flip(c, a), h)

def add.other(+live: H.Regions(), +k: Nat, +v: H.Backing, +i: Nat, h: {Nat.is_eq(k, i) == False{} : Bool}) -> {D.Live(Tn.Tree.nat.add(~H.Backing, live, k, v), i) == D.Live(live, i) : Maybe<&2, H.Backing>}:
  Tp.get.other(~H.Backing, live, k, i, v, h)

def spare.add(xs: List<&2, Nat>, +live: H.Regions(), +next: Nat, +k: Nat, +v: H.Backing, h: Spare(xs, live, next), o: Out(xs, k)) -> Spare(xs, Tn.Tree.nat.add(~H.Backing, live, k, v), next):
  match xs h o:
    case Nil{} _ _: Unit{}
    case Con{+i, +rest} Tuple{P3{lt, no, out}, more} Tuple{ne, os}:
      Tuple{P3{lt, Equal.trans(Maybe<&2, H.Backing>, D.Live(Tn.Tree.nat.add(~H.Backing, live, k, v), i), D.Live(live, i), None{}, add.other(live, k, v, i, eq.flip(False{}, i, k, ne)), no), out}, spare.add(rest, live, next, k, v, more, os)}

def spare.gone(xs: List<&2, Nat>, +live: H.Regions(), +next: Nat, +k: Nat, h: Spare(xs, live, next)) -> Spare(xs, D.Gone(live, k), next):
  match xs h:
    case Nil{} _: Unit{}
    case Con{+i, +rest} Tuple{P3{lt, no, out}, more}: Tuple{P3{lt, D.gone.at(Nat.is_eq(k, i), live, k, i, {==}, no), out}, spare.gone(rest, live, next, k, more)}

def out.if(c: Bool, -live: H.Regions(), +i: Nat, +k: Nat, -b: H.Backing, e: {Nat.is_eq(i, k) == c : Bool}, at: {D.Live(live, k) == Some{b} : Maybe<&2, H.Backing>}, no: {D.Live(live, i) == None{} : Maybe<&2, H.Backing>}) -> {c == False{} : Bool}:
  match c:
    case False{}: {==}
    case True{}:
      K.none.some(H.Backing, {True{} == False{} : Bool}, b, Equal.trans(Maybe<&2, H.Backing>, None{}, D.Live(live, i), Some{b}, Equal.sym(Maybe<&2, H.Backing>, D.Live(live, i), None{}, no), (%Equal.sym(Nat, i, k, K.eq.nat(i, k, e)) : {D.Live(live, _) == Some{b} : Maybe<&2, H.Backing>}; at)))

# a number with a range is not spare
def spare.out(xs: List<&2, Nat>, +live: H.Regions(), +next: Nat, +k: Nat, -b: H.Backing, +at: {D.Live(live, k) == Some{b} : Maybe<&2, H.Backing>}, h: Spare(xs, live, next)) -> Out(xs, k):
  match xs h:
    case Nil{} _: Unit{}
    case Con{+i, +rest} Tuple{P3{_, +no, _}, more}: Tuple{out.if(Nat.is_eq(i, k), live, i, k, b, {==}, at, no), spare.out(rest, live, next, k, b, at, more)}

# A new private range
# -------------------

def fresh(t: C.Table) -> Nat:
  match t:
    case C.Table{_, Nil{}, next, _, _}: next
    case C.Table{_, Con{i, _}, _, _, _}: i

def Issued.t(i: C.Issued) -> C.Table:
  match i:
    case C.Issued{t, _}: t

def Issued.r(i: C.Issued) -> H.Range:
  match i:
    case C.Issued{_, r}: r

# the table with n private bytes more
def grown(t: C.Table, +n: Nat) -> C.Issued:
  C.Table.issue(t, None{}, 0n, n)

def held(m: Mem(), t: C.Table, +bs: T.Bytes()) -> Mem():
  Tn.Tree.nat.add(~T.Bytes(), m, C.Table.dest(t), bs)

def lt.self(+a: Nat, h: Lt(a, a)) -> Empty:
  K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_eq(a, a), False{}, Equal.sym(Bool, Nat.is_eq(a, a), True{}, K.eq.refl(a)), K.lt.ne(a, a, h)))

def under.no(-G: Type, +next: Nat, m: Maybe<&2, H.Backing>, h: Ta.Holds(H.Backing, m, b => Under(next, next, b))) -> {m == None{} : Maybe<&2, H.Backing>}:
  match m:
    case None{}: {==}
    case Some{b}: Empty.absurd({Some{b} == None{} : Maybe<&2, H.Backing>}, lt.self(next, K.p2.fst(Lt(next, next), Co.Free(next, b), K.p2.fst(Under(next, next, b), Unit, h))))

def fresh.none(t: C.Table, h: Ok(t)) -> {D.Live(C.Table.live(t), fresh(t)) == None{} : Maybe<&2, H.Backing>}:
  match t h:
    case C.Table{+live, Nil{}, +next, _, _} P3{_, un, _}: under.no(Unit, next, D.Live(live, next), Ta.get.all(~H.Backing, live, i => b => Under(next, i, b), next, un))
    case C.Table{_, Con{_, _}, _, _, _} P3{_, _, Tuple{P3{_, no, _}, _}}: no

type Up is Data:
  Up{live: H.Regions(), n: Nat}

def Up.tree(c: Up) -> H.Regions():
  match c:
    case Up{live, _}: live

def Up.old(c: Up, i: Nat, v: H.Backing) -> Data:
  match c:
    case Up{_, n}: Under(n, i, v)

def Up.new(c: Up, i: Nat, v: H.Backing) -> Data:
  match c:
    case Up{_, n}: Under(1n+n, i, v)

def up.at(+n: Nat, +i: Nat, +v: H.Backing, h: Under(n, i, v)) -> Under(1n+n, i, v):
  match h:
    case Tuple{lt, free}: Tuple{K.lt.succ(i, n, lt), free}

def up(+c: Up, +i: Nat, +v: H.Backing, at: {Tn.Tree.nat.get(~H.Backing, Up.tree(c), i) == Some{v} : Maybe<&2, H.Backing>}, h: Up.old(c, i, v)) -> Up.new(c, i, v):
  match c:
    case Up{_, +n}: up.at(n, i, v, h)

def under.up(+live: H.Regions(), +next: Nat, h: Ta.All(H.Backing, live, i => b => Under(next, i, b))) -> Ta.All(H.Backing, live, i => b => Under(1n+next, i, b)):
  Tg.map.got(~H.Backing, ~Up, ~Up.tree, ~(c => i => v => Up.old(c, i, v)), ~(c => i => v => Up.new(c, i, v)), ~up, Up{live, next}, h)

def under.add(+live: H.Regions(), +next: Nat, +k: Nat, +v: H.Backing, lt: Under(next, k, v), h: Ta.All(H.Backing, live, i => b => Under(next, i, b))) -> Ta.All(H.Backing, Tn.Tree.nat.add(~H.Backing, live, k, v), i => b => Under(next, i, b)):
  Ta.set.all(~H.Backing, live, i => b => Under(next, i, b), k, Some{v}, Tuple{lt, Unit{}}, h)

# LEMMA
def grown.ok(t: C.Table, +n: Nat, h: Ok(t)) -> Ok(Issued.t(grown(t, n))):
  match t h:
    case C.Table{+live, Nil{}, +next, +stamp, +top} P3{fine, un, _}:
      P3{F.issue.fine(C.Table{live, Nil{}, next, stamp, top}, None{}, 0n, n, fine), under.add(live, 1n+next, next, H.Backing{None{}, stamp, top, n}, Tuple{K.lt.next(next), {==}}, under.up(live, next, un)), Unit{}}
    case C.Table{+live, Con{+i, +rest}, +next, +stamp, +top} P3{fine, un, Tuple{P3{lt, _, out}, more}}:
      P3{F.issue.fine(C.Table{live, Con{i, rest}, next, stamp, top}, None{}, 0n, n, fine), under.add(live, next, i, H.Backing{None{}, stamp, top, n}, Tuple{lt, {==}}, un), spare.add(rest, live, next, i, H.Backing{None{}, stamp, top, n}, more, out)}

# the place of a range is no fresh one
def apart.if(c: Bool, -live: H.Regions(), +i: Nat, +k: Nat, -b: H.Backing, e: {Nat.is_eq(k, i) == c : Bool}, at: {D.Live(live, i) == Some{b} : Maybe<&2, H.Backing>}, no: {D.Live(live, k) == None{} : Maybe<&2, H.Backing>}) -> {c == False{} : Bool}:
  out.if(c, live, k, i, b, e, at, no)

def fine.at(+live: H.Regions(), -spare: List<&2, Nat>, -next: Nat, -stamp: Nat, +top: Nat, +i: Nat, +g: Nat, +a: Nat, +n: Nat, at: {D.Live(live, i) == Some{H.Backing{None{}, g, a, n}} : Maybe<&2, H.Backing>}, h: F.Table.fine(C.Table{live, spare, next, stamp, top})) -> Lt(Nat.add(a, n), top):
  K.p2.fst(Lt(Nat.add(a, n), top), Ta.All(H.Backing, live, F.Clear(F.Slot{i, a, n})), D.one.at(live, i, F.Good(F.World{live, top}), H.Backing{None{}, g, a, n}, at, h))

def le.lt.lt(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, g: Lt(b, c)) -> Lt(a, c):
  K.le.lt(a, c, K.le.trans(1n+a, 1n+b, c, K.le.both(a, b, h), K.lt.le(b, c, g)))

def addr.ne(+a: Nat, +n: Nat, +top: Nat, h: Lt(Nat.add(a, n), top)) -> {Nat.is_eq(top, a) == False{} : Bool}:
  eq.flip(False{}, a, top, K.lt.ne(a, top, le.lt.lt(a, Nat.add(a, n), top, K.le.add(a, n), h)))

# LEMMA: an old range stays
def put.old(+live: H.Regions(), +m: Mem(), +k: Nat, +g: Nat, +top: Nat, +n: Nat, r: H.Range, +bs: T.Bytes(), +cs: T.Bytes(), +no: {D.Live(live, k) == None{} : Maybe<&2, H.Backing>}, fine: F.Table.fine(C.Table{live, Nil{}, 0n, 0n, top}), h: Has(live, m, r, bs)) ->
  Has(Tn.Tree.nat.add(~H.Backing, live, k, H.Backing{None{}, g, top, n}), Tn.Tree.nat.add(~T.Bytes(), m, top, cs), r, bs):
  match r h:
    case H.Range{+i, +w, _, +l} Tuple{+a, P4{o, +at, by, size}}:
      Tuple{a, P4{o, Equal.trans(Maybe<&2, H.Backing>, D.Live(Tn.Tree.nat.add(~H.Backing, live, k, H.Backing{None{}, g, top, n}), i), D.Live(live, i), Some{H.Backing{None{}, w, a, l}},
          add.other(live, k, H.Backing{None{}, g, top, n}, i, apart.if(Nat.is_eq(k, i), live, i, k, H.Backing{None{}, w, a, l}, {==}, at, no)), at),
        Equal.trans(Maybe<&2, T.Bytes()>, D.Bytes(Tn.Tree.nat.add(~T.Bytes(), m, top, cs), a), D.Bytes(m, a), Some{bs},
          Tp.get.other(~T.Bytes(), m, top, a, cs, addr.ne(a, l, top, fine.at(live, Nil{}, 0n, 0n, top, i, w, a, l, at, fine))), by), size}}

def grown.old(+t: C.Table, +m: Mem(), +n: Nat, +cs: T.Bytes(), +r: H.Range, +bs: T.Bytes(), +ok: Ok(t), h: Has(C.Table.live(t), m, r, bs)) -> Has(C.Table.live(Issued.t(grown(t, n))), held(m, t, cs), r, bs):
  match t ok:
    case C.Table{+live, Nil{}, +next, +stamp, +top} P3{+fine, +un, +sp}: put.old(live, m, next, stamp, top, n, r, bs, cs, fresh.none(C.Table{live, Nil{}, next, stamp, top}, P3{fine, un, sp}), fine, h)
    case C.Table{+live, Con{+i, +rest}, +next, +stamp, +top} P3{+fine, +un, +sp}: put.old(live, m, i, stamp, top, n, r, bs, cs, fresh.none(C.Table{live, Con{i, rest}, next, stamp, top}, P3{fine, un, sp}), fine, h)

# LEMMA: the new range has its bytes
def grown.new(t: C.Table, +m: Mem(), +n: Nat, +bs: T.Bytes(), size: {Ro.size(bs) == n : Nat}) -> Has(C.Table.live(Issued.t(grown(t, n))), held(m, t, bs), Issued.r(grown(t, n)), bs):
  match t:
    case C.Table{+live, Nil{}, +next, +stamp, +top}: Tuple{top, P4{{==}, Tp.get.same(~H.Backing, live, next, H.Backing{None{}, stamp, top, n}), Tp.get.same(~T.Bytes(), m, top, bs), size}}
    case C.Table{+live, Con{+i, _}, _, +stamp, +top}: Tuple{top, P4{{==}, Tp.get.same(~H.Backing, live, i, H.Backing{None{}, stamp, top, n}), Tp.get.same(~T.Bytes(), m, top, bs), size}}

def grown.at(t: C.Table, -n: Nat) -> {region(Issued.r(grown(t, n))) == fresh(t) : Nat}:
  match t:
    case C.Table{_, Nil{}, _, _, _}: {==}
    case C.Table{_, Con{_, _}, _, _, _}: {==}

# LEMMA: the new range has a place of its own
def grown.apart(+t: C.Table, -m: Mem(), +n: Nat, r: H.Range, -bs: T.Bytes(), ok: Ok(t), h: Has(C.Table.live(t), m, r, bs)) -> {Nat.is_eq(region(Issued.r(grown(t, n))), region(r)) == False{} : Bool}:
  match r h:
    case H.Range{+i, +w, _, +l} Tuple{+a, P4{_, at, _, _}}:
      %Equal.sym(Nat, region(Issued.r(grown(t, n))), fresh(t), grown.at(t, n)) : {Nat.is_eq(_, i) == False{} : Bool}
      apart.if(Nat.is_eq(fresh(t), i), C.Table.live(t), i, fresh(t), H.Backing{None{}, w, a, l}, {==}, at, fresh.none(t, ok))

# Ranges that go
# --------------

def Regions(rs: List<&2, H.Range>) -> List<&2, Nat>:
  match rs:
    case Nil{}: Nil{}
    case Con{r, rest}: Con{region(r), Regions(rest)}

def Distinct(xs: List<&2, Nat>) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{+x, +rest}: K.P2(Out(rest, x), Distinct(rest))

# each range is there
def All(rs: List<&2, H.Range>, +live: H.Regions(), +m: Mem()) -> Data:
  match rs:
    case Nil{}: Unit
    case Con{+r, rest}: K.P2(Ex(T.Bytes(), bs => Has(live, m, r, bs)), All(rest, live, m))

def gone.other(+live: H.Regions(), +k: Nat, +i: Nat, h: {Nat.is_eq(k, i) == False{} : Bool}) -> {D.Live(D.Gone(live, k), i) == D.Live(live, i) : Maybe<&2, H.Backing>}:
  Tp.nat.other(~Maybe<&2, H.Backing>, ~None{}, live, k, i, None{}, h)

def has.gone(+live: H.Regions(), +m: Mem(), +k: Nat, r: H.Range, +bs: T.Bytes(), ne: {Nat.is_eq(k, region(r)) == False{} : Bool}, h: Has(live, m, r, bs)) -> Has(D.Gone(live, k), m, r, bs):
  match r h:
    case H.Range{+i, +w, _, +l} Tuple{+a, P4{o, at, by, size}}: Tuple{a, P4{o, Equal.trans(Maybe<&2, H.Backing>, D.Live(D.Gone(live, k), i), D.Live(live, i), Some{H.Backing{None{}, w, a, l}}, gone.other(live, k, i, ne), at), by, size}}

def all.gone(rs: List<&2, H.Range>, +live: H.Regions(), +m: Mem(), +k: Nat, o: Out(Regions(rs), k), h: All(rs, live, m)) -> All(rs, D.Gone(live, k), m):
  match rs o h:
    case Nil{} _ _: Unit{}
    case Con{+r, +rest} Tuple{ne, os} Tuple{Tuple{+bs, x}, more}: Tuple{Tuple{bs, has.gone(live, m, k, r, bs, eq.flip(False{}, region(r), k, ne), x)}, all.gone(rest, live, m, k, os, more)}

# the regions without the ranges rs, their spare numbers, and the addresses that nobody needs
def left(rs: List<&2, H.Range>, live: H.Regions()) -> H.Regions():
  match rs:
    case Nil{}: live
    case Con{r, rest}: left(rest, D.Gone(live, region(r)))

def spares(rs: List<&2, H.Range>, xs: List<&2, Nat>) -> List<&2, Nat>:
  match rs:
    case Nil{}: xs
    case Con{r, rest}: spares(rest, Con{region(r), xs})

def addr(b: Maybe<&2, H.Backing>) -> Nat:
  match b:
    case Some{H.Backing{_, _, a, _}}: a
    case None{}: 0n

def addrs(rs: List<&2, H.Range>, +live: H.Regions(), ls: List<&2, Nat>) -> List<&2, Nat>:
  match rs:
    case Nil{}: ls
    case Con{+r, rest}: addrs(rest, D.Gone(live, region(r)), Con{addr(D.Live(live, region(r))), ls})

def dropped(t: C.Table, +rs: List<&2, H.Range>) -> C.Table:
  match t:
    case C.Table{live, xs, next, stamp, top}: C.Table{left(rs, live), spares(rs, xs), next, stamp, top}

def freed(rs: List<&2, H.Range>, t: C.Table, m: Mem()) -> Mem():
  C.Tree.release(~T.Bytes(), addrs(rs, C.Table.live(t), Nil{}), m)

def Mc() -> Data:
  Maybe<&2, C.Changed>

def drop.one(+live: H.Regions(), +xs: List<&2, Nat>, +next: Nat, +stamp: Nat, +top: Nat, +ls: List<&2, Nat>, +i: Nat, +g: Nat, +a: Nat, +n: Nat, at: {D.Live(live, i) == Some{H.Backing{None{}, g, a, n}} : Maybe<&2, H.Backing>}) ->
  {C.Changed.drop(C.Changed{C.Table{live, xs, next, stamp, top}, ls}, i, g, n, D.Live(live, i)) == Some{C.Changed{C.Table{D.Gone(live, i), Con{i, xs}, next, stamp, top}, Con{addr(D.Live(live, i)), ls}}} : Mc()}:
  %Equal.sym(Maybe<&2, H.Backing>, D.Live(live, i), Some{H.Backing{None{}, g, a, n}}, at) :
    {C.Changed.drop(C.Changed{C.Table{live, xs, next, stamp, top}, ls}, i, g, n, _) == Some{C.Changed{C.Table{D.Gone(live, i), Con{i, xs}, next, stamp, top}, Con{addr(_), ls}}} : Mc()}
  %Equal.sym(Bool, Nat.is_eq(g, g), True{}, K.eq.refl(g)) :
    {Bool.pick(Mc(), _ && Nat.is_eq(n, n), Some{C.Changed{C.Table{D.Gone(live, i), Con{i, xs}, next, stamp, top}, Con{a, ls}}}, None{}) == Some{C.Changed{C.Table{D.Gone(live, i), Con{i, xs}, next, stamp, top}, Con{a, ls}}} : Mc()}
  %Equal.sym(Bool, Nat.is_eq(n, n), True{}, K.eq.refl(n)) :
    {Bool.pick(Mc(), True{} && _, Some{C.Changed{C.Table{D.Gone(live, i), Con{i, xs}, next, stamp, top}, Con{a, ls}}}, None{}) == Some{C.Changed{C.Table{D.Gone(live, i), Con{i, xs}, next, stamp, top}, Con{a, ls}}} : Mc()}
  {==}

def apply.is(rs: List<&2, H.Range>, +live: H.Regions(), +m: Mem(), +xs: List<&2, Nat>, +next: Nat, +stamp: Nat, +top: Nat, +ls: List<&2, Nat>, ds: Distinct(Regions(rs)), hs: All(rs, live, m)) ->
  {C.Changed.apply(rs, Some{C.Changed{C.Table{live, xs, next, stamp, top}, ls}}) == Some{C.Changed{C.Table{left(rs, live), spares(rs, xs), next, stamp, top}, addrs(rs, live, ls)}} : Mc()}:
  match rs ds hs:
    case Nil{} _ _: {==}
    case Con{H.Range{+i, +g, +o, +n}, +rest} Tuple{+out, more} Tuple{Tuple{+bs, Tuple{+a, P4{eo, +at, _, _}}}, all}:
      %Equal.sym(Nat, o, 0n, eo) : {C.Changed.apply(Con{H.Range{i, g, _, n}, rest}, Some{C.Changed{C.Table{live, xs, next, stamp, top}, ls}}) == Some{C.Changed{C.Table{left(rest, D.Gone(live, i)), spares(rest, Con{i, xs}), next, stamp, top}, addrs(rest, D.Gone(live, i), Con{addr(D.Live(live, i)), ls})}} : Mc()}
      Equal.trans(Mc(), C.Changed.apply(rest, C.Changed.drop(C.Changed{C.Table{live, xs, next, stamp, top}, ls}, i, g, n, D.Live(live, i))),
        C.Changed.apply(rest, Some{C.Changed{C.Table{D.Gone(live, i), Con{i, xs}, next, stamp, top}, Con{addr(D.Live(live, i)), ls}}}),
        Some{C.Changed{C.Table{left(rest, D.Gone(live, i)), spares(rest, Con{i, xs}), next, stamp, top}, addrs(rest, D.Gone(live, i), Con{addr(D.Live(live, i)), ls})}},
        Equal.cong(Mc(), Mc(), z => C.Changed.apply(rest, z), C.Changed.drop(C.Changed{C.Table{live, xs, next, stamp, top}, ls}, i, g, n, D.Live(live, i)), Some{C.Changed{C.Table{D.Gone(live, i), Con{i, xs}, next, stamp, top}, Con{addr(D.Live(live, i)), ls}}}, drop.one(live, xs, next, stamp, top, ls, i, g, a, n, at)),
        apply.is(rest, D.Gone(live, i), m, Con{i, xs}, next, stamp, top, Con{addr(D.Live(live, i)), ls}, more, all.gone(rest, live, m, i, out, all)))

# LEMMA: ranges with places of their own can go together
def change.is(t: C.Table, +m: Mem(), +rs: List<&2, H.Range>, ds: Distinct(Regions(rs)), hs: All(rs, C.Table.live(t), m)) ->
  {C.Table.change(t, H.Change{Nil{}, rs}) == Some{C.Changed{dropped(t, rs), addrs(rs, C.Table.live(t), Nil{})}} : Mc()}:
  match t:
    case C.Table{+live, +xs, +next, +stamp, +top}: apply.is(rs, live, m, xs, next, stamp, top, Nil{}, ds, hs)

# what stays
# ----------

def left.other(rs: List<&2, H.Range>, +live: H.Regions(), +i: Nat, o: Out(Regions(rs), i)) -> {D.Live(left(rs, live), i) == D.Live(live, i) : Maybe<&2, H.Backing>}:
  match rs o:
    case Nil{} _: {==}
    case Con{+r, +rest} Tuple{ne, more}: Equal.trans(Maybe<&2, H.Backing>, D.Live(left(rest, D.Gone(live, region(r))), i), D.Live(D.Gone(live, region(r)), i), D.Live(live, i), left.other(rest, D.Gone(live, region(r)), i, more), gone.other(live, region(r), i, ne))

def spare.drop(rs: List<&2, H.Range>, +live: H.Regions(), +m: Mem(), +xs: List<&2, Nat>, +next: Nat, +un: Ta.All(H.Backing, live, i => b => Under(next, i, b)), +sp: Spare(xs, live, next), ds: Distinct(Regions(rs)), hs: All(rs, live, m)) ->
  K.P2(Ta.All(H.Backing, left(rs, live), i => b => Under(next, i, b)), Spare(spares(rs, xs), left(rs, live), next)):
  match rs ds hs:
    case Nil{} _ _: Tuple{un, sp}
    case Con{H.Range{+i, +g, +o, +n}, +rest} Tuple{+out, more} Tuple{Tuple{+bs, Tuple{+a, P4{_, +at, _, _}}}, all}:
      spare.drop(rest, D.Gone(live, i), m, Con{i, xs}, next, Ta.set.all(~H.Backing, live, i => b => Under(next, i, b), i, None{}, Unit{}, un),
        Tuple{P3{K.p2.fst(Lt(i, next), {None{} == None{} : Maybe<&2, Nat>}, D.one.at(live, i, i => b => Under(next, i, b), H.Backing{None{}, g, a, n}, at, un)), Tp.nat.same(~Maybe<&2, H.Backing>, ~None{}, live, i, None{}), spare.out(xs, live, next, i, H.Backing{None{}, g, a, n}, at, sp)}, spare.gone(xs, live, next, i, sp)},
        more, all.gone(rest, live, m, i, out, all))

def fine.drop(+t: C.Table, +m: Mem(), +rs: List<&2, H.Range>, fine: F.Table.fine(t), ds: Distinct(Regions(rs)), hs: All(rs, C.Table.live(t), m)) ->
  K.P2(F.Table.fine(dropped(t, rs)), D.Frees(addrs(rs, C.Table.live(t), Nil{}), C.Table.live(dropped(t, rs)))):
  %change.is(t, m, rs, ds, hs) : D.Changed.fine(_)
  D.change.fine(t, H.Change{Nil{}, rs}, fine)

# LEMMA
def dropped.ok(t: C.Table, +m: Mem(), +rs: List<&2, H.Range>, ok: Ok(t), +ds: Distinct(Regions(rs)), +hs: All(rs, C.Table.live(t), m)) -> Ok(dropped(t, rs)):
  match t ok:
    case C.Table{+live, +xs, +next, +stamp, +top} P3{fine, un, sp}:
      +p: K.P2(Ta.All(H.Backing, left(rs, live), i => b => Under(next, i, b)), Spare(spares(rs, xs), left(rs, live), next)) = spare.drop(rs, live, m, xs, next, un, sp, ds, hs)
      P3{K.p2.fst(F.Table.fine(C.Table{left(rs, live), spares(rs, xs), next, stamp, top}), D.Frees(addrs(rs, live, Nil{}), left(rs, live)), fine.drop(C.Table{live, xs, next, stamp, top}, m, rs, fine, ds, hs)),
        K.p2.fst(Ta.All(H.Backing, left(rs, live), i => b => Under(next, i, b)), Spare(spares(rs, xs), left(rs, live), next), p), K.p2.snd(Ta.All(H.Backing, left(rs, live), i => b => Under(next, i, b)), Spare(spares(rs, xs), left(rs, live), next), p)}

def dropped.live(t: C.Table, -rs: List<&2, H.Range>) -> {C.Table.live(dropped(t, rs)) == left(rs, C.Table.live(t)) : H.Regions()}:
  match t:
    case C.Table{_, _, _, _, _}: {==}

def Ok.fine(t: C.Table, h: Ok(t)) -> F.Table.fine(t):
  match t h:
    case C.Table{_, _, _, _, _} P3{fine, _, _}: fine

# LEMMA: a range with another place stays
def dropped.old(+t: C.Table, +m: Mem(), +rs: List<&2, H.Range>, q: H.Range, +bs: T.Bytes(), ok: Ok(t), +ds: Distinct(Regions(rs)), +hs: All(rs, C.Table.live(t), m), +out: Out(Regions(rs), region(q)), h: Has(C.Table.live(t), m, q, bs)) ->
  Has(C.Table.live(dropped(t, rs)), freed(rs, t, m), q, bs):
  match q h:
    case H.Range{+i, +w, _, +l} Tuple{+a, P4{o, +at, by, size}}:
      +now: {D.Live(C.Table.live(dropped(t, rs)), i) == Some{H.Backing{None{}, w, a, l}} : Maybe<&2, H.Backing>} =
        (%Equal.sym(H.Regions(), C.Table.live(dropped(t, rs)), left(rs, C.Table.live(t)), dropped.live(t, rs)) : {D.Live(_, i) == Some{H.Backing{None{}, w, a, l}} : Maybe<&2, H.Backing>};
          Equal.trans(Maybe<&2, H.Backing>, D.Live(left(rs, C.Table.live(t)), i), D.Live(C.Table.live(t), i), Some{H.Backing{None{}, w, a, l}}, left.other(rs, C.Table.live(t), i, out), at))
      Tuple{a, P4{o, now, Equal.trans(Maybe<&2, T.Bytes()>, D.Bytes(freed(rs, t, m), a), D.Bytes(m, a), Some{bs}, D.release.is(addrs(rs, C.Table.live(t), Nil{}), m, a,
          (%K.add.zero(a) : D.Misses(addrs(rs, C.Table.live(t), Nil{}), _);
            D.misses(addrs(rs, C.Table.live(t), Nil{}), C.Table.live(dropped(t, rs)), i, w, a, l, 0n, now, K.le.of_zero(l),
              K.p2.snd(F.Table.fine(dropped(t, rs)), D.Frees(addrs(rs, C.Table.live(t), Nil{}), C.Table.live(dropped(t, rs))), fine.drop(t, m, rs, Ok.fine(t, ok), ds, hs))))), by), size}}

# No machine lent a range
# -----------------------

def Up.free(c: Up, i: Nat, v: H.Backing) -> Data:
  Co.Free(i, v)

def free.one(+c: Up, +i: Nat, +v: H.Backing, at: {Tn.Tree.nat.get(~H.Backing, Up.tree(c), i) == Some{v} : Maybe<&2, H.Backing>}, h: Up.old(c, i, v)) -> Up.free(c, i, v):
  match c:
    case Up{_, +n}: K.p2.snd(Lt(i, n), Co.Free(i, v), h)

# LEMMA
def ok.free(t: C.Table, h: Ok(t)) -> Ta.All(H.Backing, C.Table.live(t), Co.Free):
  match t h:
    case C.Table{+live, _, +next, _, _} P3{_, un, _}: Tg.map.got(~H.Backing, ~Up, ~Up.tree, ~(c => i => v => Up.old(c, i, v)), ~(c => i => v => Up.free(c, i, v)), ~free.one, Up{live, next}, un)
