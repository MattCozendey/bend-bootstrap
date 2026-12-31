import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/drops.bend as D
import ../../Machine/proofs/areas.bend as Ar
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_leave.bend as Lv

# The 8 places for entries, out of the state
# ===========================================
#
# The code looks at all 8 places (Late, Drops). The state speaks only of those in use: the own work (S.Own.at) and the offers (S.Offers.at), at most 8 together. Here are all 8, those of the state first.

# the words of an offer
def Entry.one(e: S.Entry) -> Lv.One:
  match e:
    case S.Entry{id, _, p, _}:
      Lv.One{0, 0, S.Bytes(id), S.Phase.number(p)}
    case S.Entry.closed{_, _}:
      Lv.One{0, 0, 0, 4}

def Entries.ones(es: List<&2, S.Entry>) -> Lv.Ones():
  match es:
    case Nil{}:
      Nil{}
    case Con{e, rest}:
      Con{Entry.one(e), Entries.ones(rest)}

# the own work first
def Ones(own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>) -> Lv.Ones():
  match own:
    case None{}:
      Entries.ones(es)
    case Some{S.Own{id, _, _}}:
      Con{Lv.One{0, 0, S.Bytes(id), 3}, Entries.ones(es)}

def Count(+ws: Lv.Ones()) -> Nat:
  List.length(&2, Lv.One, ws)

# STATEMENT. k: how many are in use; the other 8 - k places have some words
def Places.law() -> Type:
  @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+v: Mm.Buffers -> @+own: Maybe<&2, S.Own> -> @+es: List<&2, S.Entry> -> Sw.Small(two) -> S.View.of(bs, l, two, v) -> S.Own.at(own, v, two) -> S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))) ->
    Gc.Le(Nat.add(S.Own.count(own), List.length(&2, S.Entry, es)), 8n) ->
      Hp.Ex(Lv.Ones(), ds => Gc.And({Count(List.append(&2, Lv.One, Ones(own, es), ds)) == 8n : Nat}, Lv.Entries.at(List.append(&2, Lv.One, Ones(own, es), ds), v, two, 0n)))

# Places that nobody uses
# -----------------------

def rest.more(+v: Mm.Buffers, +two: Nat, +i: Nat, +p: Nat, a: Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(Nat.add(64n, i)), x)>, b: Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(Nat.add(65n, i)), x)>, h: Hp.Ex(Lv.Ones(), ds => Gc.And({Count(ds) == p : Nat}, Lv.Entries.at(ds, v, two, 2n+i)))) ->
    Hp.Ex(Lv.Ones(), ds => Gc.And({Count(ds) == 1n+p : Nat}, Lv.Entries.at(ds, v, two, i))):
  match a b h:
    case Tuple{+x, +hx} Tuple{+y, +hy} Tuple{+ds, (+n, +at)}:
      (Con{Lv.One{0, 0, x, y}, ds}, (Equal.cong(Nat, Nat, m => 1n+m, Count(ds), p, n), ((hx, hy), at)))

# n places from the word i on
def rest(n: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +i: Nat, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +h: Li.Le(Nat.add(Nat.double(n), i), 64n)) -> Hp.Ex(Lv.Ones(), ds => Gc.And({Count(ds) == n : Nat}, Lv.Entries.at(ds, v, two, i))):
  match n:
    case 0n:
      (Nil{}, ({==}, Unit{}))
    case 1n+(+p):
      +d = Nat.double(p)
      +h1 = {Li.lin([d, i], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.k{64n}}], Li.Ex.add{Li.Ex.k{65n}, Li.Ex.v{1n}}, Li.Ex.k{128n}, {==}, (h, {==})) : Li.Le(1n+Nat.add(64n, i), 128n)}
      +h2 = {Li.lin([d, i], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.k{64n}}], Li.Ex.add{Li.Ex.k{66n}, Li.Ex.v{1n}}, Li.Ex.k{128n}, {==}, (h, {==})) : Li.Le(1n+Nat.add(65n, i), 128n)}
      +h3 = {Li.lin([d, i], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.k{64n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}, Li.Ex.k{64n}, {==}, (h, {==})) : Li.Le(Nat.add(d, 2n+i), 64n)}
      rest.more(v, two, i, p, Ln.there(bs, two, l, v, Nat.add(64n, i), h1, sm, vw), Ln.there(bs, two, l, v, Nat.add(65n, i), h2, sm, vw), rest(p, bs, two, l, v, 2n+i, sm, vw, h3))

# Those of the state
# ------------------

def inc(+n: Nat) -> {U32.inc(Gr.U(n)) == Gr.U(1n+n) : U32}:
  %N.u32.from(n) : {U32.inc(_) == Gr.U(1n+n) : U32}
  N.u32.from(1n+n)

def twice(+n: Nat) -> {U32.add(Gr.U(n), 2) == Gr.U(2n+n) : U32}:
  %K.add.comm(n, 2n) : {U32.add(Gr.U(n), 2) == Gr.U(_) : U32}
  Equal.sym(U32, Gr.U(Nat.add(n, 2n)), U32.add(Gr.U(n), 2), Gr.nat(n, 2n))

def one(+v: Mm.Buffers, +two: Nat, +i: Nat, +x: U32, +y: U32, h: Gc.And(S.Link.is(v, two, Gr.U(Nat.add(64n, i)), x), S.Link.is(v, two, U32.inc(Gr.U(Nat.add(64n, i))), y))) -> Gc.And(S.Link.is(v, two, Gr.U(Nat.add(64n, i)), x), S.Link.is(v, two, Gr.U(Nat.add(65n, i)), y)):
  match h:
    case (a, b):
      (a, (%inc(Nat.add(64n, i)) : S.Link.is(v, two, _, y); b))

def offers(es: List<&2, S.Entry>, +v: Mm.Buffers, +two: Nat, +i: Nat, h: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, i)))) -> Lv.Entries.at(Entries.ones(es), v, two, i):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} Tuple{a, more}:
      (one(v, two, i, 0, 4, a), offers(rest, v, two, 2n+i, (%twice(Nat.add(64n, i)) : S.Offers.at(rest, v, two, _); more)))
    case Con{S.Entry{+id, _, +p, _}, +rest} Tuple{a, more}:
      (one(v, two, i, S.Bytes(id), S.Phase.number(p), a), offers(rest, v, two, 2n+i, (%twice(Nat.add(64n, i)) : S.Offers.at(rest, v, two, _); more)))

def all(own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +v: Mm.Buffers, +two: Nat, ho: S.Own.at(own, v, two), h: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))))) -> Lv.Entries.at(Ones(own, es), v, two, 0n):
  match own ho h:
    case None{} _ h:
      offers(es, v, two, 0n, h)
    case Some{S.Own{+id, _, _}} Tuple{a, (b, _)} h:
      ((a, b), offers(es, v, two, 2n, h))

def ones.count(es: List<&2, S.Entry>) -> {Count(Entries.ones(es)) == List.length(&2, S.Entry, es) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      Equal.cong(Nat, Nat, m => 1n+m, Count(Entries.ones(rest)), List.length(&2, S.Entry, rest), ones.count(rest))

def count(own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>) -> {Count(Ones(own, es)) == Nat.add(S.Own.count(own), List.length(&2, S.Entry, es)) : Nat}:
  match own:
    case None{}:
      ones.count(es)
    case Some{S.Own{_, _, _}}:
      Equal.cong(Nat, Nat, m => 1n+m, Count(Entries.ones(es)), List.length(&2, S.Entry, es), ones.count(es))

# Both
# ----

def cat(ws: Lv.Ones(), +ds: Lv.Ones(), +v: Mm.Buffers, +two: Nat, +i: Nat, h: Lv.Entries.at(ws, v, two, i), g: Lv.Entries.at(ds, v, two, Nat.add(Nat.double(Count(ws)), i))) -> Lv.Entries.at(List.append(&2, Lv.One, ws, ds), v, two, i):
  match ws h g:
    case Nil{} _ g:
      g
    case Con{Lv.One{+l, +hh, +r, +p}, +more} Tuple{a, h} g:
      (a, cat(more, ds, v, two, 2n+i, h, (%Li.lineq([Nat.double(Count(more)), i], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}, {==}) : Lv.Entries.at(ds, v, two, _); g)))

def cat.count(ws: Lv.Ones(), +ds: Lv.Ones()) -> {Count(List.append(&2, Lv.One, ws, ds)) == Nat.add(Count(ws), Count(ds)) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{Lv.One{+l, +h, +r, +p}, +more}:
      Equal.cong(Nat, Nat, m => 1n+m, Count(List.append(&2, Lv.One, more, ds)), Nat.add(Count(more), Count(ds)), cat.count(more, ds))

def filled(+ws: Lv.Ones(), +v: Mm.Buffers, +two: Nat, +k: Nat, +hk: {Nat.add(Count(ws), k) == 8n : Nat}, +at: Lv.Entries.at(ws, v, two, 0n), h: Hp.Ex(Lv.Ones(), ds => Gc.And({Count(ds) == k : Nat}, Lv.Entries.at(ds, v, two, Nat.add(Nat.double(Count(ws)), 0n))))) ->
    Hp.Ex(Lv.Ones(), ds => Gc.And({Count(List.append(&2, Lv.One, ws, ds)) == 8n : Nat}, Lv.Entries.at(List.append(&2, Lv.One, ws, ds), v, two, 0n))):
  match h:
    case (+ds, (+n, +g)):
      (ds, (Equal.trans(Nat, Count(List.append(&2, Lv.One, ws, ds)), Nat.add(Count(ws), Count(ds)), 8n, cat.count(ws, ds), (%Equal.sym(Nat, Count(ds), k, n) : {Nat.add(Count(ws), _) == 8n : Nat}; hk)), cat(ws, ds, v, two, 0n, at, g)))

def some.next(+p: Nat, +q: Nat, h: Sigma<&2, &2, Nat, k => {Nat.add(p, k) == q : Nat}>) -> Sigma<&2, &2, Nat, k => {Nat.add(1n+p, k) == 1n+q : Nat}>:
  match h:
    case (+k, +e):
      (k, Equal.cong(Nat, Nat, m => 1n+m, Nat.add(p, k), q, e))

def double.eight(+c: Nat, +k: Nat, e: {Nat.add(c, k) == 8n : Nat}) -> {Nat.add(Nat.double(c), Nat.double(k)) == 16n : Nat}:
  Equal.trans(Nat, Nat.add(Nat.double(c), Nat.double(k)), Nat.double(Nat.add(c, k)), 16n, Li.eq([c, k], [], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.v{1n}}}, Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}, {==}), Equal.cong(Nat, Nat, m => Nat.double(m), Nat.add(c, k), 8n, e))

def room(+c: Nat, +k: Nat, +e: {Nat.add(c, k) == 8n : Nat}) -> Li.Le(Nat.add(Nat.double(k), Nat.add(Nat.double(c), 0n)), 64n):
  %Equal.sym(Nat, Nat.add(Nat.double(c), 0n), Nat.double(c), K.add.zero(Nat.double(c))) : Li.Le(Nat.add(Nat.double(k), _), 64n)
  %K.add.comm(Nat.double(c), Nat.double(k)) : Li.Le(_, 64n)
  %Equal.sym(Nat, Nat.add(Nat.double(c), Nat.double(k)), 16n, double.eight(c, k, e)) : Li.Le(_, 64n)
  {==}

def some.more(n: Nat, +m: Nat, h: Li.Le(n, m)) -> Sigma<&2, &2, Nat, k => {Nat.add(n, k) == m : Nat}>:
  match n m:
    case 0n +m:
      (m, {==})
    case 1n+_ 0n:
      K.ff((Sigma<&2, &2, Nat, k => {Nat.add(n, k) == 0n : Nat}>), h)
    case 1n+(+p) 1n+(+q):
      some.next(p, q, some.more(p, q, h))

def of.view(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +ws: Lv.Ones(), +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +at: Lv.Entries.at(ws, v, two, 0n), h: Sigma<&2, &2, Nat, k => {Nat.add(Count(ws), k) == 8n : Nat}>) ->
    Hp.Ex(Lv.Ones(), ds => Gc.And({Count(List.append(&2, Lv.One, ws, ds)) == 8n : Nat}, Lv.Entries.at(List.append(&2, Lv.One, ws, ds), v, two, 0n))):
  match h:
    case (+k, +e):
      +c = Count(ws)
      filled(ws, v, two, k, e, at, rest(k, bs, two, l, v, Nat.add(Nat.double(c), 0n), sm, vw, room(c, k, e)))

def places() -> Places.law():
  +bs => +two => +l => +v => +own => +es => +sm => +vw => +ho => +h => +le =>
    of.view(bs, two, l, v, Ones(own, es), sm, vw, all(own, es, v, two, ho, h), some.more(Count(Ones(own, es)), 8n, (%Equal.sym(Nat, Count(Ones(own, es)), Nat.add(S.Own.count(own), List.length(&2, S.Entry, es)), count(own, es)) : Li.Le(_, 8n); le)))

# In the form of Drops
# --------------------

def Slots.of(ws: Lv.Ones()) -> D.Slots():
  match ws:
    case Nil{}:
      Nil{}
    case Con{Lv.One{_, _, r, p}, rest}:
      Con{D.Slot{r, p}, Slots.of(rest)}

# the same words, said as ../../Machine/proofs/drops.bend has them
def slots(ws: Lv.Ones(), +v: Mm.Buffers, +two: Nat, n: {Nat.is_eq(Count(ws), 8n) == True{} : Bool}, h: Lv.Entries.at(ws, v, two, 0n)) -> D.Slots.at(Slots.of(ws), 0, v, Gr.U(Sl.Slice.links(two))):
  match ws n h:
    case Nil{} n h:
      K.ff(D.Slots.at(Slots.of(Nil{}), 0, v, Gr.U(Sl.Slice.links(two))), n)
    case Con{Lv.One{+l0, +h0, +r0, +p0}, Nil{}} n h:
      K.ff(D.Slots.at(Slots.of(Con{Lv.One{l0, h0, r0, p0}, Nil{}}), 0, v, Gr.U(Sl.Slice.links(two))), n)
    case Con{Lv.One{+l0, +h0, +r0, +p0}, Con{Lv.One{+l1, +h1, +r1, +p1}, Nil{}}} n h:
      K.ff(D.Slots.at(Slots.of(Con{Lv.One{l0, h0, r0, p0}, Con{Lv.One{l1, h1, r1, p1}, Nil{}}}), 0, v, Gr.U(Sl.Slice.links(two))), n)
    case Con{Lv.One{+l0, +h0, +r0, +p0}, Con{Lv.One{+l1, +h1, +r1, +p1}, Con{Lv.One{+l2, +h2, +r2, +p2}, Nil{}}}} n h:
      K.ff(D.Slots.at(Slots.of(Con{Lv.One{l0, h0, r0, p0}, Con{Lv.One{l1, h1, r1, p1}, Con{Lv.One{l2, h2, r2, p2}, Nil{}}}}), 0, v, Gr.U(Sl.Slice.links(two))), n)
    case Con{Lv.One{+l0, +h0, +r0, +p0}, Con{Lv.One{+l1, +h1, +r1, +p1}, Con{Lv.One{+l2, +h2, +r2, +p2}, Con{Lv.One{+l3, +h3, +r3, +p3}, Nil{}}}}} n h:
      K.ff(D.Slots.at(Slots.of(Con{Lv.One{l0, h0, r0, p0}, Con{Lv.One{l1, h1, r1, p1}, Con{Lv.One{l2, h2, r2, p2}, Con{Lv.One{l3, h3, r3, p3}, Nil{}}}}}), 0, v, Gr.U(Sl.Slice.links(two))), n)
    case Con{Lv.One{+l0, +h0, +r0, +p0}, Con{Lv.One{+l1, +h1, +r1, +p1}, Con{Lv.One{+l2, +h2, +r2, +p2}, Con{Lv.One{+l3, +h3, +r3, +p3}, Con{Lv.One{+l4, +h4, +r4, +p4}, Nil{}}}}}} n h:
      K.ff(D.Slots.at(Slots.of(Con{Lv.One{l0, h0, r0, p0}, Con{Lv.One{l1, h1, r1, p1}, Con{Lv.One{l2, h2, r2, p2}, Con{Lv.One{l3, h3, r3, p3}, Con{Lv.One{l4, h4, r4, p4}, Nil{}}}}}}), 0, v, Gr.U(Sl.Slice.links(two))), n)
    case Con{Lv.One{+l0, +h0, +r0, +p0}, Con{Lv.One{+l1, +h1, +r1, +p1}, Con{Lv.One{+l2, +h2, +r2, +p2}, Con{Lv.One{+l3, +h3, +r3, +p3}, Con{Lv.One{+l4, +h4, +r4, +p4}, Con{Lv.One{+l5, +h5, +r5, +p5}, Nil{}}}}}}} n h:
      K.ff(D.Slots.at(Slots.of(Con{Lv.One{l0, h0, r0, p0}, Con{Lv.One{l1, h1, r1, p1}, Con{Lv.One{l2, h2, r2, p2}, Con{Lv.One{l3, h3, r3, p3}, Con{Lv.One{l4, h4, r4, p4}, Con{Lv.One{l5, h5, r5, p5}, Nil{}}}}}}}), 0, v, Gr.U(Sl.Slice.links(two))), n)
    case Con{Lv.One{+l0, +h0, +r0, +p0}, Con{Lv.One{+l1, +h1, +r1, +p1}, Con{Lv.One{+l2, +h2, +r2, +p2}, Con{Lv.One{+l3, +h3, +r3, +p3}, Con{Lv.One{+l4, +h4, +r4, +p4}, Con{Lv.One{+l5, +h5, +r5, +p5}, Con{Lv.One{+l6, +h6, +r6, +p6}, Nil{}}}}}}}} n h:
      K.ff(D.Slots.at(Slots.of(Con{Lv.One{l0, h0, r0, p0}, Con{Lv.One{l1, h1, r1, p1}, Con{Lv.One{l2, h2, r2, p2}, Con{Lv.One{l3, h3, r3, p3}, Con{Lv.One{l4, h4, r4, p4}, Con{Lv.One{l5, h5, r5, p5}, Con{Lv.One{l6, h6, r6, p6}, Nil{}}}}}}}}), 0, v, Gr.U(Sl.Slice.links(two))), n)
    case Con{Lv.One{+l0, +h0, +r0, +p0}, Con{Lv.One{+l1, +h1, +r1, +p1}, Con{Lv.One{+l2, +h2, +r2, +p2}, Con{Lv.One{+l3, +h3, +r3, +p3}, Con{Lv.One{+l4, +h4, +r4, +p4}, Con{Lv.One{+l5, +h5, +r5, +p5}, Con{Lv.One{+l6, +h6, +r6, +p6}, Con{Lv.One{+l7, +h7, +r7, +p7}, Con{Lv.One{+l8, +h8, +r8, +p8}, +more}}}}}}}}} n h:
      K.ff(D.Slots.at(Slots.of(Con{Lv.One{l0, h0, r0, p0}, Con{Lv.One{l1, h1, r1, p1}, Con{Lv.One{l2, h2, r2, p2}, Con{Lv.One{l3, h3, r3, p3}, Con{Lv.One{l4, h4, r4, p4}, Con{Lv.One{l5, h5, r5, p5}, Con{Lv.One{l6, h6, r6, p6}, Con{Lv.One{l7, h7, r7, p7}, Con{Lv.One{l8, h8, r8, p8}, more}}}}}}}}}), 0, v, Gr.U(Sl.Slice.links(two))), n)
    case Con{Lv.One{+l0, +h0, +r0, +p0}, Con{Lv.One{+l1, +h1, +r1, +p1}, Con{Lv.One{+l2, +h2, +r2, +p2}, Con{Lv.One{+l3, +h3, +r3, +p3}, Con{Lv.One{+l4, +h4, +r4, +p4}, Con{Lv.One{+l5, +h5, +r5, +p5}, Con{Lv.One{+l6, +h6, +r6, +p6}, Con{Lv.One{+l7, +h7, +r7, +p7}, Nil{}}}}}}}}} n h:
      h

def slots.count(ws: Lv.Ones()) -> {List.length(&2, D.Slot, Slots.of(ws)) == Count(ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{Lv.One{+l, +h, +r, +p}, +rest}:
      Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, D.Slot, Slots.of(rest)), Count(rest), slots.count(rest))

# In the form of Late
# -------------------

# the frame of the entry n is l, h: S.Own.at and S.Offers.at do not speak of it, but Late.law asks for it
def Framed(ws: Lv.Ones(), n: Nat, +l: U32, +h: U32) -> Lv.Ones():
  match ws n:
    case Nil{} _:
      Nil{}
    case Con{Lv.One{_, _, r, p}, rest} 0n:
      Con{Lv.One{l, h, r, p}, rest}
    case Con{x, rest} 1n+m:
      Con{x, Framed(rest, m, l, h)}

def framed(ws: Lv.Ones(), n: Nat, +l: U32, +h: U32, +v: Mm.Buffers, +two: Nat, +i: Nat, a: Lv.Entries.at(ws, v, two, i)) -> Lv.Entries.at(Framed(ws, n, l, h), v, two, i):
  match ws n a:
    case Nil{} _ _:
      Unit{}
    case Con{Lv.One{+l0, +h0, +r, +p}, +rest} 0n a:
      a
    case Con{Lv.One{+l0, +h0, +r, +p}, +rest} 1n+m Tuple{b, more}:
      (b, framed(rest, m, l, h, v, two, 2n+i, more))

def framed.count(ws: Lv.Ones(), n: Nat, +l: U32, +h: U32) -> {Count(Framed(ws, n, l, h)) == Count(ws) : Nat}:
  match ws n:
    case Nil{} _:
      {==}
    case Con{Lv.One{+l0, +h0, +r, +p}, +rest} 0n:
      {==}
    case Con{Lv.One{+l0, +h0, +r, +p}, +rest} 1n+(+m):
      Equal.cong(Nat, Nat, k => 1n+k, Count(Framed(rest, m, l, h)), Count(rest), framed.count(rest, m, l, h))
