# roles: from the end of a step of a main to its pulse
# ====================================================
#
# How a step of a main ends (Main.ends of steps.bend) is a right pulse for the host (Pulse.is_right of role.bend). The size of a message has a bound that only
# the memory gives: at most 64 blocks, each one inside the memory.

import Base
import ../../target.bend as T
import ../../outcome.bend as Oc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/run_input.bend as Ri
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Wasm/Link/proofs/turn_get.bend as Tg
import ../../../Wasm/tuning.bend as Tune
import ../worker.bend as Wo
import ./talk_held.bend as Th
import ./state.bend as Sa
import ./goes_map.bend as Gm
import ./work_near.bend as Ne
import ./main_end_spec.bend as Me
import ./main_paid.bend as Pd
import ./steps.bend as Sp

# Bytes in the memory
# -------------------

# how many bytes a memory of so many pages has
def Bytes(+pages: Nat) -> Nat:
  Nat.mul(Nat.mul(pages, Nt.Page.words()), 8n)

def State.pages(s: Nt.State) -> Nat:
  match s:
    case Nt.State{_, _, pages, _, _}: pages

def Cell.pages(x: Sa.Cell) -> Nat:
  match x:
    case Sa.Cell{_, s}: State.pages(s)

def bytes.most(n: Nat) -> Gc.Le(n, Nat.mul(Nt.Byte.words(n), 8n)):
  match n:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n+(+p): bytes.most(p)

def bytes.in(+n: Nat, +pages: Nat, +h: Gc.Le(Nt.Byte.words(n), Nat.mul(pages, Nt.Page.words()))) -> Gc.Le(n, Bytes(pages)):
  K.le.trans(n, Nat.mul(Nt.Byte.words(n), 8n), Bytes(pages), bytes.most(n), Ne.mul.up(Nt.Byte.words(n), Nat.mul(pages, Nt.Page.words()), 8n, h))

def read.ok(b: Bool, +y: Maybe<&2, T.Bytes()>, +bs: T.Bytes(), e: {Nt.State.read.if(b, y) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {b == True{} : Bool}:
  match b e:
    case True{} _: {==}
    case False{} e1: K.none.some(T.Bytes(), {False{} == True{} : Bool}, bs, e1)

def read.is(b: Bool, +y: Maybe<&2, T.Bytes()>, +bs: T.Bytes(), e: {Nt.State.read.if(b, y) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {y == Some{bs} : Maybe<&2, T.Bytes()>}:
  match b e:
    case True{} e1: e1
    case False{} e1: K.none.some(T.Bytes(), {y == Some{bs} : Maybe<&2, T.Bytes()>}, bs, e1)

# what a role reads is in its memory
def cell.few(x: Sa.Cell, +a: Nat, +n: Nat, +bs: T.Bytes(), e: {Sa.Cell.read(x, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}, +pages: Nat, p: {Cell.pages(x) == pages : Nat}) -> Gc.Le(n, Bytes(pages)):
  match x e p:
    case Sa.Cell{+pr, Nt.State{+m, +gs, +pg, +max, +oks}} +e1 +p1:
      %p1 : Gc.Le(n, Bytes(_))
      K.le.trans(n, Nat.add(a, n), Bytes(pg), L.le.up(a, n), bytes.in(Nat.add(a, n), pg, read.ok(Nat.is_le(Nt.Byte.words(Nat.add(a, n)), Nat.mul(pg, Nt.Page.words())), Nt.Mem.bytes(n, a, 0n, m, pg), bs, e1)))

def len.next(+k: Nat, -x: Maybe<&2, Nt.Wd>, -y: Maybe<&2, T.Bytes()>, -bs: T.Bytes(), j: Tg.Joined(x, y, bs), ih: @+rest: T.Bytes() -> {y == Some{rest} : Maybe<&2, T.Bytes()>} -> {Ro.size(rest) == k : Nat}) -> {Ro.size(bs) == 1n+k : Nat}:
  (+b, j1) = j
  (+rest, j2) = j1
  (_, j3) = j2
  (er, ec) = j3
  %ec : {Ro.size(_) == 1n+k : Nat}
  Equal.cong(Nat, Nat, z => 1n+z, Ro.size(rest), k, ih(rest)(er))

def bytes.len(k: Nat, +x: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +pages: Nat, +bs: T.Bytes(), e: {Nt.Mem.bytes(k, x, a, m, pages) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {Ro.size(bs) == k : Nat}:
  match k e:
    case 0n e1: (%K.some.inj(T.Bytes(), Nil{}, bs, e1) : {Ro.size(_) == 0n : Nat}; {==})
    case 1n+(+q) e1:
      len.next(q, Nt.Mem.byte(m, pages, Nt.Place.of(x, a)), Nt.Mem.bytes(q, 1n+x, a, m, pages), bs, Tg.joined(Nt.Mem.byte(m, pages, Nt.Place.of(x, a)), Nt.Mem.bytes(q, 1n+x, a, m, pages), bs, e1), +rest => g => bytes.len(q, 1n+x, a, m, pages, rest, g))

def slot.few(+a: Nat, +k: Nat, +m: List<&2, Nt.Wd>, +pages: Nat, +bs: T.Bytes(), +e: {Nt.State.read.if(Nt.Mem.has_bytes(a, k, pages), Nt.Mem.bytes(k, 0n, a, m, pages)) == Some{bs} : Maybe<&2, T.Bytes()>}) -> Gc.Le(Ro.size(bs), Bytes(pages)):
  +y = {Nt.Mem.bytes(k, 0n, a, m, pages) : Maybe<&2, T.Bytes()>}
  +h = {K.and.r(Nt.Nat.fits8(a), Nat.is_le(Nat.add(Nt.Byte.words(k), a), Nat.mul(pages, Nt.Page.words())), read.ok(Nt.Mem.has_bytes(a, k, pages), y, bs, e)) : Gc.Le(Nat.add(Nt.Byte.words(k), a), Nat.mul(pages, Nt.Page.words()))}
  %Equal.sym(Nat, Ro.size(bs), k, bytes.len(k, 0n, a, m, pages, bs, read.is(Nt.Mem.has_bytes(a, k, pages), y, bs, e))) : Gc.Le(_, Bytes(pages))
  bytes.in(k, pages, K.le.trans(Nt.Byte.words(k), Nat.add(Nt.Byte.words(k), a), Nat.mul(pages, Nt.Page.words()), K.le.add(Nt.Byte.words(k), a), h))

def word.few(g: Nt.Wd, +m: List<&2, Nt.Wd>, +pages: Nat, +bs: T.Bytes(), +e: {Nt.Mem.read(m, pages, g) == Some{bs} : Maybe<&2, T.Bytes()>}) -> Gc.Le(Ro.size(bs), Bytes(pages)):
  Nv.wd.at.f(Nms.n19(), Maybe<&2, T.Bytes()>, g, u => Nt.Mem.read(m, pages, u), _ => None{}, u => r => {r == Some{bs} : Maybe<&2, T.Bytes()>} -> Gc.Le(Ro.size(bs), Bytes(pages)),
    _ => e0 => K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes(pages)), bs, e0), {==}, a => k => e0 => slot.few(a, k, m, pages, bs, e0))(e)

# what a run gives the host is in its memory
def state.few(s: Nt.State, +bs: T.Bytes(), e: {Nt.State.read(s) == Some{bs} : Maybe<&2, T.Bytes()>}) -> Gc.Le(Ro.size(bs), Bytes(State.pages(s))):
  match s e:
    case Nt.State{+m, _, +pages, _, _} e1: word.few(Nt.Mem.get(m, 0n), m, pages, bs, e1)

# The blocks of a message
# -----------------------

def Got(y: Maybe<&2, T.Bytes()>) -> Data:
  Hp.Ex(T.Bytes(), bs => {y == Some{bs} : Maybe<&2, T.Bytes()>})

def add.got(+ns: B.Names, +b: Ro.Blocks(), +k: U32, vs: Maybe<&2, List<&2, Fl.Val>>, by: Maybe<&2, T.Bytes()>, +c: Ro.Blocks(),
  h: {Maybe.map(&2, B.Item, Ro.Blocks(), x => Ro.Table.put(~B.Item, b, k, x), Maybe.bind(&2, List<&2, Fl.Val>, B.Item, vs, us => Maybe.bind(&2, T.Bytes(), B.Item, by, body => B.Body.is(ns, us, body)))) == Some{c} : Maybe<&2, Ro.Blocks()>}) -> Got(by):
  match vs by h:
    case _ Some{+bs} _: (bs, {==})
    case None{} None{} h1: K.none.some(Ro.Blocks(), Got(None{}), c, h1)
    case Some{+us} None{} h1: K.none.some(Ro.Blocks(), Got(None{}), c, h1)

# exact bytes are bytes that were read
def exact.got(y: Maybe<&2, T.Bytes()>, +n: Nat, g: Got(Ro.Bytes.exact(y, n))) -> Got(y):
  match y g:
    case Some{+bs} _: (bs, {==})
    case None{} g1: g1

def got.read(+x: Sa.Cell, +a: Nat, +n: Nat, g: Got(Sa.Cell.read(x, a, n))) -> Gc.Le(n, Bytes(Cell.pages(x))):
  (+bs, e) = g
  cell.few(x, a, n, bs, e, Cell.pages(x), {==})

def got.few(+x: Sa.Cell, +a: Nat, +n: Nat, g: Got(Ro.Bytes.exact(Sa.Cell.read(x, a, n), n))) -> Gc.Le(n, Bytes(Cell.pages(x))):
  got.read(x, a, n, exact.got(Sa.Cell.read(x, a, n), n, g))

def both.le(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +h: Gc.Le(a, b), +g: Gc.Le(c, d)) -> Gc.Le(Nat.add(a, c), Nat.add(b, d)):
  L.lin([a, b, c, d], L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.V{3n}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{2n}, L.V{3n}}], (h, (g, Unit{})), {==})

def Big(es: List<&2, Ro.Entry>, +x: Sa.Cell) -> Nat:
  Nat.mul(List.length(&2, Ro.Entry, es), Bytes(Cell.pages(x)))

def entry.few(c: Maybe<&2, Ro.Blocks()>, +lent: List<&2, Ro.Spot>, +rest: List<&2, Ro.Entry>, +ns: B.Names, +x: Sa.Cell, +s: Ro.Sent, +a: Nat, +n: Nat, got: @+d: Ro.Blocks() -> {c == Some{d} : Maybe<&2, Ro.Blocks()>} -> Got(Ro.Bytes.exact(Sa.Cell.read(x, a, n), n)),
  ih: @+u: Ro.Sent -> {Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, rest, ns, x, Some{u}) == Some{s} : Maybe<&2, Ro.Sent>} -> Gc.Le(Ro.Entries.size(rest), Big(rest, x)), h: {Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, rest, ns, x, Ro.Sent.with(lent, c)) == Some{s} : Maybe<&2, Ro.Sent>}) -> Gc.Le(Nat.add(n, Ro.Entries.size(rest)), Nat.add(Bytes(Cell.pages(x)), Big(rest, x))):
  match c got h:
    case None{} _ h1:
      K.none.some(Ro.Sent, Gc.Le(Nat.add(n, Ro.Entries.size(rest)), Nat.add(Bytes(Cell.pages(x)), Big(rest, x))), s,
        Equal.trans(Maybe<&2, Ro.Sent>, None{}, Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, rest, ns, x, None{}), Some{s}, Equal.sym(Maybe<&2, Ro.Sent>, Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, rest, ns, x, None{}), None{}, Gm.entries.none(~Sa.Cell, ~Sa.Cell.read, rest, ns, x)), h1))
    case Some{+d} got1 h1: both.le(n, Bytes(Cell.pages(x)), Ro.Entries.size(rest), Big(rest, x), got.few(x, a, n, got1(d)({==})), ih(Ro.Sent{d, lent})(h1))

# FACT: each block of a message is in the memory
def entries.few(es: List<&2, Ro.Entry>, +ns: B.Names, +x: Sa.Cell, u: Ro.Sent, +s: Ro.Sent, h: {Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, es, ns, x, Some{u}) == Some{s} : Maybe<&2, Ro.Sent>}) -> Gc.Le(Ro.Entries.size(es), Big(es, x)):
  match es u h:
    case Nil{} _ _: {==}
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, +rest} Ro.Sent{+sent, +lent} h1:
      entry.few(Ro.Blocks.add(ns, sent, k, kids, Ro.Bytes.exact(Sa.Cell.read(x, a, n), n)), Con{Ro.Spot{a, n}, lent}, rest, ns, x, s, a, n, +d => e => add.got(ns, sent, k, Ro.Blocks.values(sent, kids), Ro.Bytes.exact(Sa.Cell.read(x, a, n), n), d, e), +v => g => entries.few(rest, ns, x, v, s, g), h1)
    case Con{Ro.Entry.retire{+k}, +rest} Ro.Sent{+sent, +lent} h1:
      K.le.trans(Ro.Entries.size(rest), Big(rest, x), Nat.add(Bytes(Cell.pages(x)), Big(rest, x)), entries.few(rest, ns, x, Ro.Sent{Ro.Table.del(~B.Item, sent, k), lent}, s, h1), L.le.up(Bytes(Cell.pages(x)), Big(rest, x)))

# how many bytes a message has at most, with its blocks, when the memory has so many pages: its row, its request, and at most 64 blocks
def Most(+pages: Nat) -> Nat:
  Nat.mul(66n, Bytes(pages))

def mul.right(k: Nat, +a: Nat, +b: Nat, +h: Gc.Le(a, b)) -> Gc.Le(Nat.mul(k, a), Nat.mul(k, b)):
  match k:
    case 0n: {==}
    case 1n+(+j): both.le(a, b, Nat.mul(j, a), Nat.mul(j, b), h, mul.right(j, a, b, h))

def most.up(+p: Nat, +q: Nat, +h: Gc.Le(p, q)) -> Gc.Le(Most(p), Most(q)):
  mul.right(66n, Bytes(p), Bytes(q), Ne.mul.up(Nat.mul(p, Nt.Page.words()), Nat.mul(q, Nt.Page.words()), 8n, Ne.mul.up(p, q, Nt.Page.words(), h)))

def L1(w: Ro.Tell) -> List<&2, Ro.Entry>:
  match w:
    case Ro.Tell{es, _, _}: es

def L2(w: Ro.Tell) -> Ro.Last:
  match w:
    case Ro.Tell{_, _, l}: l

def tell.most(w: Ro.Tell, +b: Nat, +r: Nat, +row: Gc.Le(r, b), few: Sp.Tell.is_small(w), +blocks: Gc.Le(Ro.Entries.size(L1(w)), Nat.mul(List.length(&2, Ro.Entry, L1(w)), b)), +last: Gc.Le(Ro.Last.size(L2(w)), b)) -> Gc.Le(Nat.add(r, Ro.Tell.size(w)), Nat.mul(66n, b)):
  match w few blocks last:
    case Ro.Tell{+es, _, +l} +few1 +blocks1 +last1:
      both.le(r, b, Nat.add(Ro.Last.size(l), Ro.Entries.size(es)), Nat.mul(65n, b), row, both.le(Ro.Last.size(l), b, Ro.Entries.size(es), Nat.mul(64n, b), last1,
        K.le.trans(Ro.Entries.size(es), Nat.mul(List.length(&2, Ro.Entry, es), b), Nat.mul(64n, b), blocks1, Ne.mul.up(List.length(&2, Ro.Entry, es), 64n, b, few1))))

# What the message says
# ---------------------
#
# In all these k takes a talk that is right for p to one that is right for q, and gives C besides.

def beside(-C: Type, -A: Type, -B: Type, x: C & A, f: A -> B) -> C & B:
  (c, a) = x
  (c, f(a))

def ask.both(r: Ro.Run, +main: Bool, t: Ro.Talk, +rd: Maybe<&2, T.Bytes()>, -C: Type, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> C & q(v), h: Ro.Told.ask(r, main, t, rd, p)) -> C & Ro.Told.ask(r, main, t, rd, q):
  match r t:
    case Ro.Run{+q0, +b, +i, +rs} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      (h1, h2) = h
      (+w, h3) = h2
      (+ns, h4) = h3
      (h5, h6) = h4
      (h7, h8) = h6
      beside(C, q(Ro.Talk{got, sent, lent, Ro.Wait.response{}, open, work, rest, List.append(&2, T.Bytes(), asked, [w])}), Ro.Told.ask(Ro.Run{q0, b, i, rs}, main, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, rd, q), k(Ro.Talk{got, sent, lent, Ro.Wait.response{}, open, work, rest, List.append(&2, T.Bytes(), asked, [w])})(h8), z => (h1, (w, (ns, (h5, (h7, z))))))

def wait.both(+ts: List<&2, U32>, t: Ro.Talk, -C: Type, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> C & q(v), h: Ro.Told.wait(ts, t, p)) -> C & Ro.Told.wait(ts, t, q):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      (h1, h2) = h
      beside(C, q(Ro.Talk{got, sent, lent, Ro.Wait.any{Ro.Waits.of(ts, open)}, open, work, rest, asked}), Ro.Told.wait(ts, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, q), k(Ro.Talk{got, sent, lent, Ro.Wait.any{Ro.Waits.of(ts, open)}, open, work, rest, asked})(h2), z => (h1, z))

def fork.both(+r: Ro.Run, +main: Bool, +parent: Maybe<&2, U32>, +i: U32, +at: U32, t: Ro.Talk, -C: Type, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> C & q(v), h: Ro.Told.fork(r, main, parent, i, at, t, p)) -> C & Ro.Told.fork(r, main, parent, i, at, t, q):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      (h1, h2) = h
      (h3, h4) = h2
      (+o, h5) = h4
      (h6, h7) = h5
      (h8, h9) = h7
      beside(C, q(Ro.Talk{got, sent, lent, wait, Ro.Table.put(~Ro.Open, open, i, Ro.Open{parent, o}), work, rest, asked}), Ro.Told.fork(r, main, parent, i, at, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, q), k(Ro.Talk{got, sent, lent, wait, Ro.Table.put(~Ro.Open, open, i, Ro.Open{parent, o}), work, rest, asked})(h9), z => (h1, (h3, (o, (h6, (h8, z))))))

def ready.both(+r: Ro.Run, +i: U32, +at: U32, t: Ro.Talk, -C: Type, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> C & q(v), h: Ro.Told.ready(r, i, at, t, p)) -> C & Ro.Told.ready(r, i, at, t, q):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      (+o, h1) = h
      (+v, h2) = h1
      (h3, h4) = h2
      (h5, h6) = h4
      (h7, h8) = h6
      beside(C, q(Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, i), Ro.Table.del(~Pa.Offer, work, i), rest, asked}), Ro.Told.ready(r, i, at, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, q), k(Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, i), Ro.Table.del(~Pa.Offer, work, i), rest, asked})(h8), z => (o, (v, (h3, (h5, (h7, z))))))

def none.both(+i: U32, t: Ro.Talk, -C: Type, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> C & q(v), h: Ro.Told.none(i, t, p)) -> C & Ro.Told.none(i, t, q):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      (h1, h2) = h
      beside(C, q(Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, i), Ro.Table.del(~Pa.Offer, work, i), rest, asked}), Ro.Told.none(i, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, q), k(Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, i), Ro.Table.del(~Pa.Offer, work, i), rest, asked})(h2), z => (h1, z))

def drop.both(+i: U32, t: Ro.Talk, -C: Type, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> C & q(v), h: Ro.Told.drop(i, t, p)) -> C & Ro.Told.drop(i, t, q):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      (h1, h2) = h
      beside(C, q(Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, i), work, rest, asked}), Ro.Told.drop(i, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, q), k(Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, i), work, rest, asked})(h2), z => (h1, z))

def note.both(n: Ro.Note, +r: Ro.Run, +main: Bool, t: Ro.Talk, -C: Type, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> C & q(v), h: Ro.Note.is_right(n, r, main, t, p)) -> C & Ro.Note.is_right(n, r, main, t, q):
  match n:
    case Ro.Note.fork{+parent, +i, +at}: fork.both(r, main, parent, i, at, t, C, p, q, k, h)
    case Ro.Note.ready{+i, +at}: ready.both(r, i, at, t, C, p, q, k, h)
    case Ro.Note.none{+i}: none.both(i, t, C, p, q, k, h)
    case Ro.Note.drop{+i}: drop.both(i, t, C, p, q, k, h)

def notes.both(ns: List<&2, Ro.Note>, +r: Ro.Run, +main: Bool, t: Ro.Talk, -C: Type, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> C & q(v), h: Ro.Notes.are_right(ns, r, main, t, p)) -> C & Ro.Notes.are_right(ns, r, main, t, q):
  match ns:
    case Nil{}: k(t)(h)
    case Con{+n, +rest}:
      note.both(n, r, main, t, C, u => Ro.Notes.are_right(rest, r, main, u, p), u => Ro.Notes.are_right(rest, r, main, u, q), +v => g => notes.both(rest, r, main, v, C, p, q, k, g), h)

def LastT(+l: Ro.Last, +r: Ro.Run, +main: Bool, +x: Sa.Cell, p: Ro.Talk -> Type) -> Ro.Talk -> Type:
  v => Ro.Last.is_right(~Sa.Cell, ~Sa.Cell.read, l, r, main, x, v, p)

# the request is in the memory
def ask.few(r: Ro.Run, +main: Bool, t: Ro.Talk, +x: Sa.Cell, +a: Nat, +n: Nat, -p: Ro.Talk -> Type, h: Ro.Told.ask(r, main, t, Ro.Bytes.exact(Sa.Cell.read(x, a, n), n), p)) -> Gc.Le(n, Bytes(Cell.pages(x))) & Ro.Told.ask(r, main, t, Ro.Bytes.exact(Sa.Cell.read(x, a, n), n), p):
  match r t h:
    case Ro.Run{+q0, +b, +i, +rs} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{h1, Tuple{+w, Tuple{+ns, Tuple{+h5, h6}}}}: (got.few(x, a, n, (w, h5)), (h1, (w, (ns, (h5, h6)))))

def last.with(-A: Type, -C: Type, -G: Type, x: A & (C & G)) -> (A & C) & G:
  (a, y) = x
  (c, g) = y
  ((a, c), g)

def ask.last(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +x: Sa.Cell, +a: Nat, +n: Nat, -C: Type, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> C & q(v), z: Gc.Le(n, Bytes(Cell.pages(x))) & Ro.Told.ask(r, main, t, Ro.Bytes.exact(Sa.Cell.read(x, a, n), n), p)) -> (Gc.Le(n, Bytes(Cell.pages(x))) & C) & Ro.Told.ask(r, main, t, Ro.Bytes.exact(Sa.Cell.read(x, a, n), n), q):
  (few, h) = z
  last.with(Gc.Le(n, Bytes(Cell.pages(x))), C, Ro.Told.ask(r, main, t, Ro.Bytes.exact(Sa.Cell.read(x, a, n), n), q), (few, ask.both(r, main, t, Ro.Bytes.exact(Sa.Cell.read(x, a, n), n), C, p, q, k, h)))

def last.both(l: Ro.Last, +r: Ro.Run, +main: Bool, +x: Sa.Cell, +t: Ro.Talk, -C: Type, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> C & q(v), h: LastT(l, r, main, x, p)(t)) -> (Gc.Le(Ro.Last.size(l), Bytes(Cell.pages(x))) & C) & LastT(l, r, main, x, q)(t):
  match l h:
    case Ro.Last.go{} h1: last.with(Gc.Le(0n, Bytes(Cell.pages(x))), C, q(t), (K.le.of_zero(Bytes(Cell.pages(x))), k(t)(h1)))
    case Ro.Last.ask{Ro.Spot{+a, +n}} h1: ask.last(r, main, t, x, a, n, C, p, q, k, ask.few(r, main, t, x, a, n, p, h1))
    case Ro.Last.wait{+ts} h1: last.with(Gc.Le(0n, Bytes(Cell.pages(x))), C, Ro.Told.wait(ts, t, q), (K.le.of_zero(Bytes(Cell.pages(x))), wait.both(ts, t, C, p, q, k, h1)))

def next.both(t: Ro.Talk, s: Ro.Sent, -C: Type, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> C & q(v), h: Ro.Sent.next(t, s, p)) -> C & Ro.Sent.next(t, s, q):
  match t s:
    case Ro.Talk{+got, _, _, +wait, +open, +work, +rest, +asked} Ro.Sent{+sent, +lent}: k(Ro.Talk{got, sent, lent, wait, open, work, rest, asked})(h)

# the sizes of the blocks and of the request, and C
def Sizes(w: Ro.Tell, +x: Sa.Cell, -C: Type) -> Type:
  Gc.Le(Ro.Entries.size(L1(w)), Big(L1(w), x)) & (Gc.Le(Ro.Last.size(L2(w)), Bytes(Cell.pages(x))) & C)

def tell.join(-A: Type, -C: Type, +s: Ro.Sent, -D: Ro.Sent -> Data, -G: Ro.Sent -> Type, few: A, d: D(s), x: C & G(s)) -> (A & C) & Sigma<Ro.Sent, u => D(u) & G(u)>:
  (c, g) = x
  ((few, c), (s, (d, g)))

def tell.both(w: Ro.Tell, +r: Ro.Run, +main: Bool, +ns: B.Names, +x: Sa.Cell, +t: Ro.Talk, -C: Type, -p: Ro.Talk -> Type, -q: Ro.Talk -> Type, k: @+v: Ro.Talk -> p(v) -> C & q(v), h: Ro.Tell.is_right(~Sa.Cell, ~Sa.Cell.read, w, r, main, ns, x, t, p)) -> Sizes(w, x, C) & Ro.Tell.is_right(~Sa.Cell, ~Sa.Cell.read, w, r, main, ns, x, t, q):
  match w h:
    case Ro.Tell{+es, +notes, +last} Tuple{+s, Tuple{+h2, h3}}:
      tell.join(Gc.Le(Ro.Entries.size(es), Big(es, x)), Gc.Le(Ro.Last.size(last), Bytes(Cell.pages(x))) & C, s, u => {Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, es, ns, x, Some{Ro.Talk.sent(t)}) == Some{u} : Maybe<&2, Ro.Sent>}, u => Ro.Sent.next(t, u, v => Ro.Notes.are_right(notes, r, main, v, LastT(last, r, main, x, q))),
        entries.few(es, ns, x, Ro.Talk.sent(t), s, h2), h2,
        next.both(t, s, Gc.Le(Ro.Last.size(last), Bytes(Cell.pages(x))) & C, u => Ro.Notes.are_right(notes, r, main, u, LastT(last, r, main, x, p)), u => Ro.Notes.are_right(notes, r, main, u, LastT(last, r, main, x, q)),
          +u => g => notes.both(notes, r, main, u, Gc.Le(Ro.Last.size(last), Bytes(Cell.pages(x))) & C, LastT(last, r, main, x, p), LastT(last, r, main, x, q), +v => j => last.both(last, r, main, x, v, C, p, q, k, j), g), h3))

# The pulse
# ---------

def Prog.stays(~memory: Rt.Layout, +r: Sa.Role, +run: Ro.Run, +prog: Nt.Program, +a: Sp.Far, +h: Ss.Here) -> Ro.Talk -> Type:
  Sp.Main.stays(~memory, r, run, prog, a)(Sa.Cell.at(Ss.Here.state(h), prog))

def Pages(+r: Sa.Role, +h: Ss.Here) -> Data:
  Gc.Le(State.pages(Ss.Here.state(h)), Me.Role.max(r))

def live.pages(x: Ss.Fix, h: Ss.Here, l: Ss.Here.live(x, h)) -> Gc.Le(State.pages(Ss.Here.state(h)), Ss.Fix.max(x)):
  match x h l:
    case Ss.Fix{+y, +q, +max, _, _} Ss.Here{+m, +g, +e, +new, +old} Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{le, _}}}}, Tuple{_, em}}, _}: (%em : Gc.Le(Hp.Eng.pages(e), _); le)

# the memory of a main that rests is not larger than it can be
def rests.pages(r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +h: Ss.Here, x: Sa.Main.rests(r, run, t, p, s, rs, h)) -> Pages(r, h):
  match r x:
    case Sa.Role{+x0, +gs, +b, +sl, +cs, +q} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{l, _}}}}}}: live.pages(x0, h, l)

def left.stays(~memory: Rt.Layout, +r: Sa.Role, +run: Ro.Run, +prog: Nt.Program, +a: Sp.Far, +h: Ss.Here, +t: Ro.Talk, x: Sp.Main.left(r, run, a, h)(t)) -> Pages(r, h) & Prog.stays(~memory, r, run, prog, a, h)(t):
  (+p, x1) = x
  (+s, x2) = x1
  (+rs, x3) = x2
  (+f, x4) = x3
  (+w, mn) = x4
  (_, +w0) = w
  (rests.pages(r, run, t, p, s, rs, h, w0), (Ss.Here.state(h), (p, (s, (rs, ({==}, (f, (Inr{(h, ({==}, w))}, mn))))))))

def kept(due: Ro.Due, +n: Nat, +m: Nat, f: Pd.Fits(due, m), +h: Gc.Le(n, m)) -> {Ro.Due.is_kept(due, n) == True{} : Bool}:
  match due f:
    case Ro.Due{False{}, _, _, _} _: {==}
    case Ro.Due{True{}, _, _, +l} g: K.le.trans(n, m, l, h, g)

# how the step ends, when the source program is not wrong: too few steps are for a step that is not due
def Fate(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sp.Far, +due: Ro.Due, +e: Nt.Res) -> Type:
  Either<Gc.And({e == Nt.Res.more{} : Nt.Res}, {Ro.Due.is_due(due) == False{} : Bool}), Either<Sp.Gives.up(e), Either<Sp.Main.halts(run, t, e), Sp.Main.tells(names, r, run, t, a, e)>>>

def Right(~memory: Rt.Layout, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sp.Far, +due: Ro.Due, +prog: Nt.Program, +st: Nt.State, +u: Nt.Turn) -> Type:
  Ro.Pulse.is_right(~Sa.Cell, ~Sa.Cell.read, Sa.Turn.pulse(u, Sa.Cell.at(st, prog)), run, True{}, due, names, t, Sp.Main.stays(~memory, r, run, prog, a))

def Asked(+z: Nt.State, x: Maybe<&2, T.Bytes()>) -> Nt.Turn:
  Nt.Turn.read(x, bs => Nt.Turn.ask{bs, z})

def tells.end(~memory: Rt.Layout, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sp.Far, +due: Ro.Due, +prog: Nt.Program, +st: Nt.State, +fits: Pd.Fits(due, Most(Me.Role.max(r))), +w: Ro.Tell, +h: Ss.Here, +rd: {Nt.State.read(Ss.Here.state(h)) == Some{Ro.Tell.bytes(w)} : Maybe<&2, T.Bytes()>}, +small: Sp.Tell.is_small(w),
  y: Sizes(w, Sa.Cell.at(Ss.Here.state(h), prog), Pages(r, h)) & Ro.Tell.is_right(~Sa.Cell, ~Sa.Cell.read, w, run, True{}, names, Sa.Cell.at(Ss.Here.state(h), prog), t, Prog.stays(~memory, r, run, prog, a, h))) -> Right(~memory, names, r, run, t, a, due, prog, st, Asked(Ss.Here.state(h), Some{Ro.Tell.bytes(w)})):
  (sz, right) = y
  (+blocks, sz1) = sz
  (+last, +pg) = sz1
  +n = State.pages(Ss.Here.state(h))
  +m = Me.Role.max(r)
  +all = Nat.add(Ro.size(Ro.Tell.bytes(w)), Ro.Tell.size(w))
  (w, ({==}, (kept(due, all, Most(m), fits, K.le.trans(all, Most(n), Most(m), tell.most(w, Bytes(n), Ro.size(Ro.Tell.bytes(w)), state.few(Ss.Here.state(h), Ro.Tell.bytes(w), rd), small, blocks, last), most.up(n, m, pg))), right)))

# FACT: THE END OF THE STEP IS A RIGHT PULSE
def pulse(~memory: Rt.Layout, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sp.Far, +due: Ro.Due, +prog: Nt.Program, +st: Nt.State, +fits: Pd.Fits(due, Most(Me.Role.max(r))), +e: Nt.Res, x: Fate(names, r, run, t, a, due, e)) -> Right(~memory, names, r, run, t, a, due, prog, st, Ri.Status(e)):
  match x:
    case Inl{Tuple{+em, +no}}:
      %Equal.sym(Nt.Res, e, Nt.Res.more{}, em) : Right(~memory, names, r, run, t, a, due, prog, st, Ri.Status(_))
      Gm.end.short(run, True{}, Ro.Due.is_due(due), t, no)
    case Inr{Inl{Inl{Tuple{+z, +em}}}}:
      %Equal.sym(Nt.Res, e, Nt.Res.ret{Nt.Status.memory(), z}, em) : Right(~memory, names, r, run, t, a, due, prog, st, Ri.Status(_))
      Gm.end.up(Oc.Outcome.out_of_memory{}, run, True{}, Ro.Due.is_due(due), t, {==})
    case Inr{Inl{Inr{Inl{Tuple{+z, +em}}}}}:
      %Equal.sym(Nt.Res, e, Nt.Res.ret{Nt.Status.none(), z}, em) : Right(~memory, names, r, run, t, a, due, prog, st, Ri.Status(_))
      Gm.end.up(Oc.Outcome.no_result{}, run, True{}, Ro.Due.is_due(due), t, {==})
    case Inr{Inl{Inr{Inr{+em}}}}:
      %Equal.sym(Nt.Res, e, Nt.Res.trap{}, em) : Right(~memory, names, r, run, t, a, due, prog, st, Ri.Status(_))
      Gm.end.up(Oc.Outcome.trap{}, run, True{}, Ro.Due.is_due(due), t, {==})
    case Inr{Inr{Inl{Tuple{+z, Tuple{+out, Tuple{+em, Tuple{+rd, f}}}}}}}:
      %Equal.sym(Nt.Res, e, Nt.Res.ret{Nt.Status.ok(), z}, em) : Right(~memory, names, r, run, t, a, due, prog, st, Ri.Status(_))
      %Equal.sym(Maybe<&2, T.Bytes()>, Nt.State.read(z), Some{out}, rd) : Right(~memory, names, r, run, t, a, due, prog, st, Nt.Turn.read(_, bs => Nt.Turn.halt{bs}))
      f(Ro.Due.is_due(due))
    case Inr{Inr{Inr{Tuple{+w, Tuple{+h, Tuple{Tuple{+em, Tuple{+rd, +small}}, f}}}}}}:
      %Equal.sym(Nt.Res, e, Nt.Res.ret{Nt.Status.more(), Ss.Here.state(h)}, em) : Right(~memory, names, r, run, t, a, due, prog, st, Ri.Status(_))
      %Equal.sym(Maybe<&2, T.Bytes()>, Nt.State.read(Ss.Here.state(h)), Some{Ro.Tell.bytes(w)}, rd) : Right(~memory, names, r, run, t, a, due, prog, st, Asked(Ss.Here.state(h), _))
      tells.end(~memory, names, r, run, t, a, due, prog, st, fits, w, h, rd, small,
        tell.both(w, run, True{}, names, Sa.Cell.at(Ss.Here.state(h), prog), t, Pages(r, h), Sp.Main.left(r, run, a, h), Prog.stays(~memory, r, run, prog, a, h), +v => j => left.stays(~memory, r, run, prog, a, h, v, j), f(prog)))

# In the memory of the WASM target, written out: the solver takes no template that nothing uses
def Wasm.pulse(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sp.Far, +due: Ro.Due, +prog: Nt.Program, +st: Nt.State, +fits: Pd.Fits(due, Most(Me.Role.max(r))), +e: Nt.Res, x: Fate(names, r, run, t, a, due, e)) -> Right(~Tune.layout(), names, r, run, t, a, due, prog, st, Ri.Status(e)):
  pulse(~Tune.layout(), names, r, run, t, a, due, prog, st, fits, e, x)
