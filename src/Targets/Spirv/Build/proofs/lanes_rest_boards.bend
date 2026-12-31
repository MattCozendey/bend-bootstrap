# What stays of the state: the boards, the banks and the numbers in control
# =========================================================================
#
# UNFINISHED: Pages.law and Deal.law have no proof. See ./lanes_rest.bend: u and cs are before the turn of the lane l, w and cs2 after it.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_told.bend as Wo
import ./lanes_boots_act.bend as Ac

# These clauses read only control, and of the cells only what the lanes have there. The turn writes no word of a board, a bank, an epoch or a width (Re.Links.miss).

# LAW. The boards of the lanes before l, which had their turn
def Boards.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) ->
    @+k: Nat -> @+b: U32 -> @+e: U32 -> @+ts: Re.Tasks() -> Gc.Le(k, 64n) -> S.Yes(U32.is_lt(b, 2)) -> N.Boards.now(k, u, N.Prog.two(g), b, e, ts) -> N.Boards.now(k, w, N.Prog.two(g), b, e, ts)

# LAW, open. What the boards say of the pages, for the lanes from 1 to k: all before l, as l itself may get its space in this turn
def Pages.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) ->
    @+k: Nat -> @+b: U32 -> @+e: U32 -> @+p: U32 -> @+n: U32 -> @+c: U32 -> Gc.Alt({k == 0n : Nat}, Gc.Le(1n+k, l)) -> S.Yes(U32.is_lt(b, 2)) -> N.Boards.pages(k, u, N.Prog.two(g), b, e, cs, p, n, c) -> N.Boards.pages(k, w, N.Prog.two(g), b, e, cs2, p, n, c)

# LAW. What the lanes read
def Read.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) ->
    @+o: Nat -> @+w0: Nat -> @+ts: Re.Tasks() -> Gc.Le(1n+l, o) -> Gc.Le(w0, 64n) -> S.Yes(U32.is_lt(r, 2)) -> N.Read.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, u) -> N.Read.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, w)

# LAW, open. Who takes what. The records of the tasks that are due say the same (Recs.harmless)
def Deal.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) ->
    @+o: Nat -> @+w0: Nat -> @+ts: Re.Tasks() -> Gc.Le(1n+l, o) -> Gc.Le(w0, 64n) -> Gc.Le(wd, 64n) -> S.Yes(U32.is_lt(r, 2)) -> Re.Recs.harmless(rs, S.Tasks.owns(Re.Tasks.but(ts, l)), u) -> N.Deal.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, cs, u) -> N.Deal.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, cs2, w)

# LAW. The words that the first lane says to all
def Firsts.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) ->
    @+b: U32 -> @+e: U32 -> @+n: Nat -> @+m: U32 -> @+p: U32 -> @+k: U32 -> @+c: U32 -> S.Yes(U32.is_lt(b, 2)) -> N.Firsts(u, N.Prog.two(g), b, e, n, m, p, k, c) -> N.Firsts(w, N.Prog.two(g), b, e, n, m, p, k, c)

# LAW. The banks
def Banks.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) ->
    @+r: U32 -> @+o: Nat -> @+n: Nat -> N.Banks.now(u, N.Prog.two(g), r, o, n) -> N.Banks.now(w, N.Prog.two(g), r, o, n)

# LAW. The mode
def Mode.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) ->
    @+r: U32 -> @+e: U32 -> @+ts: Re.Tasks() -> @+o: Nat -> @+m: U32 -> Gc.Le(o, 64n) -> S.Yes(U32.is_lt(r, 2)) -> N.Mode.now(u, N.Prog.two(g), r, e, ts, o, m) -> N.Mode.now(w, N.Prog.two(g), r, e, ts, o, m)

# Proofs
# ======

# n words from i on are words that the state names
def Runs(n: Nat, +i: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Re.Told.has(Re.Told.links(), i) && Runs(p, U32.inc(i))

def Head(+b: U32) -> U32:
  U32.add(109, U32.mul(5, b))

def head.told(+b: U32, h: S.Yes(U32.is_lt(b, 2))) -> Wo.Named(Head(b)):
  Ac.bit(b, q => Wo.Named(Head(q)), h, {==}, {==})

def offers.told(+b: U32, h: S.Yes(U32.is_lt(b, 2))) -> S.Yes(Runs(4n, U32.add(110, U32.mul(5, b)))):
  Ac.bit(b, q => S.Yes(Runs(4n, U32.add(110, U32.mul(5, q)))), h, {==}, {==})

def other(+r: U32, h: S.Yes(U32.is_lt(r, 2))) -> S.Yes(U32.is_lt(N.Other(r), 2)):
  Ac.bit(r, q => S.Yes(U32.is_lt(N.Other(q), 2)), h, {==}, {==})

# The first lane
# --------------

def Width(+bs: Mm.Buffers, +two: Nat, +b: U32, +n: Nat, +m: U32) -> Data:
  Gc.Alt(Gc.And({U32.is_eq(m, G.Mode.many()) == False{} : Bool}, Hp.Ex(U32, x => Gc.And(S.Link.is(bs, two, U32.add(G.At.width(), b), x), Gc.Le(U32.to_nat(x), n)))), S.Link.is(bs, two, U32.add(G.At.width(), b), Gr.U(n)))

def width(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +n: Nat, +m: U32, +t: Wo.Named(U32.add(G.At.width(), b)), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: Width(u, N.Prog.two(g), b, n, m)) -> Width(w, N.Prog.two(g), b, n, m):
  match h:
    case Inl{Tuple{a, Tuple{+x, Tuple{c, d}}}}:
      Inl{(a, (x, (Wo.first(g, l, rs, ls, gone, cs, u, w, U32.add(G.At.width(), b), x, t, st, c), d)))}
    case Inr{a}:
      Inr{Wo.first(g, l, rs, ls, gone, cs, u, w, U32.add(G.At.width(), b), Gr.U(n), t, st, a)}

def firsts.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: U32, +n: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +hb: S.Yes(U32.is_lt(b, 2)), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: N.Firsts(u, N.Prog.two(g), b, e, n, m, p, k, c)) -> N.Firsts(w, N.Prog.two(g), b, e, n, m, p, k, c):
  (x, (y, z)) = h
  (Wo.first(g, l, rs, ls, gone, cs, u, w, U32.add(G.At.epochs(), b), e, Ac.bit(b, q => Wo.Named(U32.add(G.At.epochs(), q)), hb, {==}, {==}), st, x), (width(g, l, rs, ls, gone, cs, u, w, b, n, m, Ac.bit(b, q => Wo.Named(U32.add(G.At.width(), q)), hb, {==}, {==}), st, y),
    Wo.first(g, l, rs, ls, gone, cs, u, w, U32.add(G.At.pieces(), b), N.Pieces.word(m, p, k, c), Ac.bit(b, q => Wo.Named(U32.add(G.At.pieces(), q)), hb, {==}, {==}), st, z)))

def firsts() -> Firsts.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => miss => +b => +e => +n => +m => +p => +k => +c => +hb => h => firsts.of(g, l, rs, ls, gone, cs, u, w, b, e, n, m, p, k, c, hb, Wo.pre(g, l, rs, ls, gone, cs, cs2, u, w, st, miss), h)

# The banks
# ---------

def Classes(k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n++p:
      Re.Told.has(Re.Told.links(), U32.add(G.At.away(), S.Class(p))) && Classes(p)

def bank.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +v: Mm.Buffers, +b: U32, +hk: Gc.Le(1n+k, 64n), +hc: Wo.Named(U32.add(G.At.away(), S.Class(k))), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), +a: S.View.of(u, k, N.Prog.two(g), v), h: Hp.Ex(U32, x => Hp.Ex(U32, y => Gc.And(S.Link.is(v, N.Prog.two(g), G.At.parity(), x),
  Gc.And(S.Link.is(u, N.Prog.two(g), U32.add(G.At.away(), S.Class(k)), y), {U32.xor(x, y) == b : U32})))), n: Hp.Ex(Mm.Buffers, x => S.View.of(w, k, N.Prog.two(g), x))) -> S.Bank.of(w, N.Prog.two(g), b, k):
  match h n:
    case Tuple{+x, Tuple{+y, Tuple{c, Tuple{d, e}}}} Tuple{+v2, +a2}:
      (v2, (a2, (x, (y, (Wo.link(g, l, rs, ls, gone, cs, u, w, k, v, v2, G.At.parity(), x, hk, {==}, st, a, a2, c), (Wo.first(g, l, rs, ls, gone, cs, u, w, U32.add(G.At.away(), S.Class(k)), y, hc, st, d), e))))))

def bank(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +b: U32, +hk: Gc.Le(1n+k, 64n), +hc: Wo.Named(U32.add(G.At.away(), S.Class(k))), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: S.Bank.of(u, N.Prog.two(g), b, k)) -> S.Bank.of(w, N.Prog.two(g), b, k):
  match h:
    case Tuple{+v, Tuple{+a, r}}:
      bank.of(g, l, rs, ls, gone, cs, u, w, k, v, b, hk, hc, st, a, r, Wo.view(g, l, rs, ls, gone, cs, u, w, k, v, hk, st, a))

def less(+k: Nat, h: Gc.Le(1n+k, 64n)) -> Gc.Le(k, 64n):
  K.le.trans(k, 1n+k, 64n, K.le.succ(k, k, K.le.refl(k)), h)

def banks.next(k: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +r: U32, +o: Nat, +n: Nat, +hk: Gc.Le(1n+k, 64n), +hc: S.Yes(Classes(1n+k)), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: N.Banks.next(k, u, N.Prog.two(g), r, o, n)) -> N.Banks.next(k, w, N.Prog.two(g), r, o, n):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, b}:
      +t = Re.Told.has(Re.Told.links(), U32.add(G.At.away(), S.Class(1n+p)))
      (bank(g, l, rs, ls, gone, cs, u, w, 1n+p, N.Bank.next(r, o, n, 1n+p), hk, K.and.l(t, Classes(1n+p), hc), st, a), banks.next(p, g, l, rs, ls, gone, cs, u, w, r, o, n, less(1n+p, hk), K.and.r(t, Classes(1n+p), hc), st, b))

def banks.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +r: U32, +o: Nat, +n: Nat, +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: N.Banks.now(u, N.Prog.two(g), r, o, n)) -> N.Banks.now(w, N.Prog.two(g), r, o, n):
  (a, (b, c)) = h
  (a, (Wo.first(g, l, rs, ls, gone, cs, u, w, G.At.parity(), N.Bank.next(r, o, n, 0n), {==}, st, b), banks.next(63n, g, l, rs, ls, gone, cs, u, w, r, o, n, {==}, {==}, st, c)))

def banks() -> Banks.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => miss => +r => +o => +n => h => banks.of(g, l, rs, ls, gone, cs, u, w, r, o, n, Wo.pre(g, l, rs, ls, gone, cs, cs2, u, w, st, miss), h)

# The boards
# ----------

def Older(+x: U32, +e: U32) -> Data:
  Gc.And(N.Board.epoch(x, U32.sub(e, 1)), S.Yes(U32.is_lt(0, e)))

def quiet.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +v: Mm.Buffers, +b: U32, +e: U32, +hk: Gc.Le(1n+k, 64n), +hb: S.Yes(U32.is_lt(b, 2)), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), +a: S.View.of(u, k, N.Prog.two(g), v), h: Hp.Ex(U32, x => Gc.And(S.Link.is(v, N.Prog.two(g), Head(b), x), Gc.Alt(Older(x, e), Gc.And(N.Board.epoch(x, e), {U32.and(x, 29) == 0 : U32})))),
  n: Hp.Ex(Mm.Buffers, x => S.View.of(w, k, N.Prog.two(g), x))) -> N.Board.quiet(w, N.Prog.two(g), b, e, k):
  match h n:
    case Tuple{+x, Tuple{c, d}} Tuple{+v2, +a2}:
      (v2, (a2, (x, (Wo.link(g, l, rs, ls, gone, cs, u, w, k, v, v2, Head(b), x, hk, head.told(b, hb), st, a, a2, c), d))))

def quiet(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +b: U32, +e: U32, +hk: Gc.Le(1n+k, 64n), +hb: S.Yes(U32.is_lt(b, 2)), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: N.Board.quiet(u, N.Prog.two(g), b, e, k)) -> N.Board.quiet(w, N.Prog.two(g), b, e, k):
  match h:
    case Tuple{+v, Tuple{+a, r}}:
      quiet.of(g, l, rs, ls, gone, cs, u, w, k, v, b, e, hk, hb, st, a, r, Wo.view(g, l, rs, ls, gone, cs, u, w, k, v, hk, st, a))

def quiets(k: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: U32, +hk: Gc.Le(k, 64n), +hb: S.Yes(U32.is_lt(b, 2)), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: N.Boards.quiet(k, u, N.Prog.two(g), b, e)) -> N.Boards.quiet(k, w, N.Prog.two(g), b, e):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, r}:
      (quiet(g, l, rs, ls, gone, cs, u, w, p, b, e, hk, hb, st, a), quiets(p, g, l, rs, ls, gone, cs, u, w, b, e, less(p, hk), hb, st, r))

def mode.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +r: U32, +e: U32, +ts: Re.Tasks(), +o: Nat, +m: U32, +ho: Gc.Le(o, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: N.Mode.now(u, N.Prog.two(g), r, e, ts, o, m)) -> N.Mode.now(w, N.Prog.two(g), r, e, ts, o, m):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, b}}:
      Inr{(a, quiets(o, g, l, rs, ls, gone, cs, u, w, r, e, ho, hr, st, b))}

def mode() -> Mode.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => miss => +r => +e => +ts => +o => +m => +ho => +hr => h => mode.of(g, l, rs, ls, gone, cs, u, w, r, e, ts, o, m, ho, hr, Wo.pre(g, l, rs, ls, gone, cs, cs2, u, w, st, miss), h)

def records(ids: List<&2, Nat>, n: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +i: U32, +hk: Gc.Le(1n+k, 64n), +hn: Gc.Le(List.length(&2, Nat, ids), n), +hi: S.Yes(Runs(n, i)), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), +a: S.View.of(u, k, N.Prog.two(g), v), +a2: S.View.of(w, k, N.Prog.two(g), v2), h: S.Board.records(ids, v, N.Prog.two(g), i)) -> S.Board.records(ids, v2, N.Prog.two(g), i):
  match ids n h:
    case Nil{} _ _:
      Unit{}
    case Con{+id, +rest} 0n _:
      K.ff(S.Board.records(Con{id, rest}, v2, N.Prog.two(g), i), hn)
    case Con{+id, +rest} 1n+(+p) Tuple{x, r}:
      (Wo.link(g, l, rs, ls, gone, cs, u, w, k, v, v2, i, S.Bytes(id), hk, K.and.l(Re.Told.has(Re.Told.links(), i), Runs(p, U32.inc(i)), hi), st, a, a2, x), records(rest, p, g, l, rs, ls, gone, cs, u, w, k, v, v2, U32.inc(i), hk, hn, K.and.r(Re.Told.has(Re.Told.links(), i), Runs(p, U32.inc(i)), hi), st, a, a2, r))

def few(x: S.Board, +ts: Re.Tasks(), +k: Nat, h: S.Board.ids.fine(x, ts, k)) -> Gc.Le(List.length(&2, Nat, S.Board.offers(x)), 4n):
  match x h:
    case S.Board{_, _, _, _} Tuple{Tuple{a, _}, _}:
      a

def Shows(+v: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +ts: Re.Tasks(), +k: Nat, +x: U32) -> Data:
  Gc.Alt(Older(x, e), Gc.And(N.Board.epoch(x, e), Hp.Ex(S.Board, y => Gc.And({x == S.Board.word(y, e) : U32}, Gc.And(Gc.And(S.Board.ids.fine(y, ts, k), N.Board.small(y)), S.Board.records(S.Board.offers(y), v, two, U32.add(110, U32.mul(5, b))))))))

def shows(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +b: U32, +e: U32, +ts: Re.Tasks(), +x: U32, +hk: Gc.Le(1n+k, 64n), +hb: S.Yes(U32.is_lt(b, 2)), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), +a: S.View.of(u, k, N.Prog.two(g), v), +a2: S.View.of(w, k, N.Prog.two(g), v2), h: Shows(v, N.Prog.two(g), b, e, ts, k, x)) -> Shows(v2, N.Prog.two(g), b, e, ts, k, x):
  match h:
    case Inl{c}:
      Inl{c}
    case Inr{Tuple{c, Tuple{+y, Tuple{d, Tuple{Tuple{+f, s}, r}}}}}:
      Inr{(c, (y, (d, ((f, s), records(S.Board.offers(y), 4n, g, l, rs, ls, gone, cs, u, w, k, v, v2, U32.add(110, U32.mul(5, b)), hk, few(y, ts, k, f), offers.told(b, hb), st, a, a2, r)))))}

def board.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +v: Mm.Buffers, +b: U32, +e: U32, +ts: Re.Tasks(), +hk: Gc.Le(1n+k, 64n), +hb: S.Yes(U32.is_lt(b, 2)), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), +a: S.View.of(u, k, N.Prog.two(g), v), h: Hp.Ex(U32, x => Gc.And(S.Link.is(v, N.Prog.two(g), Head(b), x), Shows(v, N.Prog.two(g), b, e, ts, k, x))),
  n: Hp.Ex(Mm.Buffers, x => S.View.of(w, k, N.Prog.two(g), x))) -> N.Board.now(w, N.Prog.two(g), b, e, ts, k):
  match h n:
    case Tuple{+x, Tuple{c, d}} Tuple{+v2, +a2}:
      (v2, (a2, (x, (Wo.link(g, l, rs, ls, gone, cs, u, w, k, v, v2, Head(b), x, hk, head.told(b, hb), st, a, a2, c), shows(g, l, rs, ls, gone, cs, u, w, k, v, v2, b, e, ts, x, hk, hb, st, a, a2, d)))))

def board(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +b: U32, +e: U32, +ts: Re.Tasks(), +hk: Gc.Le(1n+k, 64n), +hb: S.Yes(U32.is_lt(b, 2)), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: N.Board.now(u, N.Prog.two(g), b, e, ts, k)) -> N.Board.now(w, N.Prog.two(g), b, e, ts, k):
  match h:
    case Tuple{+v, Tuple{+a, r}}:
      board.of(g, l, rs, ls, gone, cs, u, w, k, v, b, e, ts, hk, hb, st, a, r, Wo.view(g, l, rs, ls, gone, cs, u, w, k, v, hk, st, a))

def boards.of(k: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: U32, +ts: Re.Tasks(), +hk: Gc.Le(k, 64n), +hb: S.Yes(U32.is_lt(b, 2)), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: N.Boards.now(k, u, N.Prog.two(g), b, e, ts)) -> N.Boards.now(k, w, N.Prog.two(g), b, e, ts):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, r}:
      (board(g, l, rs, ls, gone, cs, u, w, p, b, e, ts, hk, hb, st, a), boards.of(p, g, l, rs, ls, gone, cs, u, w, b, e, ts, less(p, hk), hb, st, r))

def boards() -> Boards.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => miss => +k => +b => +e => +ts => +hk => +hb => h => boards.of(k, g, l, rs, ls, gone, cs, u, w, b, e, ts, hk, hb, Wo.pre(g, l, rs, ls, gone, cs, cs2, u, w, st, miss), h)

# What the lanes read
# -------------------

def read.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +w0: Nat, +ts: Re.Tasks(), +hw: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(N.Other(r), 2)), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: N.Read.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, u)) -> N.Read.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, w):
  match h:
    case Tuple{Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, a}}}}, Tuple{+t0, Tuple{b, d}}}:
      ((m, (p, (k, (c, firsts.of(g, l, rs, ls, gone, cs, u, w, N.Other(r), e, w0, m, p, k, c, hr, st, a))))), (t0, (boards.of(w0, g, l, rs, ls, gone, cs, u, w, N.Other(r), e, t0, hw, hr, st, b), d)))

def read() -> Read.law():
  +g => +q => +s => +r => +e => +wd => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => miss => +o => +w0 => +ts => _ => +hw => +hr => h => read.of(g, l, rs, ls, gone, cs, u, w, q, s, r, e, wd, o, w0, ts, hw, other(r, hr), Wo.pre(g, l, rs, ls, gone, cs, cs2, u, w, st, miss), h)
