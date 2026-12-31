# What stays of the state: the boards, the banks and the numbers in control
# =========================================================================
#
# See ./lanes_rest.bend: u and cs are before the turn of the lane l, w and cs2 after it.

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
import ./lanes_rest_pieces.bend as Pi
import ./lanes_rest_record.bend as Rd
import ./lanes_rest_lines.bend as Ln
import ../../../../Shared/proofs/max.bend as Mx
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_boots_act.bend as Ac

# These clauses read only control, and of the cells only what the lanes have there. The turn writes no word of a board, a bank, an epoch or a width (Re.Links.miss).

# LAW. The boards of the lanes before l, which had their turn
def Boards.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.boards(ls) ->
    @+k: Nat -> @+b: U32 -> @+e: U32 -> @+ts: Re.Tasks() -> Gc.Le(k, 64n) -> S.Yes(U32.is_lt(b, 2)) -> N.Boards.now(k, u, N.Prog.two(g), b, e, ts) -> N.Boards.now(k, w, N.Prog.two(g), b, e, ts)

# LAW. What the boards say of the pages, for the lanes from 1 to k: all before l, as l itself may get its space in this turn. p, n and c are the pieces that the first lane has
def Pages.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.boards(ls) ->
    @+k: Nat -> @+b: U32 -> @+e: U32 -> @+p: U32 -> @+n: U32 -> @+c: U32 -> @+m: U32 -> N.Pieces.are(u, N.Prog.two(g), m, p, n, c, cs) -> N.Class.now(u, N.Prog.two(g)) -> Gc.Alt({k == 0n : Nat}, Gc.Le(1n+k, l)) -> S.Yes(U32.is_lt(b, 2)) -> N.Boards.pages(k, u, N.Prog.two(g), b, e, cs, p, n, c) -> N.Boards.pages(k, w, N.Prog.two(g), b, e, cs2, p, n, c)

# LAW. What the lanes read
def Read.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.boards(ls) ->
    @+o: Nat -> @+w0: Nat -> @+ts: Re.Tasks() -> Gc.Le(1n+l, o) -> Gc.Le(w0, 64n) -> S.Yes(U32.is_lt(r, 2)) -> N.Read.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, u) -> N.Read.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, w)

# LAW. Who takes what. The records of the tasks that are due say the same (Recs.harmless)
def Deal.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.boards(ls) ->
    @+o: Nat -> @+w0: Nat -> @+ts: Re.Tasks() -> Gc.Le(1n+l, o) -> Gc.Le(w0, 64n) -> Gc.Le(wd, 64n) -> S.Yes(U32.is_lt(r, 2)) -> Re.Recs.harmless(rs, S.Tasks.owns(Re.Tasks.but(ts, l)), u) -> N.Deal.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, cs, u) -> N.Deal.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, cs2, w)

# LAW. The words that the first lane says to all
def Firsts.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.boards(ls) ->
    @+b: U32 -> @+e: U32 -> @+n: Nat -> @+m: U32 -> @+p: U32 -> @+k: U32 -> @+c: U32 -> S.Yes(U32.is_lt(b, 2)) -> N.Firsts(u, N.Prog.two(g), b, e, n, m, p, k, c) -> N.Firsts(w, N.Prog.two(g), b, e, n, m, p, k, c)

# LAW. The banks
def Banks.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.boards(ls) ->
    @+r: U32 -> @+o: Nat -> @+n: Nat -> N.Banks.now(u, N.Prog.two(g), r, o, n) -> N.Banks.now(w, N.Prog.two(g), r, o, n)

# LAW. The mode
def Mode.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.boards(ls) ->
    @+r: U32 -> @+e: U32 -> @+ts: Re.Tasks() -> @+o: Nat -> @+m: U32 -> Gc.Le(o, 64n) -> S.Yes(U32.is_lt(r, 2)) -> N.Mode.now(u, N.Prog.two(g), r, e, ts, o, m) -> N.Mode.now(w, N.Prog.two(g), r, e, ts, o, m)

# Proofs
# ======

# n words from i on are words that the state names
def Runs(n: Nat, +i: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Re.Told.has(Re.Bank.links(), i) && Runs(p, U32.inc(i))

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
      Re.Told.has(Re.Bank.links(), U32.add(G.At.away(), S.Class(p))) && Classes(p)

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
      +t = Re.Told.has(Re.Bank.links(), U32.add(G.At.away(), S.Class(1n+p)))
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
      (Wo.link(g, l, rs, ls, gone, cs, u, w, k, v, v2, i, S.Bytes(id), hk, K.and.l(Re.Told.has(Re.Bank.links(), i), Runs(p, U32.inc(i)), hi), st, a, a2, x), records(rest, p, g, l, rs, ls, gone, cs, u, w, k, v, v2, U32.inc(i), hk, hn, K.and.r(Re.Told.has(Re.Bank.links(), i), Runs(p, U32.inc(i)), hi), st, a, a2, r))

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

def read.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +w0: Nat, +ts: Re.Tasks(), +hw: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(N.Other(r), 2)), +ho: Gc.Le(1n+l, o), +pr: Ln.Pre(g, l, rs, ls, gone, cs, u, w), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: N.Read.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, u)) -> N.Read.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, w):
  match h:
    case Tuple{li, Tuple{Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, a}}}}, Tuple{+t0, Tuple{b, d}}}}:
      (Ln.lines.behind(o, w0, g, l, rs, ls, gone, cs, u, w, N.Other(r), e, ho, hw, pr, li), ((m, (p, (k, (c, firsts.of(g, l, rs, ls, gone, cs, u, w, N.Other(r), e, w0, m, p, k, c, hr, st, a))))), (t0, (boards.of(w0, g, l, rs, ls, gone, cs, u, w, N.Other(r), e, t0, hw, hr, st, b), d))))

def read() -> Read.law():
  +g => +q => +s => +r => +e => +wd => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => miss => +o => +w0 => +ts => +ho => +hw => +hr => h => read.of(g, l, rs, ls, gone, cs, u, w, q, s, r, e, wd, o, w0, ts, hw, other(r, hr), ho, Ln.pre(g, l, rs, ls, gone, cs, cs2, u, w, st), Wo.pre(g, l, rs, ls, gone, cs, cs2, u, w, st, miss), h)

# The pages
# ---------

def Free(+i: Nat, +cs: S.Cells, +p: U32, +n: U32, +c: U32) -> Data:
  Gc.And({S.Spaces.of(N.Cells.lanes(cs), 1n+i) == None{} : Maybe<&2, S.Space>}, Gc.Alt(Gc.Le(1n+U32.to_nat(n), 1n+i), N.Notes.have(N.Cells.notes(cs), N.Piece.spot(i, p, c))))

def free.in(cs: S.Cells, +i: Nat, +p: U32, +n: U32, +c: U32, h: N.Piece.free(i, cs, p, n, c)) -> Free(i, cs, p, n, c):
  match cs:
    case S.Cells{_, _, _, _}:
      h

def free.out(cs: S.Cells, +i: Nat, +p: U32, +n: U32, +c: U32, h: Free(i, cs, p, n, c)) -> N.Piece.free(i, cs, p, n, c):
  match cs:
    case S.Cells{_, _, _, _}:
      h

def after.of(l: Nat, j: Nat, h: Gc.Le(1n+j, l)) -> {Nat.is_eq(l, j) == False{} : Bool}:
  match l j h:
    case 0n j no:
      K.ff({Nat.is_eq(0n, j) == False{} : Bool}, no)
    case 1n+_ 0n _:
      {==}
    case 1n+a 1n+b h:
      after.of(a, b, h)

# what holds of the lanes from 1 to k, which are before l
def Before(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +m: U32, +p: U32, +n: U32, +c: U32) -> Data:
  Gc.And(Gc.And(N.Class.now(u, N.Prog.two(g)), N.Pieces.are(u, N.Prog.two(g), m, p, n, c, cs)), Gc.And(Re.Cells.step(N.Prog.layout(g), l, rs, gone, cs, cs2), Re.Gone.right(l, g, gone, cs, u)))

def note.if(+cs2: S.Cells, +gone: Re.Spots(), +i: Nat, +p: U32, +c: U32, h: Gc.Alt(Gc.Spots.has(N.Cells.notes(cs2), Pi.At(i, p, c), Pi.Size(c)), Gc.Spots.has(gone, Pi.At(i, p, c), Pi.Size(c))), no: Gc.Spots.has(gone, Pi.At(i, p, c), Pi.Size(c)) -> Empty) -> N.Notes.have(N.Cells.notes(cs2), N.Piece.spot(i, p, c)):
  match h:
    case Inl{a}:
      Pi.has.have(N.Cells.notes(cs2), Pi.At(i, p, c), Pi.Size(c), a)
    case Inr{a}:
      Empty.absurd(N.Notes.have(N.Cells.notes(cs2), N.Piece.spot(i, p, c)), no(a))

def Note(+cs: S.Cells, +i: Nat, +p: U32, +n: U32, +c: U32) -> Data:
  Gc.Alt(Gc.Le(1n+U32.to_nat(n), 1n+i), N.Notes.have(N.Cells.notes(cs), N.Piece.spot(i, p, c)))

def few.pages(+u: Mm.Buffers, +two: Nat, +c: U32, h: N.Class.now(u, two), k: S.Link.is(u, two, G.At.class(), c)) -> S.Yes(U32.is_lt(c, 4)):
  match h:
    case Tuple{+x, Tuple{a, b}}:
      %Pi.same.word(u, two, G.At.class(), x, c, a, k) : S.Yes(U32.is_lt(_, 4))
      b

def note.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +i: Nat, +m: U32, +p: U32, +n: U32, +c: U32, +hi: Gc.Le(2n+i, l), +cl: N.Class.now(u, N.Prog.two(g)), +cst: Re.Cells.step(N.Prog.layout(g), l, rs, gone, cs, cs2), +gr: Re.Gone.right(l, g, gone, cs, u), a: N.Pieces.are(u, N.Prog.two(g), m, p, n, c, cs), h: Note(cs, i, p, n, c)) -> Note(cs2, i, p, n, c):
  match a h:
    case _ Inl{e}:
      Inl{e}
    case Inr{Tuple{_, Tuple{e, _}}} _:
      Inl{(%Equal.sym(U32, n, 0, e) : Gc.Le(1n+U32.to_nat(_), 1n+i); K.le.of_zero(i))}
    case Inl{Tuple{_, Tuple{+hp, Tuple{_, Tuple{+hk, _}}}}} Inr{x}:
      Inr{note.if(cs2, gone, i, p, c, Pi.note(N.Prog.layout(g), l, rs, gone, cs, cs2, Pi.At(i, p, c), Pi.Size(c), cst, Pi.have.has(N.Cells.notes(cs), Pi.At(i, p, c), Pi.Size(c), x)), q => Pi.gone.not(l, g, gone, cs, u, i, p, c, Pi.Size(c), hi, few.pages(u, N.Prog.two(g), c, cl, hk), hp, hk, gr, q))}

def Page(+x: U32, +e: U32, +i: Nat, +p: U32, +n: U32, +c: U32, -free: Data, +ms: Maybe<&2, S.Space>) -> Data:
  Gc.Alt(Gc.And(Older(x, e), free), Gc.And(Gc.And(N.Board.epoch(x, e), Gc.Alt(Gc.Le(1n+i, U32.to_nat(n)), Gc.And({U32.and(x, 1) == 0 : U32}, {U32.and(U32.shrn(x, 5n), 2047) == 0 : U32}))), Gc.And(Gc.Le(U32.to_nat(U32.and(U32.shrn(x, 5n), 2047)), N.Piece.pages(c)), Gc.Alt({ms == None{} : Maybe<&2, S.Space>}, Hp.Ex(S.Space, s => Gc.And({ms == Some{s} : Maybe<&2, S.Space>},
    Gc.Le(N.Space.old(s), Nat.add(Nat.mul(U32.to_nat(U32.and(U32.shrn(x, 5n), 2047)), N.Page.words()), N.Spot.start(N.Piece.spot(i, p, c))))))))))

def page.free(+x: U32, +e: U32, +i: Nat, +p: U32, +n: U32, +c: U32, -A: Data, -B: Data, +ms: Maybe<&2, S.Space>, f: A -> B, h: Page(x, e, i, p, n, c, A, ms)) -> Page(x, e, i, p, n, c, B, ms):
  match h:
    case Inl{Tuple{a, b}}:
      Inl{(a, f(b))}
    case Inr{a}:
      Inr{a}

def free(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +i: Nat, +m: U32, +p: U32, +n: U32, +c: U32, +hi: Gc.Le(2n+i, l), +bf: Before(g, l, rs, ls, gone, cs, u, w, cs2, m, p, n, c), +same: {S.Spaces.of(N.Cells.lanes(cs), 1n+i) == S.Spaces.of(N.Cells.lanes(cs2), 1n+i) : Maybe<&2, S.Space>}, h: Free(i, cs, p, n, c)) -> Free(i, cs2, p, n, c):
  match bf h:
    case Tuple{Tuple{+cl, +a}, Tuple{+cst, +gr}} Tuple{x, y}:
      ((%same : {_ == None{} : Maybe<&2, S.Space>}; x), note.of(g, l, rs, ls, gone, cs, u, w, cs2, i, m, p, n, c, hi, cl, cst, gr, a, y))

def step.same(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +i: Nat, +m: U32, +p: U32, +n: U32, +c: U32, +hi: Gc.Le(2n+i, l), bf: Before(g, l, rs, ls, gone, cs, u, w, cs2, m, p, n, c)) -> {S.Spaces.of(N.Cells.lanes(cs), 1n+i) == S.Spaces.of(N.Cells.lanes(cs2), 1n+i) : Maybe<&2, S.Space>}:
  match bf:
    case Tuple{_, Tuple{cst, _}}:
      Pi.space(N.Prog.layout(g), l, rs, gone, cs, cs2, 1n+i, after.of(l, 1n+i, hi), cst)

def lane.link.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +q: U32, +x: U32, +v: Mm.Buffers, +hk: Gc.Le(1n+k, 64n), +hq: Wo.Named(q), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), +a: S.View.of(u, k, N.Prog.two(g), v), b: S.Link.is(v, N.Prog.two(g), q, x), n: Hp.Ex(Mm.Buffers, y => S.View.of(w, k, N.Prog.two(g), y))) -> N.Lane.link(w, N.Prog.two(g), k, q, x):
  match n:
    case Tuple{+v2, +a2}:
      (v2, (a2, Wo.link(g, l, rs, ls, gone, cs, u, w, k, v, v2, q, x, hk, hq, st, a, a2, b)))

def lane.link(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +q: U32, +x: U32, +hk: Gc.Le(1n+k, 64n), +hq: Wo.Named(q), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: N.Lane.link(u, N.Prog.two(g), k, q, x)) -> N.Lane.link(w, N.Prog.two(g), k, q, x):
  match h:
    case Tuple{+v, Tuple{+a, b}}:
      lane.link.of(g, l, rs, ls, gone, cs, u, w, k, q, x, v, hk, hq, st, a, b, Wo.view(g, l, rs, ls, gone, cs, u, w, k, v, hk, st, a))

def page.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +i: Nat, +b: U32, +e: U32, +m: U32, +p: U32, +n: U32, +c: U32, +x: U32, +hi: Gc.Le(2n+i, l), +bf: Before(g, l, rs, ls, gone, cs, u, w, cs2, m, p, n, c), h: Page(x, e, i, p, n, c, N.Piece.free(i, cs, p, n, c), S.Spaces.of(N.Cells.lanes(cs), 1n+i))) -> Page(x, e, i, p, n, c, N.Piece.free(i, cs2, p, n, c), S.Spaces.of(N.Cells.lanes(cs2), 1n+i)):
  +same = step.same(g, l, rs, ls, gone, cs, u, w, cs2, i, m, p, n, c, hi, bf)
  %same : Page(x, e, i, p, n, c, N.Piece.free(i, cs2, p, n, c), _)
  page.free(x, e, i, p, n, c, N.Piece.free(i, cs, p, n, c), N.Piece.free(i, cs2, p, n, c), S.Spaces.of(N.Cells.lanes(cs), 1n+i), y => free.out(cs2, i, p, n, c, free(g, l, rs, ls, gone, cs, u, w, cs2, i, m, p, n, c, hi, bf, same, free.in(cs, i, p, n, c, y))), h)

def page(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +i: Nat, +b: U32, +e: U32, +m: U32, +p: U32, +n: U32, +c: U32, +hl: Gc.Le(1n+l, 64n), +hb: S.Yes(U32.is_lt(b, 2)), +hi: Gc.Le(2n+i, l), +bf: Before(g, l, rs, ls, gone, cs, u, w, cs2, m, p, n, c), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: N.Board.pages(u, N.Prog.two(g), b, e, cs, p, n, c, i)) -> N.Board.pages(w, N.Prog.two(g), b, e, cs2, p, n, c, i):
  match h:
    case Tuple{+x, Tuple{a, r}}:
      (x, (lane.link(g, l, rs, ls, gone, cs, u, w, 1n+i, Head(b), x, K.le.trans(2n+i, l, 64n, hi, less(l, hl)), head.told(b, hb), st, a), page.of(g, l, rs, ls, gone, cs, u, w, cs2, i, b, e, m, p, n, c, x, hi, bf, r)))

def under(+i: Nat, +l: Nat, h: Gc.Alt({1n+i == 0n : Nat}, Gc.Le(2n+i, l))) -> Gc.Le(2n+i, l):
  match h:
    case Inl{e}:
      K.ff(Gc.Le(2n+i, l), Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 1n+i, 0n, e))
    case Inr{e}:
      e

def pages.of(k: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +b: U32, +e: U32, +m: U32, +p: U32, +n: U32, +c: U32, +hl: Gc.Le(1n+l, 64n), +hb: S.Yes(U32.is_lt(b, 2)), +hk: Gc.Alt({k == 0n : Nat}, Gc.Le(1n+k, l)), +bf: Before(g, l, rs, ls, gone, cs, u, w, cs2, m, p, n, c), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: N.Boards.pages(k, u, N.Prog.two(g), b, e, cs, p, n, c)) -> N.Boards.pages(k, w, N.Prog.two(g), b, e, cs2, p, n, c):
  match k h:
    case 0n _:
      Unit{}
    case 1n++i Tuple{a, r}:
      +hi = under(i, l, hk)
      (page(g, l, rs, ls, gone, cs, u, w, cs2, i, b, e, m, p, n, c, hl, hb, hi, bf, st, a), pages.of(i, g, l, rs, ls, gone, cs, u, w, cs2, b, e, m, p, n, c, hl, hb, Inr{K.le.trans(1n+i, 2n+i, l, K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), hi)}, bf, st, r))

def pages.all(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +miss: Re.Links.boards(ls), +m: U32, +p: U32, +n: U32, +c: U32, +pa: N.Pieces.are(u, N.Prog.two(g), m, p, n, c, cs), +cl: N.Class.now(u, N.Prog.two(g)), +k: Nat, +b: U32, +e: U32, +hk: Gc.Alt({k == 0n : Nat}, Gc.Le(1n+k, l)), +hb: S.Yes(U32.is_lt(b, 2)), h: N.Boards.pages(k, u, N.Prog.two(g), b, e, cs, p, n, c)) -> N.Boards.pages(k, w, N.Prog.two(g), b, e, cs2, p, n, c):
  match st:
    case Tuple{Tuple{+hl, _}, Tuple{_, Tuple{+cst, Tuple{Tuple{+gr, _}, _}}}}:
      pages.of(k, g, l, rs, ls, gone, cs, u, w, cs2, b, e, m, p, n, c, hl, hb, hk, ((cl, pa), (cst, gr)), Wo.pre(g, l, rs, ls, gone, cs, cs2, u, w, st, miss), h)

def pages() -> Pages.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +miss => +k => +b => +e => +p => +n => +c => +m => +pa => +cl => +hk => +hb => h => pages.all(g, l, rs, ls, gone, cs, u, w, cs2, st, miss, m, p, n, c, pa, cl, k, b, e, hk, hb, h)

# Who takes what
# --------------

def place(b: Bool, n: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +x: U32, +hk: Gc.Le(1n+k, 64n), +hn: Gc.Le(1n+n, 5n), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: Bt.Slot.is(u, N.Prog.two(g), k, Bt.Place(b, n), x)) -> Bt.Slot.is(w, N.Prog.two(g), k, Bt.Place(b, n), x):
  match b n:
    case False{} 0n:
      Wo.slot(g, l, rs, ls, gone, cs, u, w, k, 109, x, hk, {==}, st, h)
    case False{} 1n:
      Wo.slot(g, l, rs, ls, gone, cs, u, w, k, 110, x, hk, {==}, st, h)
    case False{} 2n:
      Wo.slot(g, l, rs, ls, gone, cs, u, w, k, 111, x, hk, {==}, st, h)
    case False{} 3n:
      Wo.slot(g, l, rs, ls, gone, cs, u, w, k, 112, x, hk, {==}, st, h)
    case False{} 4n:
      Wo.slot(g, l, rs, ls, gone, cs, u, w, k, 113, x, hk, {==}, st, h)
    case False{} 5n+(+p):
      K.ff(Bt.Slot.is(w, N.Prog.two(g), k, Bt.Place(False{}, 5n+p), x), hn)
    case True{} 0n:
      Wo.slot(g, l, rs, ls, gone, cs, u, w, k, 114, x, hk, {==}, st, h)
    case True{} 1n:
      Wo.slot(g, l, rs, ls, gone, cs, u, w, k, 115, x, hk, {==}, st, h)
    case True{} 2n:
      Wo.slot(g, l, rs, ls, gone, cs, u, w, k, 116, x, hk, {==}, st, h)
    case True{} 3n:
      Wo.slot(g, l, rs, ls, gone, cs, u, w, k, 117, x, hk, {==}, st, h)
    case True{} 4n:
      Wo.slot(g, l, rs, ls, gone, cs, u, w, k, 118, x, hk, {==}, st, h)
    case True{} 5n+(+p):
      K.ff(Bt.Slot.is(w, N.Prog.two(g), k, Bt.Place(True{}, 5n+p), x), hn)

def shown(xs: List<&2, U32>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +b: Bool, +e: U32, +hk: Gc.Le(Nat.add(k, List.length(&2, U32, xs)), 64n), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: Bt.Shown(xs, k, u, N.Prog.two(g), b, e)) -> Bt.Shown(xs, k, w, N.Prog.two(g), b, e):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{Tuple{+z, Tuple{a, c}}, r}:
      +n = List.length(&2, U32, rest)
      +m = {(%K.add.succ(k, n) : Gc.Le(_, 64n); hk) : Gc.Le(1n+Nat.add(k, n), 64n)}
      ((z, (place(b, 0n, g, l, rs, ls, gone, cs, u, w, k, z, K.le.trans(1n+k, 1n+Nat.add(k, n), 64n, K.le.add(k, n), m), {==}, st, a), c)), shown(rest, g, l, rs, ls, gone, cs, u, w, 1n+k, b, e, m, st, r))

# a lane that has an offer is on a board
def there(j: Nat, xs: List<&2, U32>, +k: Nat, h: S.Yes(Nat.is_lt(k, As.Open(Gr.Nth(j, xs))))) -> Gc.Le(1n+j, List.length(&2, U32, xs)):
  match j xs:
    case +j Nil{}:
      K.lt.zero(Gc.Le(1n+j, 0n), k, h)
    case 0n Con{_, rest}:
      K.le.of_zero(List.length(&2, U32, rest))
    case 1n+p Con{_, rest}:
      there(p, rest, k, h)

def offer.lane(+xs: List<&2, U32>, +l: Nat, +j: Nat, +k: Nat, h: As.Takes(xs, l, j, k)) -> Gc.Le(1n+j, List.length(&2, U32, xs)):
  match h:
    case Tuple{_, Tuple{_, c}}:
      there(j, xs, k, c)

# The task of another lane
# ------------------------

def before(j: Nat, l: Nat, h: Gc.Le(1n+j, l)) -> {Nat.is_eq(j, l) == False{} : Bool}:
  match j l h:
    case j 0n no:
      K.ff({Nat.is_eq(j, 0n) == False{} : Bool}, no)
    case 0n 1n+_ _:
      {==}
    case 1n+a 1n+b h:
      before(a, b, h)

def or.right(a: Bool, +b: Bool, h: S.Yes(b)) -> S.Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def owned.next(b: Bool, own: Maybe<&2, S.Own>, +h: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +r: Re.Tasks(), +id: Nat, e: S.Yes(S.Nats.has(S.Tasks.owns(r), id))) -> S.Yes(S.Nats.has(S.Tasks.owns(Bool.pick(Re.Tasks(), b, Con{S.Task{own, h, p, es}, r}, r)), id)):
  match b own:
    case False{} _:
      e
    case True{} None{}:
      e
    case True{} Some{S.Own{+i, _, _}}:
      or.right(Nat.is_eq(id, i), S.Nats.has(S.Tasks.owns(r), id), e)

def Mine(+id: Nat, +f: S.Offer, +fs: S.Frames(), +i: Nat, +p: S.Point, +es: List<&2, S.Entry>) -> S.Task:
  S.Task{Some{S.Own{id, f, fs}}, S.Hand.runs{i}, p, es}

def owned.head(+rest: Re.Tasks(), +l: Nat, +id: Nat, +f: S.Offer, +fs: S.Frames(), +i: Nat, +p: S.Point, +es: List<&2, S.Entry>, +ne: {Nat.is_eq(l, i) == False{} : Bool}) -> S.Yes(S.Nats.has(S.Tasks.owns(Re.Tasks.but(Con{Mine(id, f, fs, i, p, es), rest}, l)), id)):
  +r = Re.Tasks.but(rest, l)
  %Equal.sym(Bool, Nat.is_eq(l, i), False{}, ne) : S.Yes(S.Nats.has(S.Tasks.owns(Bool.pick(Re.Tasks(), Bool.not(Bool.or(_, False{})), Con{Mine(id, f, fs, i, p, es), r}, r)), id))
  %Equal.sym(Bool, Nat.is_eq(id, id), True{}, K.eq.refl(id)) : S.Yes(Bool.or(_, S.Nats.has(S.Tasks.owns(r), id)))
  {==}

def owned(ts: Re.Tasks(), +l: Nat, +id: Nat, +f: S.Offer, +fs: S.Frames(), +i: Nat, +p: S.Point, +es: List<&2, S.Entry>, +ne: {Nat.is_eq(l, i) == False{} : Bool}, h: N.Task.in(ts, Mine(id, f, fs, i, p, es))) -> S.Yes(S.Nats.has(S.Tasks.owns(Re.Tasks.but(ts, l)), id)):
  match ts h:
    case Nil{} no:
      Empty.absurd(S.Yes(S.Nats.has(S.Tasks.owns(Nil{}), id)), no)
    case Con{+x, +rest} Inl{e}:
      %Equal.sym(S.Task, x, Mine(id, f, fs, i, p, es), e) : S.Yes(S.Nats.has(S.Tasks.owns(Re.Tasks.but(Con{_, rest}, l)), id))
      owned.head(rest, l, id, f, fs, i, p, es, ne)
    case Con{S.Task{+own, +h, +q, +zs}, +rest} Inr{r}:
      owned.next(Re.Hand.not(Re.Hand.lanes(h), l), own, h, q, zs, Re.Tasks.but(rest, l), id, owned(rest, l, id, f, fs, i, p, es, ne, r))

# what the turn of l is for the lanes behind it
def Behind(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +ts: Re.Tasks()) -> Data:
  Gc.And(Gc.And(Wo.Pre(g, l, rs, ls, gone, cs, u, w), Re.Recs.harmless(rs, S.Tasks.owns(Re.Tasks.but(ts, l)), u)), Gc.And(Re.Cells.step(N.Prog.layout(g), l, rs, gone, cs, cs2), Gc.And(Re.Gone.right(l, g, gone, cs, u), Re.Recs.now(rs, cs, u, w))))

def due(t: S.Task, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +ts: Re.Tasks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +be: Behind(g, l, rs, ls, gone, cs, u, w, cs2, ts), i: N.Task.in(ts, t), h: N.Task.due(N.Turn{g, q, s, r, e, wd}, o, cs, u, t)) -> N.Task.due(N.Turn{g, q, s, r, e, wd}, o, cs2, w, t):
  match t be h:
    case S.Task{Some{S.Own{+id, +f, +fs}}, S.Hand.runs{+n}, +p, +es} Tuple{Tuple{+st, +ha}, Tuple{+cst, Tuple{+gr, +rn}}} Tuple{Tuple{+h0, h1}, Tuple{c, Tuple{rec, Tuple{+xs, Tuple{+j, Tuple{+k, Tuple{+hk, Tuple{sh, Tuple{+len, Tuple{+tk, sl}}}}}}}}}}:
      +b = U32.is_eq(N.Other(r), 1)
      +hx = {K.le.trans(List.length(&2, U32, xs), wd, 64n, len, hw) : Gc.Le(List.length(&2, U32, xs), 64n)}
      ((h0, h1), (c, (Rd.at(g, l, rs, gone, cs, cs2, u, w, S.Tasks.owns(Re.Tasks.but(ts, l)), id, S.Offer.frame(f), fs, owned(ts, l, id, f, fs, n, p, es, before(l, n, K.le.trans(1n+l, o, n, ho, h0)), i), ha, cst, gr, rn, rec),
        (xs, (j, (k, (hk, (shown(xs, g, l, rs, ls, gone, cs, u, w, 0n, b, e, hx, st, sh), (len, (tk, place(b, 1n+k, g, l, rs, ls, gone, cs, u, w, j, S.Bytes(id), K.le.trans(1n+j, List.length(&2, U32, xs), 64n, offer.lane(xs, n, j, k, tk), hx), hk, st, sl)))))))))))
    case S.Task{None{}, _, _, _} _ no:
      no
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.parks{}, _, _} _ no:
      no
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.leaves{_}, _, _} _ no:
      no
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.left{}, _, _} _ no:
      no

def takers(n: Nat, +k: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +ts: Re.Tasks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +xs: List<&2, U32>, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +be: Behind(g, l, rs, ls, gone, cs, u, w, cs2, ts), h: N.Takers.now(n, k, N.Turn{g, q, s, r, e, wd}, o, cs, u, xs, ts)) -> N.Takers.now(n, k, N.Turn{g, q, s, r, e, wd}, o, cs2, w, xs, ts):
  match n h:
    case 0n _:
      Unit{}
    case 1n+p Tuple{Inl{a}, c}:
      (Inl{a}, takers(p, 1n+k, g, l, rs, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, xs, ho, hw, be, c))
    case 1n+p Tuple{Inr{Inl{a}}, c}:
      (Inr{Inl{a}}, takers(p, 1n+k, g, l, rs, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, xs, ho, hw, be, c))
    case 1n+p Tuple{Inr{Inr{Tuple{+t, Tuple{+i, Tuple{a, d}}}}}, c}:
      (Inr{Inr{(t, (i, (a, due(t, g, l, rs, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, ho, hw, be, i, d))))}}, takers(p, 1n+k, g, l, rs, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, xs, ho, hw, be, c))

def deal.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +ts: Re.Tasks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +w0: Nat, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +be: Behind(g, l, rs, ls, gone, cs, u, w, cs2, ts), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: N.Deal.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, cs, u)) -> N.Deal.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, cs2, w):
  match h:
    case Tuple{+xs, Tuple{a, Tuple{+c, d}}}:
      +hx = {(%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(wd, w0), c) : Gc.Le(_, 64n); K.le.trans(Nat.min(wd, w0), wd, 64n, Mx.min.l(wd, w0), hw)) : Gc.Le(List.length(&2, U32, xs), 64n)}
      (xs, (shown(xs, g, l, rs, ls, gone, cs, u, w, 0n, U32.is_eq(N.Other(r), 1), e, hx, st, a), (c, takers(Nat.sub(wd, o), o, g, l, rs, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, xs, ho, hw, be, d))))

def behind(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +ts: Re.Tasks(), +pr: Wo.Pre(g, l, rs, ls, gone, cs, u, w), +ha: Re.Recs.harmless(rs, S.Tasks.owns(Re.Tasks.but(ts, l)), u), st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w)) -> Behind(g, l, rs, ls, gone, cs, u, w, cs2, ts):
  match st:
    case Tuple{_, Tuple{_, Tuple{+cst, Tuple{Tuple{+gr, +rn}, _}}}}:
      ((pr, ha), (cst, (gr, rn)))

def deal() -> Deal.law():
  +g => +q => +s => +r => +e => +wd => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +miss => +o => +w0 => +ts => +ho => _ => +hw => _ => +ha => h =>
    deal.of(g, l, rs, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, w0, ho, hw, behind(g, l, rs, ls, gone, cs, u, w, cs2, ts, Wo.pre(g, l, rs, ls, gone, cs, cs2, u, w, st, miss), ha, st), Wo.pre(g, l, rs, ls, gone, cs, cs2, u, w, st, miss), h)
