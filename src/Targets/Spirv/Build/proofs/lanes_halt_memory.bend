# The way into a stop: what the memory holds
# ==========================================
#
# The memory does not change when the first lane stops the others, but it is said in another way: the shown cells behind o are old cells of the stop now, and only those before o are shown. Here: the words of the call and the
# watched frames hold what they held, and with the registers and the numbers of Halt this is the memory of a stop (Halted.memory of lanes_now.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/group.bend as G
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_halt_cells.bend as Hc
import ./lanes_halt_moves.bend as Hm
import ./lanes_halt_into.bend as Hi
import ./lanes_halt_gaps.bend as Hg
import ./lanes_halt_pieces.bend as Hq
import ./lanes_halt_start.bend as Hs
import ./lanes_halt_numbers.bend as Hn

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Lanes() -> Data:
  List<&2, S.Lane>

# The shown cells before o
# ------------------------

# the text of the state names them by where they end
def low.pick(c: Bool, d: Bool, +a: Nat, +n: Nat, +o: Nat, +ls: Spots(), +one: Gc.Le(1n, n), t: Gc.Alt(Gc.Le(Nat.add(n, a), o), Gc.Le(o, a)), +ec: {Nat.is_le(Nat.add(n, a), o) == c : Bool}, +ed: {Nat.is_le(o, a) == d : Bool}) ->
  {Bool.pick(Spots(), c, Con{Gc.Spot{a, n}, ls}, ls) == Bool.pick(Spots(), d, ls, Con{Gc.Spot{a, n}, ls}) : Spots()}:
  match c d t:
    case True{} False{} _:
      {==}
    case False{} True{} _:
      {==}
    case True{} True{} _:
      Hc.no.before(({Con{Gc.Spot{a, n}, ls} == ls : Spots()}), a, o, n, one, ec, ed)
    case False{} False{} Inl{+e}:
      K.ff(({ls == Con{Gc.Spot{a, n}, ls} : Spots()}), Equal.trans(Bool, False{}, Nat.is_le(Nat.add(n, a), o), True{}, Equal.sym(Bool, Nat.is_le(Nat.add(n, a), o), False{}, ec), e))
    case False{} False{} Inr{+e}:
      K.ff(({ls == Con{Gc.Spot{a, n}, ls} : Spots()}), Equal.trans(Bool, False{}, Nat.is_le(o, a), True{}, Equal.sym(Bool, Nat.is_le(o, a), False{}, ed), e))

def low.same(ks: Spots(), +lo: Nat, +o: Nat, h: Hi.Sides(ks, lo, o)) -> {N.Shown.low(ks, o) == Hi.Low(ks, o) : Spots()}:
  match ks h:
    case Nil{} _:
      {==}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{+one, Tuple{_, t}}, +r}:
      %low.same(rest, lo, o, r) : {N.Shown.low(Con{Gc.Spot{a, n}, rest}, o) == Bool.pick(Spots(), Nat.is_le(o, a), _, Con{Gc.Spot{a, n}, _}) : Spots()}
      low.pick(Nat.is_le(Nat.add(n, a), o), Nat.is_le(o, a), a, n, o, N.Shown.low(rest, o), one, t, {==}, {==})

# all of them are behind lo
def low.none(ks: Spots(), +lo: Nat, +o: Nat, h: Hi.Sides(ks, lo, o), +e: Gc.Le(o, lo)) -> {Hi.Low(ks, o) == Nil{} : Spots()}:
  match ks h:
    case Nil{} _:
      {==}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{_, Tuple{+l, _}}, +r}:
      %Equal.sym(Bool, Nat.is_le(o, a), True{}, K.le.trans(o, lo, a, e, l)) : {Bool.pick(Spots(), _, Hi.Low(rest, o), Con{Gc.Spot{a, n}, Hi.Low(rest, o)}) == Nil{} : Spots()}
      low.none(rest, lo, o, r, e)

# LEMMA: those before the end b of the checkpoint point only to such cells
def closed.at(+ks: Spots(), +m: Words(), +lo: Nat, +o: Nat, +s: Hi.Sides(ks, lo, o), h: Sh.Closed(N.Shown.low(ks, o), N.Shown.low(ks, o), m)) -> Sh.Closed(Hi.Low(ks, o), Hi.Low(ks, o), m):
  %low.same(ks, lo, o, s) : Sh.Closed(_, _, m)
  h

def closed.none(+ks: Spots(), +m: Words(), +lo: Nat, +o: Nat, +s: Hi.Sides(ks, lo, o), +e: Gc.Le(o, lo)) -> Sh.Closed(Hi.Low(ks, o), Hi.Low(ks, o), m):
  %Equal.sym(Spots(), Hi.Low(ks, o), Nil{}, low.none(ks, lo, o, s, e)) : Sh.Closed(_, _, m)
  Unit{}

# they are apart, and behind the start of the old space, as all shown cells
def low.miss.at(c: Bool, +a: Nat, +n: Nat, +ls: Spots(), +b: Nat, +k: Nat, h: Gc.Alt(Gc.Le(Nat.add(k, b), a), Gc.Le(Nat.add(n, a), b)), g: Hp.Spots.apart(ls, b, k)) -> Hp.Spots.apart(Bool.pick(Spots(), c, ls, Con{Gc.Spot{a, n}, ls}), b, k):
  match c:
    case True{}:
      g
    case False{}:
      (h, g)

def low.miss(ks: Spots(), +o: Nat, +b: Nat, +k: Nat, h: Hp.Spots.apart(ks, b, k)) -> Hp.Spots.apart(Hi.Low(ks, o), b, k):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{e, r}:
      low.miss.at(Nat.is_le(o, a), a, n, Hi.Low(rest, o), b, k, e, low.miss(rest, o, b, k, r))

def low.are.at(c: Bool, +a: Nat, +n: Nat, +ls: Spots(), h: Hp.Spots.apart(ls, a, n), g: P.Are(ls)) -> P.Are(Bool.pick(Spots(), c, ls, Con{Gc.Spot{a, n}, ls})):
  match c:
    case True{}:
      g
    case False{}:
      (h, g)

def low.are(ks: Spots(), +o: Nat, h: P.Are(ks)) -> P.Are(Hi.Low(ks, o)):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{e, r}:
      low.are.at(Nat.is_le(o, a), a, n, Hi.Low(rest, o), low.miss(rest, o, a, n, e), low.are(rest, o, r))

def low.real.at(c: Bool, +a: Nat, +n: Nat, +ls: Spots(), +y: Rt.Layout, h: Gc.And(Gc.Le(1n, n), Gc.Le(Rt.Layout.old(y), a)), g: N.Shown.real(ls, y)) -> N.Shown.real(Bool.pick(Spots(), c, ls, Con{Gc.Spot{a, n}, ls}), y):
  match c:
    case True{}:
      g
    case False{}:
      (h, g)

def low.real(ks: Spots(), +o: Nat, +y: Rt.Layout, +b: Nat, h: Hi.Sides(ks, Rt.Layout.old(y), b)) -> N.Shown.real(Hi.Low(ks, o), y):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{one, Tuple{l, _}}, r}:
      low.real.at(Nat.is_le(o, a), a, n, Hi.Low(rest, o), y, (one, l), low.real(rest, o, y, b, r))

# What the words hold
# -------------------

# where the old cells of the stop are
def olds.fit(+y: Rt.Layout, +low: Spots(), +new: Spots(), +old2: Spots(), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, +hp: Nat, +l: Nat, +top: Nat, +end: Nat, +next: Nt.Wd, h: N.Halted.places(y, low, new, old2, start, lim, base, o, z, gaps, Gc.Regs{hp, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top, 0n, end, next})) -> Hp.Ex(Nat, t => Hc.Fit(old2, o, t)):
  (_, ((_, (+t, (_, ((_, (fo, _)), _)))), _)) = h
  (t, fo)

# the words of the call and the watched frames, with the cells of a lane
def Held(+m: Words(), +c: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +ks: Spots(), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +r: Gc.Regs, +new: Spots(), +old: Spots()) -> Data:
  Gc.And(S.Holds.all(m, S.Lay{new, old}, ks, Ss.Call.trees(c), ws), N.Halted.watched(c, N.Call.word(c, ws), xs, m, ks, S.Space{start, lim, base, o, r, S.Lay{new, old}}))

def held.go(+m: Words(), +c: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +ks: Spots(), +start: Nat, +lim: Nat, +base: Nat, +o0: Nat, +o: Nat, +r0: Gc.Regs, +r: Gc.Regs, +new: Spots(), +old: Spots(), +f: Hm.Fine(m, ks, Hi.Olds(ks, old, o), Hi.Low(ks, o)), h: Held(m, c, ws, xs, ks, start, lim, base, o0, r0, new, old)) ->
  Held(m, c, ws, xs, Hi.Low(ks, o), start, lim, base, o, r, new, Hi.Olds(ks, old, o)):
  (a, (n, (rm, w))) = h
  +cv = Hi.covers.old(ks, old, o)
  (Hm.all(m, new, old, ks, Hi.Olds(ks, old, o), Hi.Low(ks, o), f, cv, Ss.Call.trees(c), ws, a), (n, (rm, Hm.watched(S.Watched.noted(xs), m, new, old, ks, Hi.Olds(ks, old, o), Hi.Low(ks, o), f, cv, Nat.add(Nat.sub(base, 959n), 0n), N.Call.word(c, ws), List.length(&2, Fl.Frame, S.Call.frames(c)), w))))

def held.fit(+m: Words(), +c: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +ks: Spots(), +start: Nat, +lim: Nat, +base: Nat, +o0: Nat, +lo: Nat, +o: Nat, +r0: Gc.Regs, +r: Gc.Regs, +new: Spots(), +old: Spots(), +four: Gc.Le(4n, lo), +up: Gc.Le(lo, o), +sides: Hi.Sides(ks, lo, o), +closed: Sh.Closed(Hi.Low(ks, o), Hi.Low(ks, o), m),
  ft: Hp.Ex(Nat, t => Hc.Fit(Hi.Olds(ks, old, o), o, t)), h: Held(m, c, ws, xs, ks, start, lim, base, o0, r0, new, old)) -> Held(m, c, ws, xs, Hi.Low(ks, o), start, lim, base, o, r, new, Hi.Olds(ks, old, o)):
  match ft:
    case Tuple{+t, +fo}:
      held.go(m, c, ws, xs, ks, start, lim, base, o0, o, r0, r, new, old, Hi.fine(m, ks, old, lo, o, t, four, up, sides, closed, fo), h)

# LEMMA: they hold what they held
def held(+y: Rt.Layout, +m: Words(), +c: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +ks: Spots(), +start: Nat, +lim: Nat, +base: Nat, +o0: Nat, +o: Nat, +z: Nat, +gaps: Nat, +r0: Gc.Regs, +hp: Nat, +l: Nat, +top: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +old: Spots(), +four: Gc.Le(4n, Rt.Layout.start(y)), +up: Gc.Le(Rt.Layout.start(y), o),
  +sides: Hi.Sides(ks, Rt.Layout.start(y), o), +closed: Sh.Closed(Hi.Low(ks, o), Hi.Low(ks, o), m), pl: N.Halted.places(y, Hi.Low(ks, o), new, Hi.Olds(ks, old, o), start, lim, base, o, z, gaps, Gc.Regs{hp, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top, 0n, end, next}), h: Held(m, c, ws, xs, ks, start, lim, base, o0, r0, new, old)) ->
  Held(m, c, ws, xs, Hi.Low(ks, o), start, lim, base, o, Gc.Regs{hp, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top, 0n, end, next}, new, Hi.Olds(ks, old, o)):
  held.fit(m, c, ws, xs, ks, start, lim, base, o0, Rt.Layout.start(y), o, r0, Gc.Regs{hp, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top, 0n, end, next}, new, old, four, up, sides, closed, olds.fit(y, Hi.Low(ks, o), new, Hi.Olds(ks, old, o), start, lim, base, o, z, gaps, hp, l, top, end, next, pl), h)

# The state of a stop
# -------------------

# what the machine has: the registers, the arrays, the checkpoint of the call d, and how the last stop collects. The rest is said of the memory m
def Machine(+g: N.Prog, +q: Ss.Fix, +d: Ss.Call, +m: Words(), +cs: Mm.Buffers, +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +b: Nat, +x: U32) -> Data:
  Gc.And(N.Halted.regs(N.Prog.nums(g), cs, start, lim, base, o, z, gaps, r), Gc.And(S.Arrays.at(0n, N.Prog.nums(g), cs, m, S.Space{start, lim, base, o, r, S.Lay{Nil{}, Nil{}}}),
    Gc.And(N.Check.at(g, q, S.Cells{m, Nil{}, Nil{}, Nil{}}, cs, Some{d}, b), S.Link.is(cs, N.Prog.two(g), G.At.last(), x))))

def Paged(+y: Rt.Layout, +m: Words(), +end: Nat) -> Data:
  Gc.And(Ah.Flats(m, N.Pages.most()), Hp.Ex(Nat, p => Gc.And({end == Nat.mul(p, N.Page.words()) : Nat}, Gc.And(Gc.Le(Rt.Layout.pages(y), p), Gc.Le(p, N.Pages.most())))))

# LEMMA: all of it is the memory of a stop at the call c
def stop(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +m: Words(), +cs: Mm.Buffers, +ks: Spots(), +start: Nat, +lim: Nat, +base: Nat, +o0: Nat, +o: Nat, +z: Nat, +gaps: Nat, +r0: Gc.Regs, +hp: Nat, +l: Nat, +top: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +old: Spots(), +b: Nat, +x: U32,
  +four: Gc.Le(4n, Rt.Layout.start(y)), +up: Gc.Le(Rt.Layout.start(y), o), +sides: Hi.Sides(ks, Rt.Layout.start(y), o), +closed: Sh.Closed(Hi.Low(ks, o), Hi.Low(ks, o), m), +pl: N.Halted.places(y, Hi.Low(ks, o), new, Hi.Olds(ks, old, o), start, lim, base, o, z, gaps, Gc.Regs{hp, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top, 0n, end, next}), +h: Held(m, c, ws, xs, ks, start, lim, base, o0, r0, new, old),
  +ma: Machine(N.Prog{bs, nn, y, tp, two, ms}, q, d, m, cs, start, lim, base, o, z, gaps, Gc.Regs{hp, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top, 0n, end, next}, b, x), +pg: Paged(y, m, end), +fr: N.Halted.from(Some{d}, y, b, x, Hi.Low(ks, o), o, z), +ps: Gc.Le(b, start), +eb: {base == Rt.Layout.start(y) : Nat}, +rm: N.Halted.room(Some{d}, two, cs, b, x, z), +ka: P.Are(ks), +so: Hi.Sides(ks, Rt.Layout.old(y), b), +te: Gc.Le(top, end)) -> N.Halted.memory(N.Prog{bs, nn, y, tp, two, ms}, q, c, Some{d}, ws, m, cs, N.Halted.spots(y, b, Hi.Low(ks, o), new, Hi.Olds(ks, old, o), base)):
  (+re, (+ar, (+ck, +la))) = ma
  (+fl, +pp) = pg
  (Hi.Low(ks, o), (new, (Hi.Olds(ks, old, o), (Gc.Regs{hp, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top, 0n, end, next}, (start, (lim, (base, (o, (z, (gaps, (xs, (b, (x, ((pl, (re, (ar, (fl, (pp, (te, Unit{})))))),
    (held(y, m, c, ws, xs, ks, start, lim, base, o0, o, z, gaps, r0, hp, l, top, end, next, new, old, four, up, sides, closed, pl, h), (ck, (la, (fr, (ps, (eb, (rm, (((P.are.is(Hi.Low(ks, o), low.are(ks, o, ka)), closed), low.real(ks, o, y, b, so)), {==}))))))))))))))))))))))
