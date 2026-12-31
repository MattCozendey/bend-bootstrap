# Two facts on the places of the lanes, from the state
# =====================================================
#
# For ./lane_called.bend. The state says that no place is before the word 4 (N.Places.real), and nothing of 32. But the layout is that of the target (N.Loaded): so each place is behind the words that the runtime keeps for itself.
#   LEMMA past    each shown cell, each note and each place of a lane is at the word 32 or behind it
#   LEMMA more    the old space of a lane starts behind the start of the first nursery

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../tuning.bend as Tn
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lane_called.bend as Lc
import ./lanes_now.bend as N
import ./lanes_ground_turn.bend as Gt

def Spots() -> Data:
  List<&2, Gc.Spot>

# The layout
# ----------

# the words before the first nursery, with those that the first lane watches, and that a nursery has words
def Wide(+y: Rt.Layout) -> Data:
  Gc.And(Gc.Le(992n, Rt.Layout.start(y)), Gc.Le(1n, Rt.Layout.nursery(y)))

def wide(+y: Rt.Layout, +e: {y == Tn.layout() : Rt.Layout}) -> Wide(y):
  %Equal.sym(Rt.Layout, y, Tn.layout(), e) : Wide(_)
  ({==}, {==})

def wide.old(+y: Rt.Layout, h: Wide(y)) -> Gc.Le(1n+Rt.Layout.start(y), Rt.Layout.old(y)):
  match h:
    case (_, n):
      %K.add.zero(Rt.Layout.start(y)) : Gc.Le(1n+_, Rt.Layout.old(y))
      %K.add.succ(Rt.Layout.start(y), 0n) : Gc.Le(_, Rt.Layout.old(y))
      K.le.mono(Rt.Layout.start(y), 1n, Rt.Layout.nursery(y), n)

# Places
# ------

def Start(s: S.Space) -> Nat:
  match s:
    case S.Space{start, _, _, _, _, _}:
      start

def past.more(ps: Spots(), +lo: Nat, +hi: Nat, +le: Gc.Le(lo, hi), h: N.Notes.past(ps, hi)) -> Lc.Past(ps, lo):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, _}, rest} Tuple{x, t}:
      (K.le.trans(lo, hi, a, le, x), past.more(rest, lo, hi, le, t))

def past.shown(ps: Spots(), +y: Rt.Layout, +lo: Nat, +le: Gc.Le(lo, Rt.Layout.old(y)), h: N.Shown.real(ps, y)) -> Lc.Past(ps, lo):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, _}, rest} Tuple{(_, x), t}:
      (K.le.trans(lo, Rt.Layout.old(y), a, le, x), past.shown(rest, y, lo, le, t))

# the words that a lane watches are 960 before its base
def past.watch(+base: Nat, +h: Gc.Le(992n, base)) -> Gc.Le(32n, Nat.sub(base, S.Watch.words())):
  +e = {K.le.sub(960n, base, K.le.trans(960n, 992n, base, {==}, h)) : {Nat.add(960n, Nat.sub(base, 960n)) == base : Nat}}
  +g = {(%Equal.sym(Nat, Nat.add(960n, Nat.sub(base, 960n)), base, e) : Gc.Le(992n, _); h) : Gc.Le(992n, Nat.add(960n, Nat.sub(base, 960n)))}
  g

# each place of a lane is behind the layout's own words, when its nursery and its old space are behind lo
def past.space(+y: Rt.Layout, s: S.Space, +wd: Wide(y), f: S.Space.fit(y, s), a: Gc.Le(32n, N.Space.old(s)), b: Gc.Le(32n, Start(s))) -> Lc.Past(S.Space.spans(y, s), 32n):
  match s wd f:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{_, _, _, _, _, _, _, _}, S.Lay{_, _}} Tuple{w, _} Tuple{l, _}:
      (past.watch(base, K.le.trans(992n, Rt.Layout.start(y), base, w, l)), (b, (a, Unit{})))

# with a checkpoint: b is behind the old space of one lane, and each lane is behind b
def past.lanes(ss: List<&2, S.Lane>, +y: Rt.Layout, +b: Nat, +wd: Wide(y), +le: Gc.Le(32n, b), f: S.Spaces.fit(ss, y), h: N.Spaces.past(ss, b)) -> Lc.Past(S.Spaces.spans(ss, y), 32n):
  match ss f h:
    case Nil{} _ _:
      Unit{}
    case Con{S.Lane{_, S.Space{+start, +lim, +base, +old, +r, +l}}, +rest} Tuple{g, fs} Tuple{(+c, +d), t}:
      +s = {S.Space{start, lim, base, old, r, l} : S.Space}
      Lc.past.join(S.Space.spans(y, s), S.Spaces.spans(rest, y), 32n, past.space(y, s, wd, g, K.le.trans(32n, b, old, le, d), K.le.trans(32n, b, start, le, c)), past.lanes(rest, y, b, wd, le, fs, t))

# The checkpoint
# --------------

def sure.old(+y: Rt.Layout, h: Ss.Here, +m: List<&2, Nt.Wd>, +a: Nat, +n: Nat, +b: Nat, g: N.Check.sure(y, h, m, a, n, b)) -> Gc.Le(Rt.Layout.old(y), b):
  match h g:
    case Ss.Here{_, _, _, _, _} Tuple{Tuple{_, Tuple{_, l}}, _}:
      K.le.trans(Rt.Layout.old(y), Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), b, K.le.right(Rt.Layout.spare(y), Rt.Layout.old(y)), l)

def check.old(g: N.Prog, +q: Ss.Fix, cs: S.Cells, +v: Mm.Buffers, +c: Ss.Call, +b: Nat, h: N.Check.at(g, q, cs, v, Some{c}, b)) -> Gc.Le(Rt.Layout.old(N.Prog.layout(g)), b):
  match g cs h:
    case N.Prog{_, _, +y, _, _, _} S.Cells{+m, _, _, _} Tuple{+h0, Tuple{+a, Tuple{_, Tuple{+ws, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, su}}}}}}}}}}}}}:
      sure.old(y, h0, m, a, List.length(&2, Nt.Wd, ws), b, su)

def low.old(+y: Rt.Layout, h: Wide(y)) -> Gc.Le(32n, Rt.Layout.old(y)):
  match h:
    case (+w, _):
      K.le.trans(32n, Rt.Layout.start(y), Rt.Layout.old(y), K.le.trans(32n, 992n, Rt.Layout.start(y), {==}, w), K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))

# without one, only the first lane has memory, that of one lane
def alone.rests(+y: Rt.Layout, +two: Nat, +v: Mm.Buffers, +m: U32, +b: Nat, s: S.Space, +ne: {U32.is_eq(m, G.Mode.many()) == False{} : Bool}, h: N.Root.rests([S.Lane{0n, s}], y, two, v, m, None{}, b)) -> Gc.And({N.Space.old(s) == Rt.Layout.old(y) : Nat}, {Start(s) == Rt.Layout.start(y) : Nat}):
  match s h:
    case S.Space{+start, _, _, +old, _, _} Inl{e}:
      K.ft(Gc.And({old == Rt.Layout.old(y) : Nat}, {start == Rt.Layout.start(y) : Nat}), (%e : {U32.is_eq(_, G.Mode.many()) == False{} : Bool}; ne))
    case S.Space{_, _, _, _, _, _} Inr{(_, (_, (a, (_, c))))}:
      (c, a)

# The facts
# ---------

def All(+y: Rt.Layout, c: S.Cells) -> Spots():
  match c:
    case S.Cells{_, +shown, +notes, +ss}:
      Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y)))

def Fit(+y: Rt.Layout, c: S.Cells) -> Data:
  S.Spaces.fit(N.Cells.lanes(c), y)

def past.some(+y: Rt.Layout, +b: Nat, +m: U32, cs: S.Cells, +c: Ss.Call, +wd: Wide(y), +le: Gc.Le(Rt.Layout.old(y), b), f: Fit(y, cs), h: N.Check.kept(y, Some{c}, b, m, cs)) -> Lc.Past(All(y, cs), 32n):
  match cs f h:
    case S.Cells{+m0, +shown, +notes, +ss} g Tuple{Tuple{pa, _}, Tuple{_, Tuple{_, Tuple{re, no}}}}:
      +lo = low.old(y, wd)
      +lb = K.le.trans(32n, Rt.Layout.old(y), b, lo, le)
      Lc.past.join(shown, Ap.app(notes, S.Spaces.spans(ss, y)), 32n, past.shown(shown, y, 32n, lo, re), Lc.past.join(notes, S.Spaces.spans(ss, y), 32n, past.more(notes, 32n, b, lb, Gt.others.notes(y, b, m0, shown, notes, ss, no)), past.lanes(ss, y, b, wd, lb, g, pa)))

def past.one(+y: Rt.Layout, +s: S.Space, +wd: Wide(y), f: S.Spaces.fit([S.Lane{0n, s}], y), h: Gc.And({N.Space.old(s) == Rt.Layout.old(y) : Nat}, {Start(s) == Rt.Layout.start(y) : Nat})) -> Lc.Past(S.Spaces.spans([S.Lane{0n, s}], y), 32n):
  match f h:
    case Tuple{g, _} Tuple{+a, +b}:
      +w = {K.p2.fst(Gc.Le(992n, Rt.Layout.start(y)), Gc.Le(1n, Rt.Layout.nursery(y)), wd) : Gc.Le(992n, Rt.Layout.start(y))}
      Lc.past.join(S.Space.spans(y, s), Nil{}, 32n, past.space(y, s, wd, g, (%Equal.sym(Nat, N.Space.old(s), Rt.Layout.old(y), a) : Gc.Le(32n, _); low.old(y, wd)), (%Equal.sym(Nat, Start(s), Rt.Layout.start(y), b) : Gc.Le(32n, _); K.le.trans(32n, 992n, Rt.Layout.start(y), {==}, w))), Unit{})

def past.none(+y: Rt.Layout, +two: Nat, +v: Mm.Buffers, +b: Nat, +m: U32, cs: S.Cells, +wd: Wide(y), al: N.Alone.first(cs), f: Fit(y, cs), h: N.Check.kept(y, None{}, b, m, cs), r: N.Root.rests(N.Cells.lanes(cs), y, two, v, m, None{}, b)) -> Lc.Past(All(y, cs), 32n):
  match cs al f h r:
    case S.Cells{_, +shown, +notes, +ss} Tuple{+s, +e} +g Tuple{+ne, Tuple{+a, +n}} +q:
      %Equal.sym(Spots(), shown, Nil{}, a) : Lc.Past(Ap.app(_, Ap.app(notes, S.Spaces.spans(ss, y))), 32n)
      %Equal.sym(Spots(), notes, Nil{}, n) : Lc.Past(Ap.app(_, S.Spaces.spans(ss, y)), 32n)
      %Equal.sym(List<&2, S.Lane>, ss, [S.Lane{0n, s}], e) : Lc.Past(S.Spaces.spans(_, y), 32n)
      past.one(y, s, wd, (%e : S.Spaces.fit(_, y); g), alone.rests(y, two, v, m, b, s, ne, (%e : N.Root.rests(_, y, two, v, m, None{}, b); q)))

def kept.few(+y: Rt.Layout, +b: Nat, +m: U32, cs: S.Cells, h: N.Check.kept(y, None{}, b, m, cs)) -> {U32.is_eq(m, G.Mode.many()) == False{} : Bool}:
  match cs h:
    case S.Cells{_, _, _, _} Tuple{ne, _}:
      ne

# without a checkpoint there are no pieces
def alone.of(+y: Rt.Layout, +v: Mm.Buffers, +two: Nat, +b: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +cs: S.Cells, h: N.Check.kept(y, None{}, b, m, cs), pi: N.Pieces.are(v, two, m, p, k, c, cs)) -> N.Alone.first(cs):
  match pi:
    case Inr{(_, (_, a))}:
      a
    case Inl{(+e, _)}:
      K.ft(N.Alone.first(cs), (%e : {U32.is_eq(_, G.Mode.many()) == False{} : Bool}; kept.few(y, b, m, cs, h)))

# the old space of a lane
def More(+y: Rt.Layout, +s: S.Space) -> Data:
  Gc.Le(1n+Rt.Layout.start(y), N.Space.old(s))

def more.if(q: Bool, +y: Rt.Layout, +b: Nat, +s: S.Space, +s2: S.Space, +x: Maybe<&2, S.Space>, +wd: Wide(y), +le: Gc.Le(Rt.Layout.old(y), b), e: {Bool.pick(Maybe<&2, S.Space>, q, Some{s2}, x) == Some{s} : Maybe<&2, S.Space>}, d: Gc.Le(b, N.Space.old(s2)), next: {x == Some{s} : Maybe<&2, S.Space>} -> More(y, s)) -> More(y, s):
  match q:
    case True{}:
      %K.some.inj(S.Space, s2, s, e) : More(y, _)
      K.le.trans(1n+Rt.Layout.start(y), Rt.Layout.old(y), N.Space.old(s2), wide.old(y, wd), K.le.trans(Rt.Layout.old(y), b, N.Space.old(s2), le, d))
    case False{}:
      next(e)

def more.at(ss: List<&2, S.Lane>, +y: Rt.Layout, +b: Nat, +l: Nat, +s: S.Space, +wd: Wide(y), +le: Gc.Le(Rt.Layout.old(y), b), +e: {S.Spaces.of(ss, l) == Some{s} : Maybe<&2, S.Space>}, h: N.Spaces.past(ss, b)) -> Gc.Le(1n+Rt.Layout.start(y), N.Space.old(s)):
  match ss h:
    case Nil{} _:
      K.none.some(S.Space, Gc.Le(1n+Rt.Layout.start(y), N.Space.old(s)), s, e)
    case Con{S.Lane{+k, S.Space{+st, +li, +ba, +ol, +r, +la}}, +rest} Tuple{(_, d), t}:
      more.if(Nat.is_eq(k, l), y, b, s, S.Space{st, li, ba, ol, r, la}, S.Spaces.of(rest, l), wd, le, e, d, x => more.at(rest, y, b, l, s, wd, le, x, t))

# LEMMA past
def past(+g: N.Prog, +q: Ss.Fix, +cs: S.Cells, +v: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, ck: Maybe<&2, Ss.Call>, +e: {N.Prog.layout(g) == Tn.layout() : Rt.Layout}, +f: Fit(N.Prog.layout(g), cs), h: N.Check.now(g, q, cs, v, m, ck), pi: N.Pieces.are(v, N.Prog.two(g), m, p, k, c, cs)) -> Lc.Past(All(N.Prog.layout(g), cs), 32n):
  match ck h:
    case Some{+d} Tuple{+b, Tuple{at, Tuple{kept, _}}}:
      past.some(N.Prog.layout(g), b, m, cs, d, wide(N.Prog.layout(g), e), check.old(g, q, cs, v, d, b, at), f, kept)
    case None{} Tuple{+b, Tuple{_, Tuple{+kept, Tuple{_, Tuple{_, Tuple{rest, _}}}}}}:
      past.none(N.Prog.layout(g), N.Prog.two(g), v, b, m, cs, wide(N.Prog.layout(g), e), alone.of(N.Prog.layout(g), v, N.Prog.two(g), b, m, p, k, c, cs, kept, pi), f, kept, rest)

def more.some(+y: Rt.Layout, +b: Nat, +m: U32, cs: S.Cells, +c: Ss.Call, +l: Nat, +s: S.Space, +wd: Wide(y), +le: Gc.Le(Rt.Layout.old(y), b), +e: {S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}, h: N.Check.kept(y, Some{c}, b, m, cs)) -> More(y, s):
  match cs h:
    case S.Cells{_, _, _, +ss} Tuple{Tuple{pa, _}, _}:
      more.at(ss, y, b, l, s, wd, le, e, pa)

def more.one(q: Bool, +y: Rt.Layout, +s: S.Space, +s2: S.Space, +wd: Wide(y), e: {Bool.pick(Maybe<&2, S.Space>, q, Some{s2}, None{}) == Some{s} : Maybe<&2, S.Space>}, h: Gc.And({N.Space.old(s2) == Rt.Layout.old(y) : Nat}, {Start(s2) == Rt.Layout.start(y) : Nat})) -> More(y, s):
  match q h:
    case True{} Tuple{+a, _}:
      %K.some.inj(S.Space, s2, s, e) : More(y, _)
      (%Equal.sym(Nat, N.Space.old(s2), Rt.Layout.old(y), a) : Gc.Le(1n+Rt.Layout.start(y), _); wide.old(y, wd))
    case False{} _:
      K.none.some(S.Space, More(y, s), s, e)

def more.none(+y: Rt.Layout, +two: Nat, +v: Mm.Buffers, +b: Nat, +m: U32, +cs: S.Cells, +l: Nat, +s: S.Space, +wd: Wide(y), al: N.Alone.first(cs), +e: {S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}, +ne: {U32.is_eq(m, G.Mode.many()) == False{} : Bool}, +r: N.Root.rests(N.Cells.lanes(cs), y, two, v, m, None{}, b)) -> More(y, s):
  match al:
    case (+s2, +a):
      more.one(Nat.is_eq(0n, l), y, s, s2, wd, (%a : {S.Spaces.of(_, l) == Some{s} : Maybe<&2, S.Space>}; e), alone.rests(y, two, v, m, b, s2, ne, (%a : N.Root.rests(_, y, two, v, m, None{}, b); r)))

# LEMMA more
def more(+g: N.Prog, +q: Ss.Fix, +cs: S.Cells, +v: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, ck: Maybe<&2, Ss.Call>, +l: Nat, +s: S.Space, +e: {N.Prog.layout(g) == Tn.layout() : Rt.Layout}, +a: {S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}, h: N.Check.now(g, q, cs, v, m, ck), pi: N.Pieces.are(v, N.Prog.two(g), m, p, k, c, cs)) -> More(N.Prog.layout(g), s):
  match ck h:
    case Some{+d} Tuple{+b, Tuple{at, Tuple{kept, _}}}:
      more.some(N.Prog.layout(g), b, m, cs, d, l, s, wide(N.Prog.layout(g), e), check.old(g, q, cs, v, d, b, at), a, kept)
    case None{} Tuple{+b, Tuple{_, Tuple{+kept, Tuple{_, Tuple{_, Tuple{rest, _}}}}}}:
      more.none(N.Prog.layout(g), N.Prog.two(g), v, b, m, cs, l, s, wide(N.Prog.layout(g), e), alone.of(N.Prog.layout(g), v, N.Prog.two(g), b, m, p, k, c, cs, kept, pi), a, kept.few(N.Prog.layout(g), b, m, cs, kept), rest)
