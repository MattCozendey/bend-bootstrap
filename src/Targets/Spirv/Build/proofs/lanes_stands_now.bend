# The first lane at its call, from the state of now
# =================================================
#
# The state says where a lane was at its call: in the memory m of that time, with the cells ks that were shown then, the last ones of those that are shown now (./lanes_sees.bend). What it says of all lanes it says of now. ./lanes_stands_first.bend
# starts from one state for both.
#
#   LEMMA few     the facts of now on the places of all lanes are so with the cells of the time of the call
#   LEMMA stands  the first lane stands at its call (Here of ./lanes_stands_first.bend), from the clauses of N.Body and of N.Lane.goes. Slice stays a premise

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../tuning.bend as Tn
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_sees.bend as Se
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lane_watches.bend as Ws
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ./lane_called.bend as Lc
import ./lanes_stands_watch.bend as Wt
import ./lanes_stands_home.bend as Sh
import ./lanes_stands_first.bend as Fi
import ./lanes_program.bend as Pr

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# Fewer shown cells
# -----------------

def below.end(js: Spots(), +ks: Spots(), +old: Nat, h: S.Spots.below(Ap.app(js, ks), old)) -> S.Spots.below(ks, old):
  match js h:
    case Nil{} g:
      g
    case Con{Gc.Spot{_, _}, +r} Tuple{_, t}:
      below.end(r, ks, old, t)

def last.few(+y: Rt.Layout, +js: Spots(), +ks: Spots(), +notes: Spots(), ss: List<&2, S.Lane>, h: S.Cells.last(y, Ap.app(js, ks), notes, ss)) -> S.Cells.last(y, ks, notes, ss):
  match ss h:
    case Nil{} g:
      match g:
    case Con{S.Lane{+l, S.Space{_, _, _, +old, _, _}}, +rest} Tuple{e, Tuple{a, Tuple{b, c}}}:
      (e, (below.end(js, ks, old, a), (b, c)))

def one.few(+js: Spots(), +qs: Spots(), h: P.Are(Con{S.Low.words(), Ap.app(js, qs)})) -> P.Are(Con{S.Low.words(), qs}):
  match h:
    case Tuple{a, +t}:
      (L.snd(Hp.Spots.apart(js, 0n, 4n), Hp.Spots.apart(qs, 0n, 4n), Ap.apart.app(js, qs, 0n, 4n, a)), P.Split.b(js, qs, P.are.split(js, qs, t)))

def Rest(+y: Rt.Layout, +notes: Spots(), +ss: List<&2, S.Lane>) -> Spots():
  Ap.app(notes, S.Spaces.spans(ss, y))

def fine.app(+y: Rt.Layout, +m0: Words(), +m: Words(), +js: Spots(), +ks: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, h: S.Cells.fine(y, S.Cells{m0, Ap.app(js, ks), notes, ss})) -> S.Cells.fine(y, S.Cells{m, ks, notes, ss}):
  match h:
    case Tuple{f, Tuple{l, +a}}:
      (f, (last.few(y, js, ks, notes, ss, l), P.are.is(Con{S.Low.words(), Ap.app(ks, Rest(y, notes, ss))}, one.few(js, Ap.app(ks, Rest(y, notes, ss)),
        (%K.app.assoc(Gc.Spot, js, ks, Rest(y, notes, ss)) : P.Are(Con{S.Low.words(), _}); P.are.of(Con{S.Low.words(), Ap.app(Ap.app(js, ks), Rest(y, notes, ss))}, a))))))

def past.app(+y: Rt.Layout, +js: Spots(), +ks: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, h: Lc.Past(Ap.app(Ap.app(js, ks), Rest(y, notes, ss)), 32n)) -> Lc.Past(Ap.app(ks, Rest(y, notes, ss)), 32n):
  L.snd(Lc.Past(js, 32n), Lc.Past(Ap.app(ks, Rest(y, notes, ss)), 32n), Lc.past.app(js, Ap.app(ks, Rest(y, notes, ss)), 32n, (%K.app.assoc(Gc.Spot, js, ks, Rest(y, notes, ss)) : Lc.Past(_, 32n); h)))

# LEMMA few
def fine(+y: Rt.Layout, +ks: Spots(), +m: Words(), cs: S.Cells, w: Hp.Spots.more(ks, Se.Cells.shown(cs)), h: S.Cells.fine(y, cs)) -> S.Cells.fine(y, Se.Cells.seen(cs, m, ks)):
  match cs w h:
    case S.Cells{+m0, +shown, +notes, +ss} Tuple{+js, +e} g:
      fine.app(y, m0, m, js, ks, notes, ss, (%e : S.Cells.fine(y, S.Cells{m0, _, notes, ss}); g))

def past(+y: Rt.Layout, +ks: Spots(), +m: Words(), cs: S.Cells, w: Hp.Spots.more(ks, Se.Cells.shown(cs)), h: Lc.Past(Sh.All(y, cs), 32n)) -> Lc.Past(Sh.All(y, Se.Cells.seen(cs, m, ks)), 32n):
  match cs w h:
    case S.Cells{_, +shown, +notes, +ss} Tuple{+js, +e} g:
      past.app(y, js, ks, notes, ss, (%e : Lc.Past(Ap.app(_, Rest(y, notes, ss)), 32n); g))

# The first lane is the first one of the list
# -------------------------------------------

def of.head(+y: Rt.Layout, +shown: Spots(), +notes: Spots(), ss: List<&2, S.Lane>, +s: S.Space, h: S.Cells.last(y, shown, notes, ss), e: {S.Spaces.of(ss, 0n) == Some{s} : Maybe<&2, S.Space>}) -> Hp.Ex(List<&2, S.Lane>, rest => {ss == Con{S.Lane{0n, s}, rest} : List<&2, S.Lane>}):
  match ss h e:
    case Nil{} g _:
      match g:
    case Con{S.Lane{+l, S.Space{+st, +li, +ba, +ol, +r, +la}}, +rest} Tuple{+z, _} e:
      +s0 = {S.Space{st, li, ba, ol, r, la} : S.Space}
      (rest, (%Equal.sym(Nat, l, 0n, z) : {Con{S.Lane{_, s0}, rest} == Con{S.Lane{0n, s}, rest} : List<&2, S.Lane>};
        (%K.some.inj(S.Space, s0, s, (%z : {Bool.pick(Maybe<&2, S.Space>, Nat.is_eq(_, 0n), Some{s0}, S.Spaces.of(rest, 0n)) == Some{s} : Maybe<&2, S.Space>}; e)) : {Con{S.Lane{0n, s0}, rest} == Con{S.Lane{0n, _}, rest} : List<&2, S.Lane>}; {==})))

# The lane at its call
# --------------------

def Kinds(+own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>) -> List<&2, S.Frames()>:
  S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(xs)))

# what the task of the lane says of the watched frames, in the memory of its call
def Watches(+own: Maybe<&2, S.Own>, +c: Ss.Call, +k: Nt.Wd, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +m: Words(), +ks: Spots(), +s: S.Space) -> Data:
  Gc.And(N.Room.now(m, s, N.Task.count(own, es, xs)), N.Watched.at(Kinds(own, c, es, xs), m, S.Space.lay(s), ks, S.Space.watch(s, 0n), k, List.length(&2, Fl.Frame, S.Call.frames(c))))

def seen.of(+own: Maybe<&2, S.Own>, +c: Ss.Call, +k: Nt.Wd, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +m: Words(), +ks: Spots(), +qs: Spots(), +w: Nat, +new: Spots(), +olds: Spots(),
  h: N.Watched.at(Kinds(own, c, es, xs), m, S.Lay{new, olds}, ks, 1n+w, k, List.length(&2, Fl.Frame, S.Call.frames(c)))) -> Lc.Watched(m, new, olds, Lc.Wide(ks, qs), w, N.Task.count(own, es, xs), Wt.Trees(Kinds(own, c, es, xs))):
  %Wt.count(own, S.Call.is_own(own, c), es, xs) : Lc.Watched(m, new, olds, Lc.Wide(ks, qs), w, _, Wt.Trees(Kinds(own, c, es, xs)))
  Wt.watched(Kinds(own, c, es, xs), m, new, olds, ks, qs, 1n+w, k, List.length(&2, Fl.Frame, S.Call.frames(c)), h)

def trees.same(xs: List<&2, S.Frames()>) -> {Ws.Trees(xs) == Wt.Trees(xs) : Gc.Tree}:
  match xs:
    case Nil{}:
      {==}
    case Con{+fs, +rest}:
      Equal.cong(Gc.Tree, Gc.Tree, t => Gc.Tree.con{Re.Frames.tree(fs), t}, Ws.Trees(rest), Wt.Trees(rest), trees.same(rest))

# what Where.fine of ./lanes_block.bend asks of the trees of the watched frames
def trees.good(+xs: List<&2, S.Frames()>, +n: Nat, +e: {List.length(&2, S.Frames(), xs) == n : Nat}, +le: Gc.Le(n, 24n)) -> Fi.Good(Wt.Trees(xs)):
  %trees.same(xs) : Fi.Good(_)
  ((%Equal.sym(Nat, Gc.Tree.count(Ws.Trees(xs)), List.length(&2, S.Frames(), xs), Ws.count(xs)) : Gc.Le(_, 958n); K.le.trans(List.length(&2, S.Frames(), xs), 24n, 958n, (%Equal.sym(Nat, List.length(&2, S.Frames(), xs), n, e) : Gc.Le(_, 24n); le), {==})), (Ws.watches(xs), Ws.pure(xs)))

def good.now(+own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +m: Words(), +s: S.Space, h: N.Room.now(m, s, N.Task.count(own, es, xs))) -> Fi.Good(Wt.Trees(Kinds(own, c, es, xs))):
  (_, (_, (_, (_, le)))) = h
  trees.good(Kinds(own, c, es, xs), N.Task.count(own, es, xs), Wt.count(own, S.Call.is_own(own, c), es, xs), le)

def stands.at(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +max: Nat, +em: {max == N.Pages.most() : Nat}, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +k: Nt.Wd, z: S.Cpu, +u: Mm.Buffers,
  +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +r: Gc.Regs, +new: Spots(), +olds: Spots(), +m: Words(), +ks: Spots(), +notes: Spots(), +rest: List<&2, S.Lane>, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>,
  +pa: Lc.Past(Lc.All(y, ks, notes, Lc.Home(start, lim, w, old, r, new, olds), rest), 32n), +more: Gc.Le(1n+Rt.Layout.start(y), old), +fi: S.Cells.fine(y, S.Cells{m, ks, notes, Lc.Lanes(Lc.Home(start, lim, w, old, r, new, olds), rest)}),
  +order: N.Spaces.order(Lc.Lanes(Lc.Home(start, lim, w, old, r, new, olds), rest), y), +pages: N.Spaces.pages(Lc.Lanes(Lc.Home(start, lim, w, old, r, new, olds), rest), y), wa: Watches(own, c, k, es, xs, m, ks, Lc.Home(start, lim, w, old, r, new, olds)),
  +eb: {bs == Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}) : S.Blocks()}, +sl: Fi.Slice(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, u, m),
  +a: N.Prog.calls(N.Prog{bs, ns, y, top, two, ms}, 0n, c, k, z, u, S.Cells{m, ks, notes, Lc.Lanes(Lc.Home(start, lim, w, old, r, new, olds), rest)}, Lc.Home(start, lim, w, old, r, new, olds))) ->
  Fi.Here(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, c, z, u, S.Cells{m, ks, notes, Lc.Lanes(Lc.Home(start, lim, w, old, r, new, olds), rest)}, Lc.Home(start, lim, w, old, r, new, olds), k, Wt.Trees(Kinds(own, c, es, xs))):
  match z wa:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+ro, +wt}:
      Fi.home(bs, ns, y, top, two, ms, max, em, st, ps, c, k, pc, fp, alt, sp, acc, u, start, lim, w, old, r, new, olds, m, ks, notes, rest, Wt.Trees(Kinds(own, c, es, xs)), N.Task.count(own, es, xs), pa, more, fi, order, pages, ro,
        seen.of(own, c, k, es, xs, m, ks, Ap.app(notes, S.Spaces.spans(rest, y)), w, new, olds, (%K.add.zero(1n+w) : N.Watched.at(Kinds(own, c, es, xs), m, S.Lay{new, olds}, ks, _, k, List.length(&2, Fl.Frame, S.Call.frames(c))); wt)), eb, sl, a, good.now(own, c, es, xs, m, Lc.Home(start, lim, w, old, r, new, olds), ro))

# all premises for the space s and the lanes ss, so that both can change by an equation
def Given(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +notes: Spots(),
  +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ss: List<&2, S.Lane>, +s: S.Space) -> Data:
  Gc.And(Lc.Past(Ap.app(ks, Rest(y, notes, ss)), 32n), Gc.And(Gc.Le(1n+Rt.Layout.start(y), N.Space.old(s)), Gc.And(S.Cells.fine(y, S.Cells{m, ks, notes, ss}), Gc.And(N.Spaces.order(ss, y), Gc.And(N.Spaces.pages(ss, y),
    Gc.And(Watches(own, c, k, es, xs, m, ks, s), Gc.And({bs == Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}) : S.Blocks()}, Gc.And(Fi.Slice(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, u, m),
      N.Prog.calls(N.Prog{bs, ns, y, top, two, ms}, 0n, c, k, z, u, S.Cells{m, ks, notes, ss}, s)))))))))

def Base.is(+y: Rt.Layout, s: S.Space) -> Data:
  match s:
    case S.Space{_, _, +base, _, _, _}:
      {base == Rt.Layout.start(y) : Nat}

def stands.home(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +max: Nat, +em: {max == N.Pages.most() : Nat}, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +notes: Spots(),
  +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +rest: List<&2, S.Lane>, +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +r: Gc.Regs, +new: Spots(), +olds: Spots(),
  h: Given(bs, ns, y, top, two, ms, max, st, ps, c, k, z, u, m, ks, notes, own, es, xs, Lc.Lanes(Lc.Home(start, lim, w, old, r, new, olds), rest), Lc.Home(start, lim, w, old, r, new, olds))) ->
  Fi.Here(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, c, z, u, S.Cells{m, ks, notes, Lc.Lanes(Lc.Home(start, lim, w, old, r, new, olds), rest)}, Lc.Home(start, lim, w, old, r, new, olds), k, Wt.Trees(Kinds(own, c, es, xs))):
  (pa, (mo, (fi, (od, (pg, (wa, (eb, (sl, a)))))))) = h
  stands.at(bs, ns, y, top, two, ms, max, em, st, ps, c, k, z, u, start, lim, w, old, r, new, olds, m, ks, notes, rest, own, es, xs, pa, mo, fi, od, pg, wa, eb, sl, a)

def stands.based(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +max: Nat, +em: {max == N.Pages.most() : Nat}, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +notes: Spots(),
  +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +rest: List<&2, S.Lane>, +start: Nat, +lim: Nat, +w: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, la: S.Lay, +e: {Nat.add(960n, w) == base : Nat}, h: Given(bs, ns, y, top, two, ms, max, st, ps, c, k, z, u, m, ks, notes, own, es, xs, Con{S.Lane{0n, S.Space{start, lim, base, old, r, la}}, rest}, S.Space{start, lim, base, old, r, la})) ->
  Fi.Here(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, c, z, u, S.Cells{m, ks, notes, Con{S.Lane{0n, S.Space{start, lim, base, old, r, la}}, rest}}, S.Space{start, lim, base, old, r, la}, k, Wt.Trees(Kinds(own, c, es, xs))):
  match la h:
    case S.Lay{+new, +olds} +h:
      %e : Fi.Here(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, c, z, u, S.Cells{m, ks, notes, Con{S.Lane{0n, S.Space{start, lim, _, old, r, S.Lay{new, olds}}}, rest}}, S.Space{start, lim, _, old, r, S.Lay{new, olds}}, k, Wt.Trees(Kinds(own, c, es, xs)))
      stands.home(bs, ns, y, top, two, ms, max, em, st, ps, c, k, z, u, m, ks, notes, own, es, xs, rest, start, lim, w, old, r, new, olds,
        (%Equal.sym(Nat, Nat.add(960n, w), base, e) : Given(bs, ns, y, top, two, ms, max, st, ps, c, k, z, u, m, ks, notes, own, es, xs, Con{S.Lane{0n, S.Space{start, lim, _, old, r, S.Lay{new, olds}}}, rest}, S.Space{start, lim, _, old, r, S.Lay{new, olds}}); h))

def stands.here(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +max: Nat, +em: {max == N.Pages.most() : Nat}, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +notes: Spots(),
  +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +rest: List<&2, S.Lane>, s: S.Space, wd: Sh.Wide(y), b: Base.is(y, s), h: Given(bs, ns, y, top, two, ms, max, st, ps, c, k, z, u, m, ks, notes, own, es, xs, Con{S.Lane{0n, s}, rest}, s)) ->
  Fi.Here(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, c, z, u, S.Cells{m, ks, notes, Con{S.Lane{0n, s}, rest}}, s, k, Wt.Trees(Kinds(own, c, es, xs))):
  match s wd b h:
    case S.Space{+start, +lim, +base, +old, +r, +la} Tuple{+wd, _} +b h:
      stands.based(bs, ns, y, top, two, ms, max, em, st, ps, c, k, z, u, m, ks, notes, own, es, xs, rest, start, lim, Nat.sub(Rt.Layout.start(y), 960n), base, old, r, la,
        Equal.trans(Nat, Nat.add(960n, Nat.sub(Rt.Layout.start(y), 960n)), Rt.Layout.start(y), base, K.le.sub(960n, Rt.Layout.start(y), K.le.trans(960n, 992n, Rt.Layout.start(y), {==}, wd)), Equal.sym(Nat, base, Rt.Layout.start(y), b)), h)

# From the clauses of the state
# -----------------------------

# what N.Body and N.Loaded say of now, for all lanes
def Facts(+g: N.Prog, +q: Ss.Fix, +cs: S.Cells, +v: Mm.Buffers, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>) -> Data:
  Gc.And(S.Cells.fine(N.Prog.layout(g), cs), Gc.And(N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)), Gc.And(N.Memory.now(g, q, cs, v, mo, ck), Gc.And(N.Pieces.are(v, N.Prog.two(g), mo, p, kk, cl, cs), {N.Prog.layout(g) == Tn.layout() : Rt.Layout}))))

# q with the most pages of all, as Tu.Engine.is asks it of the first lane
def Big(q: Ss.Fix) -> Ss.Fix:
  match q:
    case Ss.Fix{+y, _, _, +st, +ps}:
      Ss.Fix{y, Gc.Lim.none{}, N.Pages.most(), st, ps}

def based(+y: Rt.Layout, +rest: List<&2, S.Lane>, +s: S.Space, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, h: N.Root.limits(Con{S.Lane{0n, s}, rest}, y, q, ck)) -> Base.is(y, s):
  match s h:
    case S.Space{_, _, _, _, _, _} Tuple{b, _}:
      b

def Aim(+g: N.Prog, +x: Ss.Fix, +c: Ss.Call, +z: S.Cpu, +u: Mm.Buffers, +cs: S.Cells, +s: S.Space, +k: Nt.Wd, +zs: Gc.Tree) -> Data:
  Fi.Here(g, x, c, z, u, cs, s, k, zs)

def fit.of(+y: Rt.Layout, cs: S.Cells, h: S.Cells.fine(y, cs)) -> Sh.Fit(y, cs):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{f, _}:
      f

def last.of(+y: Rt.Layout, +m: Words(), +shown: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, h: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> S.Cells.last(y, shown, notes, ss):
  (_, (l, _)) = h
  l

# with the lanes as a list whose first one is the lane
def listed(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +notes: Spots(),
  +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ss: List<&2, S.Lane>, +s: S.Space, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, wd: Sh.Wide(y), hd: Hp.Ex(List<&2, S.Lane>, rest => {ss == Con{S.Lane{0n, s}, rest} : List<&2, S.Lane>}), +lm: N.Root.limits(ss, y, q, ck), +h: Given(bs, ns, y, top, two, ms, N.Pages.most(), st, ps, c, k, z, u, m, ks, notes, own, es, xs, ss, s)) ->
  Aim(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, N.Pages.most(), st, ps}, c, z, u, S.Cells{m, ks, notes, ss}, s, k, Wt.Trees(Kinds(own, c, es, xs))):
  match hd:
    case Tuple{+rest, +e}:
      %Equal.sym(List<&2, S.Lane>, ss, Con{S.Lane{0n, s}, rest}, e) : Aim(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, N.Pages.most(), st, ps}, c, z, u, S.Cells{m, ks, notes, _}, s, k, Wt.Trees(Kinds(own, c, es, xs)))
      stands.here(bs, ns, y, top, two, ms, N.Pages.most(), {==}, st, ps, c, k, z, u, m, ks, notes, own, es, xs, rest, s, wd, based(y, rest, s, q, ck, (%e : N.Root.limits(_, y, q, ck); lm)), (%e : Given(bs, ns, y, top, two, ms, N.Pages.most(), st, ps, c, k, z, u, m, ks, notes, own, es, xs, _, s); h))

def watches(+own: Maybe<&2, S.Own>, +c: Ss.Call, +k: Nt.Wd, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +v: Mm.Buffers, +two: Nat, +m: Words(), +ks: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: N.Task.words(own, c, k, es, xs, ys, v, two, S.Cells{m, ks, notes, ss}, s)) -> Watches(own, c, k, es, xs, m, ks, s):
  (_, (_, (_, (_, (_, w))))) = h
  w

def Fix.layout(x: Ss.Fix) -> Rt.Layout:
  match x:
    case Ss.Fix{y, _, _, _, _}:
      y

def same.of(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), x: Ss.Fix, +u: Mm.Buffers, +m: Words(), h: Fi.Slice(N.Prog{bs, ns, y, top, two, ms}, x, u, m)) -> Gc.And({Fix.layout(x) == y : Rt.Layout}, {bs == Ss.Fix.bs(x) : S.Blocks()}):
  match x h:
    case Ss.Fix{_, _, _, _, _} Tuple{Tuple{e, _}, _}:
      e

def fixed(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +m0: Words(), +shown: Spots(), +m: Words(), +ks: Spots(), +notes: Spots(),
  +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +ss: List<&2, S.Lane>, +s: S.Space, +q: Ss.Fix, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>,
  fa: Facts(N.Prog{bs, ns, y, top, two, ms}, q, S.Cells{m0, shown, notes, ss}, v, mo, p, kk, cl, ck), +of: {S.Spaces.of(ss, 0n) == Some{s} : Maybe<&2, S.Space>}, +mr: Hp.Spots.more(ks, shown), wa: Watches(own, c, k, es, xs, m, ks, s),
  a: N.Prog.calls(N.Prog{bs, ns, y, top, two, ms}, 0n, c, k, z, u, S.Cells{m, ks, notes, ss}, s), +sl: Fi.Slice(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, N.Pages.most(), st, ps}, u, m), eb: {bs == Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, N.Pages.most(), st, ps}) : S.Blocks()}) ->
  Aim(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, N.Pages.most(), st, ps}, c, z, u, S.Cells{m, ks, notes, ss}, s, k, Wt.Trees(Kinds(own, c, es, xs))):
  (+fi, (od, ((+cn, (pg, lm)), (+pi, +ly)))) = fa
  +g = {N.Prog{bs, ns, y, top, two, ms} : N.Prog}
  +cs = {S.Cells{m0, shown, notes, ss} : S.Cells}
  +f2 = {fine(y, ks, m, cs, mr, fi) : S.Cells.fine(y, S.Cells{m, ks, notes, ss})}
  listed(bs, ns, y, top, two, ms, st, ps, c, k, z, u, m, ks, notes, own, es, xs, ss, s, q, ck, Sh.wide(y, ly), of.head(y, shown, notes, ss, s, last.of(y, m0, shown, notes, ss, fi), of), lm,
    (past(y, ks, m, cs, mr, Sh.past(g, q, cs, v, mo, p, kk, cl, ck, ly, fit.of(y, cs, fi), cn, pi)), (Sh.more(g, q, cs, v, mo, p, kk, cl, ck, 0n, s, ly, of, cn, pi), (f2, (od, (pg, (wa, (eb, (sl, a)))))))))

# LEMMA. The first lane was at its call c with the slice u, the memory m and the shown cells ks. v, cs: the state of now
def stands(g: N.Prog, x: Ss.Fix, cs: S.Cells, +v: Mm.Buffers, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>, +q: Ss.Fix, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(),
  +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers, +two: Nat,
  fa: Facts(g, q, cs, v, mo, p, kk, cl, ck), of: {S.Spaces.of(N.Cells.lanes(cs), 0n) == Some{s} : Maybe<&2, S.Space>}, mr: Hp.Spots.more(ks, Se.Cells.shown(cs)), wa: N.Task.words(own, c, k, es, xs, ys, w, two, Se.Cells.seen(cs, m, ks), s),
  a: N.Prog.calls(g, 0n, c, k, z, u, Se.Cells.seen(cs, m, ks), s), +sl: Fi.Slice(g, Big(x), u, m)) -> Fi.Here(g, Big(x), c, z, u, Se.Cells.seen(cs, m, ks), s, k, Wt.Trees(Kinds(own, c, es, xs))):
  match g x cs fa of mr wa a sl:
    case N.Prog{+bs, +ns, +y, +top, +tw, +ms} Ss.Fix{+y2, _, _, +st, +ps} S.Cells{+m0, +shown, +notes, +ss} fa +of +mr wa a +sl:
      +e = {L.fst({y2 == y : Rt.Layout}, {bs == Ss.Fix.bs(Ss.Fix{y2, Gc.Lim.none{}, N.Pages.most(), st, ps}) : S.Blocks()}, same.of(bs, ns, y, top, tw, ms, Ss.Fix{y2, Gc.Lim.none{}, N.Pages.most(), st, ps}, u, m, sl)) : {y2 == y : Rt.Layout}}
      +eb = {L.snd({y2 == y : Rt.Layout}, {bs == Ss.Fix.bs(Ss.Fix{y2, Gc.Lim.none{}, N.Pages.most(), st, ps}) : S.Blocks()}, same.of(bs, ns, y, top, tw, ms, Ss.Fix{y2, Gc.Lim.none{}, N.Pages.most(), st, ps}, u, m, sl)) : {bs == Ss.Fix.bs(Ss.Fix{y2, Gc.Lim.none{}, N.Pages.most(), st, ps}) : S.Blocks()}}
      %Equal.sym(Rt.Layout, y2, y, e) : Fi.Here(N.Prog{bs, ns, y, top, tw, ms}, Ss.Fix{_, Gc.Lim.none{}, N.Pages.most(), st, ps}, c, z, u, S.Cells{m, ks, notes, ss}, s, k, Wt.Trees(Kinds(own, c, es, xs)))
      fixed(bs, ns, y, top, tw, ms, st, ps, c, k, z, v, u, m0, shown, m, ks, notes, own, es, xs, ys, ss, s, q, mo, p, kk, cl, ck, fa, of, mr, watches(own, c, k, es, xs, ys, w, two, m, ks, notes, ss, s, wa), a,
        (%e : Fi.Slice(N.Prog{bs, ns, y, top, tw, ms}, Ss.Fix{_, Gc.Lim.none{}, N.Pages.most(), st, ps}, u, m); sl), eb)
