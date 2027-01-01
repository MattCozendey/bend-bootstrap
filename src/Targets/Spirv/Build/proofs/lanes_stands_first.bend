# The first lane stands at its call
# =================================
#
# What the state says of the first lane at the start of its call (N.Call.at and the clauses beside it) is what the walk to the next call starts from: Stands of ./lanes_turns.bend, for some place, engine, trees, words and function.
#
#   Slice         a premise: the program and the sizes of the buffers, for the slice at the call. In it is FlatZero, which the state does not say
#   LEMMA stands  with it the lane stands there

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/group.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/park_words.bend as Pw
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/state.bend as St
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ./lanes_turns.bend as Tu
import ./lane_called.bend as Lc
import ./lanes_stands_watch.bend as Wt

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# The registers of the lane
# -------------------------

def Sized(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And({W.Size(v, 0) == Some{Gr.U(Sc.Slice.size(two))} : Maybe<&2, U32>}, {Nm.fits(Nu.n30(), Sc.Slice.size(two)) == True{} : Bool})

# a word of control is there, whatever it says
def in.slice(+two: Nat, +v: Mm.Buffers, +i: Nat, +f: {Nm.fits(Nu.n32(), Sc.Slice.size(two)) == True{} : Bool}, +lo: {U32.is_lt(Gr.U(i), 1073741824) == True{} : Bool}, +lt: Li.Le(1n+i, Sc.Slice.size(two)), h: Sized(two, v)) -> W.In(v, 0, Gr.U(i)):
  (e, _) = h
  (Gr.U(Sc.Slice.size(two)), (e, K.and.i(U32.is_lt(Gr.U(i), 1073741824), U32.is_lt(Gr.U(i), Gr.U(Sc.Slice.size(two))), lo, Pw.below(i, Sc.Slice.size(two), f, lt))))

def fits.wide(+n: Nat, h: {Nm.fits(Nu.n30(), n) == True{} : Bool}) -> {Nm.fits(Nu.n32(), n) == True{} : Bool}:
  Nm.fits.more(Nu.n30(), 2n, n, h)

# the registers from 16 on, which the lane has beside those of Native
def Kept(+n: Lr.Nums, +v: Mm.Buffers, +us: Words()) -> Data:
  Gc.And(St.Words(us, n, v, 0, 16n), Gc.And(St.Blanks(4n, us), Gc.Le(List.length(&2, Nt.Wd, us), 16n)))

def kept.of(+n: Lr.Nums, +v: Mm.Buffers, +two: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +sz: Sized(two, v), +f: {Nm.fits(Nu.n32(), Sc.Slice.size(two)) == True{} : Bool}, h20: St.Has(n, Nt.Wd.adr{start}, v, 0, 20n), h21: St.Has(n, Nt.Wd.adr{old}, v, 0, 21n),
  h22: St.Has(n, Nt.Wd.num{0n}, v, 0, 22n), h25: St.Has(n, Nt.Wd.adr{lim}, v, 0, 25n), h27: St.Has(n, Nt.Wd.adr{base}, v, 0, 27n), h28: St.Has(n, Nt.Wd.adr{old}, v, 0, 28n)) -> Kept(n, v, Lc.Us(start, lim, base, old)):
  ((Rf.raw.nil.in(n, v, 0, 16n, (in.slice(two, v, 32n, f, {==}, {==}, sz), in.slice(two, v, 33n, f, {==}, {==}, sz))), (Rf.raw.nil.in(n, v, 0, 17n, (in.slice(two, v, 34n, f, {==}, {==}, sz), in.slice(two, v, 35n, f, {==}, {==}, sz))), (Rf.raw.nil.in(n, v, 0, 18n, (in.slice(two, v, 36n, f, {==}, {==}, sz), in.slice(two, v, 37n, f, {==}, {==}, sz))), (
    Rf.raw.nil.in(n, v, 0, 19n, (in.slice(two, v, 38n, f, {==}, {==}, sz), in.slice(two, v, 39n, f, {==}, {==}, sz))), (h20, (h21, (h22, (Rf.raw.nil.in(n, v, 0, 23n, (in.slice(two, v, 46n, f, {==}, {==}, sz), in.slice(two, v, 47n, f, {==}, {==}, sz))), (
    Rf.raw.nil.in(n, v, 0, 24n, (in.slice(two, v, 48n, f, {==}, {==}, sz), in.slice(two, v, 49n, f, {==}, {==}, sz))), (h25, (Rf.raw.nil.in(n, v, 0, 26n, (in.slice(two, v, 52n, f, {==}, {==}, sz), in.slice(two, v, 53n, f, {==}, {==}, sz))), (h27, (h28, Unit{}))))))))))))),
    (({==}, ({==}, ({==}, ({==}, Unit{})))), {==}))

# Pages
# -----

def mul.inj(a: Nat, b: Nat, +k: Nat, +pos: Gc.Le(1n, k), e: {Nat.mul(a, k) == Nat.mul(b, k) : Nat}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      K.ff({0n == 1n+q : Nat}, K.le.trans(1n, k, 0n, pos, (%Equal.sym(Nat, 0n, Nat.add(k, Nat.mul(q, k)), e) : Gc.Le(k, _); (%K.add.comm(Nat.mul(q, k), k) : Gc.Le(k, _); K.le.right(Nat.mul(q, k), k)))))
    case 1n+(+p) 0n:
      K.ff({1n+p == 0n : Nat}, K.le.trans(1n, k, 0n, pos, (%e : Gc.Le(k, _); (%K.add.comm(Nat.mul(p, k), k) : Gc.Le(k, _); K.le.right(Nat.mul(p, k), k)))))
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, x => 1n+x, p, q, mul.inj(p, q, k, pos, Li.cancel(k, Nat.mul(p, k), Nat.mul(q, k),
        (%K.add.comm(k, Nat.mul(p, k)) : {_ == Nat.add(Nat.mul(q, k), k) : Nat}; %K.add.comm(k, Nat.mul(q, k)) : {Nat.add(k, Nat.mul(p, k)) == _ : Nat}; e))))

# The function
# ------------

# how the call is made: a function that knows whether its argument is dead by a word, the others by their names
def Go.of(c: Ss.Call) -> Ss.Go:
  match c:
    case Ss.Call.block{f, Fl.Way.fun{_}, _, _}:
      Ss.Go.goto{Nt.Wd.fun{f}}
    case +c0:
      Ss.Go.jump{Ss.Call.fn(c0)}

def go.of(c: Ss.Call) -> Gc.And({Ss.Go.fn(Go.of(c)) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, {Ss.Go.suits(Go.of(c), c) == True{} : Bool}):
  match c:
    case Ss.Call.block{_, Fl.Way.fun{_}, _, _}:
      ({==}, {==})
    case Ss.Call.block{_, Fl.Way.run{}, _, _}:
      ({==}, {==})
    case Ss.Call.block{_, Fl.Way.exp{}, _, _}:
      ({==}, {==})
    case Ss.Call.block{_, Fl.Way.frame{}, _, _}:
      ({==}, {==})
    case Ss.Call.done{_}:
      ({==}, {==})
    case Ss.Call.eval{_, _}:
      ({==}, {==})
    case Ss.Call.apply{_, _, _, _}:
      ({==}, {==})
    case Ss.Call.call{_, _, _, _, _}:
      ({==}, {==})

# The lane
# --------

# A PREMISE. The program and the sizes of the buffers, for the slice v of a call in the memory m
def Slice(+g: N.Prog, +x: Ss.Fix, +v: Mm.Buffers, +m: Words()) -> Data:
  Gc.And(Tu.Prog.has(g, x, v), Tu.Buffers.fit(0n, N.Prog.two(g), v, m))

# Stands of ./lanes_turns.bend, for some place, engine, words and function, and what Here of ./lanes_meets.bend says besides. k: the word of the frames, zs: the trees of the watched frames
def Here(+g: N.Prog, +x: Ss.Fix, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +k: Nt.Wd, +zs: Gc.Tree) -> Data:
  Hp.Ex(Bl.Where, p => Hp.Ex(Hp.Eng, e => Hp.Ex(Bl.Words(), ws => Hp.Ex(Ss.Go, o => Gc.And(Gc.And({k == N.Call.word(c, ws) : Nt.Wd}, Bl.Where.fine(p, zs)), Tu.Stands(g, x, 0n, c, z, v, cs, s, p, e, zs, ws, o))))))

# what Where.fine of ./lanes_block.bend asks of the trees
def Good(+zs: Gc.Tree) -> Data:
  Gc.And(Gc.Le(Gc.Tree.count(zs), 958n), Gc.And(Bl.Watches(zs), Ak.Pure(zs)))

# the pages of the engine are those that the program counts
def pages.same(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +p: Bl.Where, +m: Words(), +r: Gc.Regs, +pg: Nat, +oks: List<&2, Bool>, +new: Spots(), +olds: Spots(), +zs: Gc.Tree, +n: Nat, +e: {Gc.Regs.end(r) == Nat.mul(n, Nt.Page.words()) : Nat},
  h: Bl.Lane.tight(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, p, Ss.Here{m, r, Hp.Eng{pg, max, oks}, new, olds}, zs)) -> {n == pg : Nat}:
  match p h:
    case Bl.Where{_, _, _, _, _, _} Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{end, _}}}}, _}}:
      mul.inj(n, pg, Nt.Page.words(), {==}, Equal.trans(Nat, Nat.mul(n, Nt.Page.words()), Gc.Regs.end(r), Nat.mul(pg, Nt.Page.words()), Equal.sym(Nat, Gc.Regs.end(r), Nat.mul(n, Nt.Page.words()), e), end))

# what the call says of the arrays in the memory, and of the room of the lane
def looks(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +c: Ss.Call, +k: Nt.Wd, z: S.Cpu, +v: Mm.Buffers, +m: Words(), +shown: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, +s: S.Space, a: N.Call.at(n, ms, top, 0n, c, k, z, v, S.Cells{m, shown, notes, ss}, s)) ->
  Gc.And(Ah.Flats(m, N.Pages.most()), S.Space.is_tight(s)):
  match z a:
    case S.Cpu{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{t, _}, Tuple{_, Tuple{f, _}}}}}}}}}}}}}:
      (f, t)

# for a space in the form Home
def home.of(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +max: Nat, +em: {max == N.Pages.most() : Nat}, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +k: Nt.Wd, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers,
  +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +r: Gc.Regs, +new: Spots(), +olds: Spots(), +m: Words(), +shown: Spots(), +notes: Spots(), +rest: List<&2, S.Lane>, +zs: Gc.Tree, +n: Nat,
  +eb: {bs == Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}) : S.Blocks()}, sl: Slice(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, v, m),
  +a: N.Prog.calls(N.Prog{bs, ns, y, top, two, ms}, 0n, c, k, S.Cpu{pc, fp, alt, sp, acc}, v, S.Cells{m, shown, notes, Lc.Lanes(Lc.Home(start, lim, w, old, r, new, olds), rest)}, Lc.Home(start, lim, w, old, r, new, olds)), tg: Lc.Called(y, max, st, ps, start, lim, w, old, r, new, olds, m, shown, notes, rest, Nil{}, zs), gz: Good(zs)) ->
  Here(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, c, S.Cpu{pc, fp, alt, sp, acc}, v, S.Cells{m, shown, notes, Lc.Lanes(Lc.Home(start, lim, w, old, r, new, olds), rest)}, Lc.Home(start, lim, w, old, r, new, olds), k, zs):
  (has, bf) = sl
  (+sz, bf2) = bf
  (_, +f30) = sz
  (+bank, (_, (+ws, ((_, cp), (_, (_, (wds, ((+ew, alls), (_, ((_, (h20, (h21, (h22, (h25, h27))))), ((tight, (_, h28)), ((_, (+q, (+eq, cnt))), _)))))))))))) = a
  (+pg, (+x, (+few, +tg2))) = tg
  (Lc.Place(y, start, lim, w, old, shown, notes, rest, x), (Hp.Eng{pg, max, Nil{}}, (ws, (Go.of(c), ((ew, (few, (Unit{}, gz))), (k, (eb, ((a, (bank, (cp, wds))), (({==}, ({==}, (K.add.comm(w, 960n), (few, Inl{({==}, {==})})))), (tg2, (Lc.words(Ss.Call.trees(c), m, new, olds, shown, Ap.app(notes, S.Spaces.spans(rest, y)), ws, alls), (go.of(c), (has, (((%pages.same(y, max, st, ps, Lc.Place(y, start, lim, w, old, shown, notes, rest, x), m, r, pg, Nil{}, new, olds, zs, q, eq, tg2) : St.Counts(True{}, v, 1, Nu.n16(), _); cnt), em), (kept.of(ns, v, two, start, lim, Nat.add(960n, w), old, sz, fits.wide(Sc.Slice.size(two), f30), h20, h21, h22, h25, h27, h28), (sz, bf2))))))))))))))))

# LEMMA, for a space in the form Home. n: how many frames the lane watches, zs: their trees
def home(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +max: Nat, +em: {max == N.Pages.most() : Nat}, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +k: Nt.Wd, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers,
  +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +r: Gc.Regs, +new: Spots(), +olds: Spots(), +m: Words(), +shown: Spots(), +notes: Spots(), +rest: List<&2, S.Lane>, +zs: Gc.Tree, +n: Nat,
  +past: Lc.Past(Lc.All(y, shown, notes, Lc.Home(start, lim, w, old, r, new, olds), rest), 32n), +more: Gc.Le(1n+Rt.Layout.start(y), old), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, Lc.Lanes(Lc.Home(start, lim, w, old, r, new, olds), rest)}),
  +order: N.Spaces.order(Lc.Lanes(Lc.Home(start, lim, w, old, r, new, olds), rest), y), +pages: N.Spaces.pages(Lc.Lanes(Lc.Home(start, lim, w, old, r, new, olds), rest), y), +room: N.Room.now(m, Lc.Home(start, lim, w, old, r, new, olds), n),
  +seen: Lc.Watched(m, new, olds, Bl.Some.words(Lc.Others(y, shown, notes, rest)), w, n, zs), +eb: {bs == Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}) : S.Blocks()}, +sl: Slice(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, v, m),
  +a: N.Prog.calls(N.Prog{bs, ns, y, top, two, ms}, 0n, c, k, S.Cpu{pc, fp, alt, sp, acc}, v, S.Cells{m, shown, notes, Lc.Lanes(Lc.Home(start, lim, w, old, r, new, olds), rest)}, Lc.Home(start, lim, w, old, r, new, olds)), +gz: Good(zs)) ->
  Here(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, c, S.Cpu{pc, fp, alt, sp, acc}, v, S.Cells{m, shown, notes, Lc.Lanes(Lc.Home(start, lim, w, old, r, new, olds), rest)}, Lc.Home(start, lim, w, old, r, new, olds), k, zs):
  +s = Lc.Home(start, lim, w, old, r, new, olds)
  +ft = {looks(ns, ms, top, c, k, S.Cpu{pc, fp, alt, sp, acc}, v, m, shown, notes, Lc.Lanes(s, rest), s, a) : Gc.And(Ah.Flats(m, N.Pages.most()), S.Space.is_tight(s))}
  home.of(bs, ns, y, top, two, ms, max, em, st, ps, c, k, pc, fp, alt, sp, acc, v, start, lim, w, old, r, new, olds, m, shown, notes, rest, zs, n, eb, sl, a, Lc.called(y, max, em, st, ps, start, lim, w, old, r, new, olds, m, shown, notes, rest, Nil{}, zs, n, past, more, fine, order, pages,
    L.fst(Ah.Flats(m, N.Pages.most()), S.Space.is_tight(s), ft), L.snd(Ah.Flats(m, N.Pages.most()), S.Space.is_tight(s), ft), room, seen), gz)
