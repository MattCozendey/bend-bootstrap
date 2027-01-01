# The first lane learns which forks are there
# ===========================================
#
# From the pass in which it begins, Learn of ../../Machine/group.bend, to the one in which it is done. The word l, h of the jump holds the frames fs, and the lane tracks nothing yet. LEMMA learned: after some passes the lane does its
# turns again, and it tracks the lowest 24 forks of fs, or none when its turns ended first. No cell changes but the list of the watched frames, and the variables us stay.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/order.bend as Or
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/impl.bend as Sel
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/passes_step.bend as Ps
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/park_out.bend as Po
import ../../Machine/proofs/park_whole.bend as Pk
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/learn_step.bend as Lt
import ../../Machine/proofs/learn_walk.bend as Lk
import ../../Machine/proofs/learn_pass.bend as Lp
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/frames.bend as Hf
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_watch.bend as Wa
import ./lanes_frame.bend as Fr
import ./lanes_note_law.bend as Nl
import ./lanes_topped.bend as Td2
import ./lanes_atop.bend as At
import ./lanes_now.bend as Nw
import ./lanes_stack.bend as Sk
import ./lanes_few_forks.bend as Fw
import ./lanes_learned.bend as Ld
import ./lanes_learn_top.bend as Lo
import ./lanes_learn_cut.bend as Cu

# The places
# ----------

def pair(ps: H.Spots(), +p: Gc.Spot, +q: Gc.Spot, h: A.Apart(ps, [p]), g: A.Apart(ps, [q])) -> A.Apart(ps, [p, q]):
  match ps p q h g:
    case Nil{} _ _ _ _:
      Unit{}
    case Con{Gc.Spot{_, _}, +rest} Gc.Spot{+a, +n} Gc.Spot{+b, +m} Tuple{Tuple{x, _}, r} Tuple{Tuple{y, _}, s}:
      ((x, (y, Unit{})), pair(rest, Gc.Spot{a, n}, Gc.Spot{b, m}, r, s))

def low.spot() -> H.Spots():
  [Gc.Spot{0n, 4n}]

def area(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +e: A.Of(ss, l, s), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss})) -> Gc.And(Gc.And(A.Apart(A.Lay.new(S.Space.lay(s)), Wa.Area(s)), A.Apart(A.Lay.old(S.Space.lay(s)), Wa.Area(s))), A.Apart(shown, Wa.Area(s))):
  +y = Tune.layout()
  +all = S.Spaces.spans(ss, y)
  +r = A.are.app(shown, A.app(notes, all), A.places.are(y, m, shown, notes, ss, fine))
  +q = A.are.app(notes, all, Wa.fst(S.Yes(S.Spots.are_apart(A.app(notes, all))), A.Apart(shown, A.app(notes, all)), r))
  +ba = Wa.snd(A.Apart(shown, notes), A.Apart(shown, all), A.apart.right(shown, notes, all, Wa.snd(S.Yes(S.Spots.are_apart(A.app(notes, all))), A.Apart(shown, A.app(notes, all)), r)))
  (Wa.cells(y, s, Wa.fits(ss, y, l, s, e, Wa.fst(S.Spaces.fit(ss, y), Gc.And(S.Cells.last(y, shown, notes, ss), S.Yes(S.Spots.are_apart(Con{S.Low.words(), A.app(shown, A.app(notes, all))}))), fine)), Wa.room(y, s, Wa.own(ss, y, l, s, e, Wa.fst(S.Yes(S.Spots.are_apart(all)), A.Apart(notes, all), q)))),
    Wa.first(y, shown, s, A.spans.of(ss, y, l, s, shown, e, ba)))

def lows(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +e: A.Of(ss, l, s), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss})) -> Gc.And(Gc.And(A.Apart(A.Lay.new(S.Space.lay(s)), low.spot()), A.Apart(A.Lay.old(S.Space.lay(s)), low.spot())), A.Apart(shown, low.spot())):
  +y = Tune.layout()
  +all = S.Spaces.spans(ss, y)
  +a = A.apart.app(shown, A.app(notes, all), 0n, 4n, A.places.low(y, m, shown, notes, ss, fine))
  +c = Wa.snd(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(all, 0n, 4n), A.apart.app(notes, all, 0n, 4n, Wa.snd(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(A.app(notes, all), 0n, 4n), a)))
  +fit = Wa.fits(ss, y, l, s, e, Wa.fst(S.Spaces.fit(ss, y), Gc.And(S.Cells.last(y, shown, notes, ss), S.Yes(S.Spots.are_apart(Con{S.Low.words(), A.app(shown, A.app(notes, all))}))), fine))
  (A.spans.cells(y, s, low.spot(), fit, A.apart.sym(low.spot(), S.Space.spans(y, s), A.spans.of(ss, y, l, s, low.spot(), e, (c, Unit{})))),
    A.apart.sym(low.spot(), shown, (Wa.fst(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(A.app(notes, all), 0n, 4n), a), Unit{})))

def open.of(+b: Nat, +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), h: Gc.And(Gc.And(A.Apart(new, [Gc.Spot{b, 960n}]), A.Apart(old, [Gc.Spot{b, 960n}])), A.Apart(shown, [Gc.Spot{b, 960n}])), g: Gc.And(Gc.And(A.Apart(new, low.spot()), A.Apart(old, low.spot())), A.Apart(shown, low.spot()))) -> Sk.Open(b, S.Lay{new, old}, shown):
  ((a, c), d) = h
  ((e, f), i) = g
  (pair(new, Gc.Spot{0n, 4n}, Gc.Spot{b, 960n}, e, a), (pair(old, Gc.Spot{0n, 4n}, Gc.Spot{b, 960n}, f, c), pair(shown, Gc.Spot{0n, 4n}, Gc.Spot{b, 960n}, i, d)))

# LEMMA: no cell that the lane reads is in its list of watched frames, or in the first words
def open(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +ns: H.Spots(), +os: H.Spots(), +e: A.Of(ss, l, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss})) -> Sk.Open(b, S.Lay{ns, os}, shown):
  +s = {S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}} : S.Space}
  open.of(b, ns, os, shown, (%Nl.sub.none(b) : Gc.And(Gc.And(A.Apart(ns, [Gc.Spot{_, 960n}]), A.Apart(os, [Gc.Spot{_, 960n}])), A.Apart(shown, [Gc.Spot{_, 960n}])); area(m, shown, notes, ss, l, s, e, fine)), lows(m, shown, notes, ss, l, s, e, fine))

# Which frames they are
# ---------------------

def Bound(xs: List<&2, S.Noted>, +t: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{S.Noted{_, +fs}, rest}:
      Gc.And(Gc.Le(1n+List.length(&2, Fl.Frame, fs), t), Bound(rest, t))

def bound.more(xs: List<&2, S.Noted>, +t: Nat, h: Bound(xs, t)) -> Bound(xs, 1n+t):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{S.Noted{_, +fs}, +rest} Tuple{l, more}:
      (K.le.succ(1n+List.length(&2, Fl.Frame, fs), t, l), bound.more(rest, t, more))

def bound.app(xs: List<&2, S.Noted>, +t: Nat, +f: Fl.Frame, +fs: S.Frames(), h: Bound(xs, t), +l: Gc.Le(1n+List.length(&2, Fl.Frame, fs), t)) -> Bound(List.append(&2, S.Noted, xs, [S.Noted{f, fs}]), t):
  match xs h:
    case Nil{} _:
      (l, Unit{})
    case Con{S.Noted{_, _}, +rest} Tuple{a, more}:
      (a, bound.app(rest, t, f, fs, more, l))

def fine.app(xs: List<&2, S.Noted>, +c: Ss.Call, +k: Nat, +f: Fl.Frame, +fs: S.Frames(), +t: Nat, h: Nw.Noted.fine(xs, c, k), b: Bound(xs, t), +lk: Gc.Le(k, t), +lt: Gc.Le(t, List.length(&2, Fl.Frame, fs)), +o: Nw.On(S.Call.frames(c), Con{f, fs})) -> Nw.Noted.fine(List.append(&2, S.Noted, xs, [S.Noted{f, fs}]), c, k):
  match xs h b:
    case Nil{} _ _:
      ((o, K.le.trans(k, t, List.length(&2, Fl.Frame, fs), lk, lt)), Unit{})
    case Con{S.Noted{_, +gs}, +rest} Tuple{x, more} Tuple{+l, less}:
      (x, fine.app(rest, c, 1n+List.length(&2, Fl.Frame, gs), f, fs, t, more, less, l, lt, o))

def fine.pick(fork: Bool, low: Bool, +c: Ss.Call, +f: Fl.Frame, +fs: S.Frames(), +xs: List<&2, S.Noted>, a: Gc.And(Nw.Noted.fine(List.append(&2, S.Noted, xs, [S.Noted{f, fs}]), c, 0n), Bound(List.append(&2, S.Noted, xs, [S.Noted{f, fs}]), 1n+List.length(&2, Fl.Frame, fs))), b: Gc.And(Nw.Noted.fine(xs, c, 0n), Bound(xs, 1n+List.length(&2, Fl.Frame, fs)))) -> Gc.And(Nw.Noted.fine(Ld.Found.next(fork, low, f, fs, xs), c, 0n), Bound(Ld.Found.next(fork, low, f, fs, xs), 1n+List.length(&2, Fl.Frame, fs))):
  match fork low:
    case True{} True{}:
      a
    case True{} False{}:
      b
    case False{} True{}:
      b
    case False{} False{}:
      b

def app.one(us: S.Frames(), +f: Fl.Frame, +fs: S.Frames()) -> {List.append(&2, Fl.Frame, us, Con{f, fs}) == List.append(&2, Fl.Frame, List.append(&2, Fl.Frame, us, [f]), fs) : S.Frames()}:
  match us:
    case Nil{}:
      {==}
    case Con{+g, +rest}:
      Equal.cong(S.Frames(), S.Frames(), z => Con{g, z}, List.append(&2, Fl.Frame, rest, Con{f, fs}), List.append(&2, Fl.Frame, List.append(&2, Fl.Frame, rest, [f]), fs), app.one(rest, f, fs))

def fine.next(fork: Bool, low: Bool, +c: Ss.Call, +f: Fl.Frame, +fs: S.Frames(), +xs: List<&2, S.Noted>, +o: Nw.On(S.Call.frames(c), Con{f, fs}), +h: Nw.Noted.fine(xs, c, 0n), +b: Bound(xs, List.length(&2, Fl.Frame, fs))) -> Gc.And(Nw.Noted.fine(Ld.Found.next(fork, low, f, fs, xs), c, 0n), Bound(Ld.Found.next(fork, low, f, fs, xs), 1n+List.length(&2, Fl.Frame, fs))):
  +t = List.length(&2, Fl.Frame, fs)
  fine.pick(fork, low, c, f, fs, xs, (fine.app(xs, c, 0n, f, fs, t, h, b, K.le.of_zero(t), K.le.refl(t), o), bound.app(xs, 1n+t, f, fs, bound.more(xs, t, b), K.le.refl(1n+t))), (h, bound.more(xs, t, b)))

def on.less(+js: S.Frames(), +f: Fl.Frame, +fs: S.Frames(), h: Nw.On(js, Con{f, fs})) -> Nw.On(js, fs):
  (+us, e) = h
  (List.append(&2, Fl.Frame, us, [f]), Equal.trans(S.Frames(), js, List.append(&2, Fl.Frame, us, Con{f, fs}), List.append(&2, Fl.Frame, List.append(&2, Fl.Frame, us, [f]), fs), e, app.one(us, f, fs)))

# LEMMA
def found.fine(fs: S.Frames(), gs: Lt.Frames(), +c: Ss.Call, +o: Nw.On(S.Call.frames(c), fs)) -> Gc.And(Nw.Noted.fine(Ld.Found(fs, gs), c, 0n), Bound(Ld.Found(fs, gs), List.length(&2, Fl.Frame, fs))):
  match fs gs o:
    case Nil{} Nil{} _:
      (Unit{}, Unit{})
    case Nil{} Con{_, _} _:
      (Unit{}, Unit{})
    case Con{_, _} Nil{} _:
      (Unit{}, Unit{})
    case Con{+f, +rest} Con{Lt.Frame{_, _, +fork}, +hs} +o0:
      +i = {found.fine(rest, hs, c, on.less(S.Call.frames(c), f, rest, o0)) : Gc.And(Nw.Noted.fine(Ld.Found(rest, hs), c, 0n), Bound(Ld.Found(rest, hs), List.length(&2, Fl.Frame, rest)))}
      fine.next(fork, Ld.Low(Lt.Forks(hs)), c, f, rest, Ld.Found(rest, hs), o0, Wa.fst(Nw.Noted.fine(Ld.Found(rest, hs), c, 0n), Bound(Ld.Found(rest, hs), List.length(&2, Fl.Frame, rest)), i), Wa.snd(Nw.Noted.fine(Ld.Found(rest, hs), c, 0n), Bound(Ld.Found(rest, hs), List.length(&2, Fl.Frame, rest)), i))

# The buffer
# ----------

def P(+q: Nat) -> Nat:
  Q.times2(13n, q)

def pages.top(+v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q)) -> {W.Size(v, 1) == Some{Gr.U(Nat.double(P(q)))} : Maybe<&2, U32>}:
  %Equal.sym(Nat, Nat.double(P(q)), Q.times2(14n, q), Q.times2.out(13n, q)) : {W.Size(v, 1) == Some{Gr.U(_)} : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Some{Gr.U(Q.times2(14n, q))}, pg, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.mul(U32.from_nat(q), 16384), Gr.U(Q.times2(14n, q)), Hf.u32.mul.page(q, fq)))

def top.fits(+q: Nat, +fq: Wa.Fits16(q)) -> {N.fits(Nu.n30(), Nat.double(P(q))) == True{} : Bool}:
  %Equal.sym(Nat, Nat.double(P(q)), Q.times2(14n, q), Q.times2.out(13n, q)) : {N.fits(Nu.n30(), _) == True{} : Bool}
  D0.fits.times2(14n, Nu.n16(), q, fq)

def room.list(+v: Mm.Buffers, +b: Nat, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q)) -> Pw.Room(v, 1, Nat.add(Sk.Slots(b), 48n)):
  +t = Nat.add(Sk.Slots(b), 48n)
  +f30 = top.fits(q, fq)
  +l = {(%Equal.sym(Nat, Nat.double(P(q)), Nat.mul(2n, P(q)), Cu.dbl(P(q))) : Gc.Le(t, _); Li.lin([b, P(q)], [Li.Hy{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{958n}}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.k{48n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}, {==}, (le, {==}))) : Gc.Le(t, Nat.double(P(q)))}
  +fd = N.fits.more(Nu.n30(), 2n, Nat.double(P(q)), f30)
  +ft = {N.fits.le(Nu.n30(), t, Nat.double(P(q)), l, f30) : {N.fits(Nu.n30(), t) == True{} : Bool}}
  +f2 = N.fits.more(Nu.n30(), 2n, t, ft)
  (Gr.U(Nat.double(P(q))), (pages.top(v, q, fq, pg), (Pk.le.word(t, Nat.double(P(q)), f2, fd, l), (Or.lt.le(Gr.U(t), 1073741824, Hf.lt.pow30(t, ft)), f2))))

def ground(+n: Lr.Nums, +v: Mm.Buffers, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y})) -> Lt.Ground(Nat.add(960n, b), Sk.Slots(b), v):
  +a = Nat.add(960n, b)
  +la = {Li.le([b, P(q)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.k{958n}}}, Li.E.v{1n}}], Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Li.E.v{1n}, (le, Unit{}), {==}) : Gc.Le(a, P(q))}
  +f29 = {N.fits.le(Nu.n29(), a, P(q), la, D0.fits.times2(13n, Nu.n16(), q, fq)) : {N.fits(Nu.n29(), a) == True{} : Bool}}
  (((%Sk.eight(a) : Pc.Fits(_); D0.fits.times2(3n, Nu.n29(), a, f29)), Li.lineq([b], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{960n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.k{1918n}}, {==})),
    ((%Sk.low.byte(a) : {Me.Read(v, 0, 54) == Some{_} : Maybe<&2, U32>}; Nl.base(n, v, start, lim, b, old, r, y, hsp)), room.list(v, b, q, fq, pg, le)))

# The variables
# -------------

# what the lane tracks when it begins, and the variables us, which stay
def Kept(+two: Nat, +us: Le.Sets()) -> Le.Sets():
  Con{Le.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, Con{Le.Known{G.On(), 1}, Con{Le.Known{G.Join(), 0}, Con{Le.Known{G.Fc(), 0}, Con{Le.Known{G.Ripe(), 0}, us}}}}}

# none of us is set by the end
def Clear(us: Le.Sets()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{Le.Known{+i, _}, rest}:
      K.P2({Bt.Numbers.has(Lo.Vars.of(), i) == False{} : Bool}, Clear(rest))

def clear.all(us: Le.Sets(), +xs: List<&2, U32>, +zs: List<&2, U32>, +rv: Le.Room(xs), +s: J.Sets(xs, zs, Lo.Vars.of()), c: Clear(us), h: Le.Has.all(us, xs)) -> Le.Has.all(us, zs):
  match us c h:
    case Nil{} _ _:
      Unit{}
    case Con{Le.Known{+i, +x}, +rest} Tuple{a, more} Tuple{b, less}:
      (T.sets.stay(xs, zs, Lo.Vars.of(), i, x, rv, a, s, b), clear.all(rest, xs, zs, rv, s, more, less))

# STATEMENT
# ---------

# m passes of the walk, and the last one, give the variables zs and the buffer u; the lane tracks the forks xs of the call c. No other word of the memory m0 is changed
def Learned(+c: Ss.Call, +us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space) -> Data:
  Hp.Ex(Nat, m => Hp.Ex(List<&2, U32>, ws => Hp.Ex(Mm.Buffers, d => Hp.Ex(List<&2, U32>, zs => Hp.Ex(Mm.Buffers, u => Hp.Ex(H.Mem(), k => Hp.Ex(List<&2, S.Noted>, xs =>
    Gc.And(Gc.And(Lp.Runs(m, 0, vs, v, ws, d), Gc.And(Lp.Loops(ws), J.Runs(G.Learn.pass(), ws, d, zs, u))), Gc.And(Gc.And(J.Tracks(None{}, Nil{}, xs, False{}, False{}, zs, u, n, ms, two, S.Cells{k, shown, notes, ss}, s), Nw.Room.now(k, s, J.Count(None{}, Nil{}, xs))),
      Gc.And(Gc.And(Nw.Noted.fine(xs, c, 0n), S.Wrote(m0, k, [J.Watch.spot(s)])), Gc.And(Gc.And(S.Vars.has(zs, G.Stage(), 0), S.Vars.has(zs, G.Mode(), G.Mode.none())), Gc.And(Le.Has.all(Con{Le.Known{Ma.Run(), 1}, us}, zs),
        Hp.Ex(Mm.Buffers, x => Gc.And(Cu.Alike(v, x), J.Writes(x, u, [Gr.U(Po.L(two, 49n))], J.Top.words(s))))))))))))))))

# Before the end
# --------------

# the lane is at the end of the walk with the variables ys, the buffer u and the memory m, whose list points to the frames xs, and x says how many they are
def Half(+x: Sh.Exp, +xs: List<&2, S.Noted>, +us: Le.Sets(), +ys: List<&2, U32>, +u: Mm.Buffers, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m0: H.Mem(), +m: H.Mem(), +shown: H.Spots(), +b: Nat, +y: S.Lay, +c: Ss.Call) -> Data:
  K.P2(K.P2({Me.Exp.eval(x, 0, ys, u) == Some{Gr.U(J.Count(None{}, Nil{}, xs))} : Maybe<&2, U32>}, Gc.Le(J.Count(None{}, Nil{}, xs), 24n)), K.P2(K.P2(Le.Has.all(Con{Le.Known{Ma.Run(), 1}, Kept(two, us)}, ys), Le.Room(ys)), K.P2(K.P2(Cu.Alike(v, u), Lw.Words(m, n, ms, u, 1, 0n)),
    K.P2(K.P2(S.Wrote(m0, m, [Gc.Spot{b, 960n}]), Ld.Seen(xs, m, y, shown, b)), K.P2(K.P2({Nt.Mem.get(m, b) == Nt.Mem.get(m0, b) : Nt.Wd}, {Nt.Mem.get(m, Td2.Late(b)) == Nt.Mem.get(m0, Td2.Late(b)) : Nt.Wd}), Nw.Noted.fine(xs, c, 0n))))))

def in.same(+v: Mm.Buffers, +u: Mm.Buffers, +i: U32, e: {Mm.Buffers.at(u, 0) == Mm.Buffers.at(v, 0) : Maybe<&2, Mm.Buffer>}, h: W.In(v, 0, i)) -> W.In(u, 0, i):
  (+k, (s, l)) = h
  (k, (Equal.trans(Maybe<&2, U32>, W.Size(u, 0), W.Size(v, 0), Some{k}, Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, z => W.Size.of(z), Mm.Buffers.at(u, 0), Mm.Buffers.at(v, 0), e), s), l))

def ready.of(+two: Nat, +us: Le.Sets(), +ys: List<&2, U32>, +u: Mm.Buffers, h: Le.Has.all(Con{Le.Known{Ma.Run(), 1}, Kept(two, us)}, ys), i: W.In(u, 0, Gr.U(Po.L(two, 49n))), f: {N.fits(Nu.n32(), Po.L(two, 49n)) == True{} : Bool}) -> Lo.Ready(ys, u, two):
  (_, (a, (b, (c, (d, (e, _)))))) = h
  (((a, b)), ((c, (d, e)), (i, f)))

def stay.of(+two: Nat, +us: Le.Sets(), +ys: List<&2, U32>, h: Le.Has.all(Con{Le.Known{Ma.Run(), 1}, Kept(two, us)}, ys)) -> Le.Has.all(Con{Le.Known{Ma.Run(), 1}, us}, ys):
  (r, (_, (_, (_, (_, (_, x)))))) = h
  (r, x)

def wrote.two(+m: H.Mem(), +k: H.Mem(), +o: H.Mem(), +b: Nat, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, h: S.Wrote(m, k, [Gc.Spot{b, 960n}]), g: S.Wrote(k, o, [J.Watch.spot(S.Space{start, lim, Nat.add(960n, b), old, r, y})])) -> S.Wrote(m, o, [J.Watch.spot(S.Space{start, lim, Nat.add(960n, b), old, r, y})]):
  +a = J.Watch.spot(S.Space{start, lim, Nat.add(960n, b), old, r, y})
  A.wrote.trans(m, k, o, [a], (%Equal.sym(Nat, Nat.sub(Nl.Spot(b, 0n), 1n), b, At.spot.count(b)) : S.Wrote(m, k, [Gc.Spot{_, 960n}]); h), g)

def close.of(+c: Ss.Call, +us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +m: Nat, +ws: List<&2, U32>, +d: Mm.Buffers, +hr: Lp.Runs(m, 0, vs, v, ws, d), +hl: Lp.Loops(ws),
  +x: Sh.Exp, +xs: List<&2, S.Noted>, +ys: List<&2, U32>, +u: Mm.Buffers, +mm: H.Mem(), +f: Lp.Comes(G.Learn.end(x), 0, ws, d, ys, u), +rm: Le.Room(ys), +hus: Le.Has.all(Con{Le.Known{Ma.Run(), 1}, us}, ys), +cl: Clear(us), +al: Cu.Alike(v, u), +wr: S.Wrote(m0, mm, [Gc.Spot{b, 960n}]), +fi: Nw.Noted.fine(xs, c, 0n), h: Lo.Ended(x, xs, ys, u, n, ms, two, mm, shown, notes, ss, start, lim, b, old, r, y)) ->
  Learned(c, us, vs, v, n, ms, two, m0, shown, notes, ss, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  (+zs, (+e, (+k, (run, (tr, (ro, (wk, (+st, (md, wt))))))))) = h
  (m, (ws, (d, (zs, (e, (k, (xs, ((hr, (hl, Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Learn.pass(), 0, 0, 0, ws, d), Me.Code.run(G.Learn.end(x), 0, 0, 0, ys, u), Some{Me.St{zs, e}}, f, run))), ((tr, ro), ((fi, wrote.two(m0, mm, k, b, start, lim, old, r, y, wr, wk)), (md,
    (clear.all(Con{Le.Known{Ma.Run(), 1}, us}, ys, zs, rm, st, ({==}, cl), hus), (u, (al, wt))))))))))))))

# from there to the end
def close(+c: Ss.Call, +us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +q: Nat, +c0: Nat, +x0: Nat, +cl: Clear(us), +fine: S.Cells.fine(Tune.layout(), S.Cells{m0, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b),
  +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hi: W.In(v, 0, Gr.U(Po.L(two, 49n))), +fl: {N.fits(Nu.n32(), Po.L(two, 49n)) == True{} : Bool}, +e0: {Nt.Mem.get(m0, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m0, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +m: Nat, +ws: List<&2, U32>, +d: Mm.Buffers, +hr: Lp.Runs(m, 0, vs, v, ws, d), +hl: Lp.Loops(ws),
  +x: Sh.Exp, +xs: List<&2, S.Noted>, +ys: List<&2, U32>, +u: Mm.Buffers, +mm: H.Mem(), +f: Lp.Comes(G.Learn.end(x), 0, ws, d, ys, u), h: Half(x, xs, us, ys, u, v, n, ms, two, m0, mm, shown, b, y, c)) ->
  Learned(c, us, vs, v, n, ms, two, m0, shown, notes, ss, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  ((+hx, +hc), ((+hv, +rm), ((+al, +hw), ((+wr, +se), ((+g1, +g2), +fi))))) = h
  +s = {S.Space{start, lim, Nat.add(960n, b), old, r, y} : S.Space}
  +a0 = {K.p2.fst({Mm.Buffers.at(u, 0) == Mm.Buffers.at(v, 0) : Maybe<&2, Mm.Buffer>}, {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}, al) : {Mm.Buffers.at(u, 0) == Mm.Buffers.at(v, 0) : Maybe<&2, Mm.Buffer>}}
  +a1 = {K.p2.snd({Mm.Buffers.at(u, 0) == Mm.Buffers.at(v, 0) : Maybe<&2, Mm.Buffer>}, {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}, al) : {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}}
  close.of(c, us, vs, v, n, ms, two, m0, shown, notes, ss, start, lim, b, old, r, y, m, ws, d, hr, hl, x, xs, ys, u, mm, f, rm, stay.of(two, us, ys, hv), cl, al, wr, fi,
    Lo.end(x, xs, ys, u, n, ms, two, mm, shown, notes, ss, start, lim, b, old, r, y, lane, q, c0, x0, rm, hc, hx, ready.of(two, us, ys, u, hv, in.same(v, u, Gr.U(Po.L(two, 49n)), a0, hi), fl), fine, of, fq,
      Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, a1, pg), le, hb, se, Wa.space0(n, v, u, a0, s, hsp), hw, Equal.trans(Nt.Wd, Nt.Mem.get(mm, b), Nt.Mem.get(m0, b), Nt.Wd.num{c0}, g1, e0), Equal.trans(Nt.Wd, Nt.Mem.get(mm, Td2.Late(b)), Nt.Mem.get(m0, Td2.Late(b)), Nt.Wd.num{x0}, g2, f0)))

# The two ways to the end
# -----------------------

def count.is(+xs: List<&2, S.Noted>) -> {J.Count(None{}, Nil{}, xs) == List.length(&2, S.Noted, xs) : Nat}:
  {==}

def Keeps(+two: Nat, +us: Le.Sets(), +l: U32, +kl: U32, +kh: U32) -> Le.Sets():
  Lp.Keeps(l, kl, kh, Kept(two, us))

def run.kept(+two: Nat, +us: Le.Sets(), +l: U32, +kl: U32, +kh: U32, +ys: List<&2, U32>, h: Le.Has.all(Keeps(two, us, l, kl, kh), ys)) -> Le.Has.all(Con{Le.Known{Ma.Run(), 1}, Kept(two, us)}, ys):
  (_, (_, (a, (_, (_, x))))) = h
  (a, x)

# the walk has found the forks
def half.found(+c: Ss.Call, +us: Le.Sets(), +ys: List<&2, U32>, +u: Mm.Buffers, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m0: H.Mem(), +shown: H.Spots(), +b: Nat, +ns: H.Spots(), +os: H.Spots(), +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b), +ws: Lw.Words(m0, n, ms, v, 1, 0n), +w: Nt.Wd, +fs: S.Frames(), +gs: Lt.Frames(), +fo: Sk.Follows(fs, gs, n, ms, m0, S.Lay{ns, os}, shown, w), +o: Nw.On(S.Call.frames(c), fs),
  +k: H.Keeps(m0, S.Lay{ns, os}, shown, S.Puts.on(Ld.Puts(gs, m0, b, w), m0), S.Lay{ns, os}, shown), +l: U32, +kl: U32, +kh: U32, h: Lp.Found(l, kl, kh, Kept(two, us), Lt.Forks(gs), Lk.All.noted(gs, Sk.Slots(b), v), ys, u)) ->
  Half(G.V(G.Ent()), Ld.Found(fs, gs), us, ys, u, v, n, ms, two, m0, S.Puts.on(Ld.Puts(gs, m0, b, w), m0), shown, b, S.Lay{ns, os}, c):
  (((+he, +hk), +rm), +eu) = h
  +y = {S.Lay{ns, os} : S.Lay}
  +xs = Ld.Found(fs, gs)
  +mm = S.Puts.on(Ld.Puts(gs, m0, b, w), m0)
  +ln = {Ld.found.len(fs, gs, n, ms, m0, y, shown, w, fo) : {List.length(&2, S.Noted, xs) == Lk.Few(Lt.Forks(gs)) : Nat}}
  +fi = {Ld.words(fs, gs, n, ms, m0, y, shown, m0, b, q, w, v, v, fq, le, fo, (ws, (pg, {==}))) : Ld.Fine(n, ms, mm, q, v, Lk.All.noted(gs, Sk.Slots(b), v))}
  +f2 = K.p2.snd(Lw.Words(mm, n, ms, Lk.All.noted(gs, Sk.Slots(b), v), 1, 0n), K.P2(Wa.Pages(Lk.All.noted(gs, Sk.Slots(b), v), q), Wa.Same0(v, Lk.All.noted(gs, Sk.Slots(b), v))), fi)
  +z = Lk.All.noted(gs, Sk.Slots(b), v)
  ((((%Equal.sym(Nat, List.length(&2, S.Noted, xs), Lk.Few(Lt.Forks(gs)), ln) : {Me.Exp.eval(G.V(G.Ent()), 0, ys, u) == Some{Gr.U(_)} : Maybe<&2, U32>}; he), (%Equal.sym(Nat, List.length(&2, S.Noted, xs), Lk.Few(Lt.Forks(gs)), ln) : Gc.Le(_, 24n); Cu.few.le(Lt.Forks(gs))))),
    ((run.kept(two, us, l, kl, kh, ys, hk), rm), ((%Equal.sym(Mm.Buffers, u, z, eu) : K.P2(Cu.Alike(v, _), Lw.Words(mm, n, ms, _, 1, 0n));
        ((K.p2.snd(Wa.Pages(z, q), Wa.Same0(v, z), f2), Equal.trans(Maybe<&2, U32>, W.Size(z, 1), Some{U32.mul(U32.from_nat(q), 16384)}, W.Size(v, 1), K.p2.fst(Wa.Pages(z, q), Wa.Same0(v, z), f2), Equal.sym(Maybe<&2, U32>, W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, pg))),
          K.p2.fst(Lw.Words(mm, n, ms, z, 1, 0n), K.P2(Wa.Pages(z, q), Wa.Same0(v, z)), fi))),
      (((Ld.Puts(gs, m0, b, w), ({==}, Ld.in.area(Ld.Puts(gs, m0, b, w), b, Lt.Forks(gs), Ld.below(gs, m0, b, w)))), Ld.seen(fs, gs, n, ms, m0, y, shown, w, fo, m0, mm, b, {==}, k, Ld.grows(gs, m0, b, w, hb))),
        ((Ld.count.stays(gs, m0, b, w), Ld.late.stays(gs, m0, b, w)), Wa.fst(Nw.Noted.fine(xs, c, 0n), Bound(xs, List.length(&2, Fl.Frame, fs)), found.fine(fs, gs, c, o)))))))

# the turns ended first
def Way.of(+b: Nat, +us: Le.Sets(), +ys: List<&2, U32>, +u: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +gs: Lt.Frames()) -> Data:
  K.P2(K.P2(Le.Has.all(Con{Le.Known{Ma.Run(), 1}, Kept(two, us)}, ys), Le.Room(ys)), K.P2(Lt.Ground(Nat.add(960n, b), Sk.Slots(b), u), Sigma<&2, &2, Lt.Frames(), as => Sigma<&2, &2, Lt.Frames(), hs => Cu.Way(Sk.Slots(b), as, hs, gs, u, v)>>))

def way.of(noting: Bool, +b: Nat, +us: Le.Sets(), +ys: List<&2, U32>, +u: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +gs: Lt.Frames(), +l: U32, +kl: U32, +kh: U32, +as: Lt.Frames(), +y: Mm.Buffers, ny: Lp.Near(Sk.Slots(b), y, Lk.All.noted(gs, Sk.Slots(b), v)), k: Lp.At(noting, l, kl, kh, Kept(two, us), Nat.add(960n, b), Sk.Slots(b), Lt.Forks(gs), y, as, ys, u)) -> Way.of(b, us, ys, u, v, two, gs):
  match noting ny k:
    case True{} Tuple{+hs, e} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{Tuple{hu, rm}, _}, _}, Tuple{Tuple{g, _}, Tuple{_, en}}}}}}}:
      ((run.kept(two, us, l, kl, kh, ys, hu), rm), (g, (as, (hs, (%Equal.sym(Mm.Buffers, Lk.All.noted(as, Sk.Slots(b), u), y, en) : {Lk.All.noted(hs, Sk.Slots(b), _) == Lk.All.noted(gs, Sk.Slots(b), v) : Mm.Buffers}; e)))))
    case False{} Tuple{+hs, e} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{Tuple{hu, rm}, _}, _}, Tuple{Tuple{g, _}, Tuple{_, en}}}}}}}:
      ((run.kept(two, us, l, kl, kh, ys, hu), rm), (g, (Nil{}, (hs, (%Equal.sym(Mm.Buffers, u, y, en) : {Lk.All.noted(hs, Sk.Slots(b), _) == Lk.All.noted(gs, Sk.Slots(b), v) : Mm.Buffers}; e)))))

def half.cut(+c: Ss.Call, +us: Le.Sets(), +ys: List<&2, U32>, +u: Mm.Buffers, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m0: H.Mem(), +shown: H.Spots(), +b: Nat, +y: S.Lay, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b), +ws: Lw.Words(m0, n, ms, v, 1, 0n), +gv: Lt.Ground(Nat.add(960n, b), Sk.Slots(b), v), +gs: Lt.Frames(), h: Way.of(b, us, ys, u, v, two, gs)) -> Half(G.K(0), Nil{}, us, ys, u, v, n, ms, two, m0, Cu.Mem(m0, b), shown, b, y, c):
  ((hk, rm), (+gu, (+as, (+hs, +wy)))) = h
  +a = Nat.add(960n, b)
  +sl = Sk.Slots(b)
  +pu = {Cu.pages(a, sl, q, as, hs, gs, u, v, gu, gv, wy, pg) : Wa.Pages(u, q)}
  +vs = {Cu.Blanks(24n, b) : List<&2, S.Put>}
  +be = {Cu.blanks.below(24n, b, {==}) : Ld.Below(vs, b, 24n)}
  (({==}, {==}), ((hk, rm), ((Cu.way.alike(a, sl, as, hs, gs, u, v, gu, gv, wy), Cu.cut(b, q, as, hs, gs, n, ms, m0, u, v, fq, le, ((gu, gv), (wy, ((pg, pu), ws))), pg, ws)), (((vs, ({==}, Ld.in.area(vs, b, 24n, be))), Unit{}),
    ((Wa.get.other(vs, m0, b, Ld.misses(vs, b, 24n, b, be, Inl{K.le.refl(b)})), Wa.get.other(vs, m0, Td2.Late(b), Ld.misses(vs, b, 24n, Td2.Late(b), be, Inr{Inr{Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{24n}}}, Li.E.a{Li.E.k{959n}, Li.E.v{0n}}, Unit{}, {==})}}))), Unit{})))))

# The law
# -------

# the variables when the walk begins, with l turns left
def Begins(+two: Nat, +us: Le.Sets(), +l: U32, +kl: U32, +kh: U32, +vs: List<&2, U32>) -> Data:
  K.P2(Lt.Walking(Keeps(two, us, l, kl, kh), vs, kl, kh, False{}, 0n, 0n), K.P2(Lp.Loose(us), Clear(us)))

def loose.kept(+two: Nat, +us: Le.Sets(), h: Lp.Loose(us)) -> Lp.Loose(Kept(two, us)):
  h

def ends(+c: Ss.Call, +us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +ns: H.Spots(), +os: H.Spots(), +lane: Nat, +q: Nat, +c0: Nat, +x0: Nat, +cl: Clear(us), +fine: S.Cells.fine(Tune.layout(), S.Cells{m0, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b),
  +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}), +hi: W.In(v, 0, Gr.U(Po.L(two, 49n))), +fl: {N.fits(Nu.n32(), Po.L(two, 49n)) == True{} : Bool}, +e0: {Nt.Mem.get(m0, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m0, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hwo: Lw.Words(m0, n, ms, v, 1, 0n),
  +w: Nt.Wd, +fs: S.Frames(), +gs: Lt.Frames(), +fo: Sk.Follows(fs, gs, n, ms, m0, S.Lay{ns, os}, shown, w), +o: Nw.On(S.Call.frames(c), fs), +kl: U32, +kh: U32, h: Lp.Walked(0, kl, kh, Kept(two, us), Nat.add(960n, b), Sk.Slots(b), Lt.Forks(gs), Lk.All.noted(gs, Sk.Slots(b), v), vs, v)) ->
  Learned(c, us, vs, v, n, ms, two, m0, shown, notes, ss, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}):
  (+m, (+ws, (+d, (+hr, (+hl, (+l, (+ys, (+u, e)))))))) = h
  match e:
    case Inl{(+f, (+noting, (+as, (+y, (ny, k)))))}:
      close(c, us, vs, v, n, ms, two, m0, shown, notes, ss, start, lim, b, old, r, S.Lay{ns, os}, lane, q, c0, x0, cl, fine, of, fq, pg, le, hb, hsp, hi, fl, e0, f0, m, ws, d, hr, hl, G.K(0), Nil{}, ys, u, Cu.Mem(m0, b), f,
        half.cut(c, us, ys, u, v, n, ms, two, m0, shown, b, S.Lay{ns, os}, q, fq, pg, le, hb, hwo, ground(n, v, start, lim, b, old, r, S.Lay{ns, os}, q, fq, pg, le, hsp), gs, way.of(noting, b, us, ys, u, v, two, gs, l, kl, kh, as, y, ny, k)))
    case Inr{(+f, g)}:
      +vs2 = {Ld.Puts(gs, m0, b, w) : List<&2, S.Put>}
      +s = {S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}} : S.Space}
      close(c, us, vs, v, n, ms, two, m0, shown, notes, ss, start, lim, b, old, r, S.Lay{ns, os}, lane, q, c0, x0, cl, fine, of, fq, pg, le, hb, hsp, hi, fl, e0, f0, m, ws, d, hr, hl, G.V(G.Ent()), Ld.Found(fs, gs), ys, u, S.Puts.on(vs2, m0), f,
        half.found(c, us, ys, u, v, n, ms, two, m0, shown, b, ns, os, q, fq, pg, le, hb, hwo, w, fs, gs, fo, o, Wa.keeps(Tune.layout(), m0, shown, notes, ss, lane, s, of, fine, vs2, (%Equal.sym(Nat, Nat.sub(b, 0n), b, Nl.sub.none(b)) : S.Puts.in(vs2, [Gc.Spot{_, 960n}]); Ld.in.area(vs2, b, Lt.Forks(gs), Ld.below(gs, m0, b, w)))), l, kl, kh, g))

def walked(+c: Ss.Call, +us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +ns: H.Spots(), +os: H.Spots(), +lane: Nat, +q: Nat, +c0: Nat, +x0: Nat, +l: U32, +kl: U32, +kh: U32, +bg: Begins(two, us, l, kl, kh, vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m0, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b),
  +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}), +hi: W.In(v, 0, Gr.U(Po.L(two, 49n))), +fl: {N.fits(Nu.n32(), Po.L(two, 49n)) == True{} : Bool}, +e0: {Nt.Mem.get(m0, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m0, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hwo: Lw.Words(m0, n, ms, v, 1, 0n),
  +w: Nt.Wd, +fs: S.Frames(), +o: Nw.On(S.Call.frames(c), fs), h: Sk.Stacked(fs, n, ms, m0, S.Lay{ns, os}, shown, b, v, w, kl, kh)) ->
  Learned(c, us, vs, v, n, ms, two, m0, shown, notes, ss, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}):
  (+gs, (+fo, +st)) = h
  +lo = {K.p2.snd(Lt.Walking(Keeps(two, us, l, kl, kh), vs, kl, kh, False{}, 0n, 0n), K.P2(Lp.Loose(us), Clear(us)), bg) : K.P2(Lp.Loose(us), Clear(us))}
  ends(c, us, vs, v, n, ms, two, m0, shown, notes, ss, start, lim, b, old, r, ns, os, lane, q, c0, x0, K.p2.snd(Lp.Loose(us), Clear(us), lo), fine, of, fq, pg, le, hb, hsp, hi, fl, e0, f0, hwo, w, fs, gs, fo, o, kl, kh,
    Lp.walk(0, l, kl, kh, Kept(two, us), Nat.add(960n, b), Sk.Slots(b), gs, vs, v, ((K.p2.fst(Lt.Walking(Keeps(two, us, l, kl, kh), vs, kl, kh, False{}, 0n, 0n), K.P2(Lp.Loose(us), Clear(us)), bg), loose.kept(two, us, K.p2.fst(Lp.Loose(us), Clear(us), lo))),
      (st, (ground(n, v, start, lim, b, old, r, S.Lay{ns, os}, q, fq, pg, le, hsp), Fw.fits(fs, gs, n, ms, m0, S.Lay{ns, os}, shown, w, v, q, fq, pg, hwo, fo))))))

def learned.at(+c: Ss.Call, +us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +ns: H.Spots(), +os: H.Spots(), +lane: Nat, +q: Nat, +l: U32, +kl: U32, +kh: U32, +bg: Begins(two, us, l, kl, kh, vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m0, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b),
  +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}), +hi: W.In(v, 0, Gr.U(Po.L(two, 49n))), +fl: {N.fits(Nu.n32(), Po.L(two, 49n)) == True{} : Bool}, +hwo: Lw.Words(m0, n, ms, v, 1, 0n),
  +w: Nt.Wd, +fs: S.Frames(), +o: Nw.On(S.Call.frames(c), fs), +h: Sk.Stacked(fs, n, ms, m0, S.Lay{ns, os}, shown, b, v, w, kl, kh), nu: At.Counts(m0, b, 0n)) ->
  Learned(c, us, vs, v, n, ms, two, m0, shown, notes, ss, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}):
  (+e0, (+x0, (+f0, _))) = nu
  walked(c, us, vs, v, n, ms, two, m0, shown, notes, ss, start, lim, b, old, r, ns, os, lane, q, 0n, x0, l, kl, kh, bg, fine, of, fq, pg, le, hb, hsp, hi, fl, e0, f0, hwo, w, fs, o, h)

# the word l, h points to the frames fs, or to the bottom frame when there are none
def Points(+n: Lr.Nums, +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +fs: S.Frames(), +l: U32, +h: U32) -> Data:
  Hp.Ex(Nt.Wd, w => Gc.And(Lr.Is(n, w, l, h), S.Holds(m, y, shown, Re.Frames.tree(fs), w)))

def word.is(fs: S.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +w: Nt.Wd, +l: U32, +h: U32, r: Lr.Is(n, w, l, h), x: S.Holds(m, y, shown, Re.Frames.tree(fs), w)) -> Lw.Is(n, ms, w, l, h):
  match fs x:
    case Nil{} +x0:
      Fr.pointer(n, ms, m, w, l, h, Fr.header(Re.Pair.trees(Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sel.Rt.done()}}}, Gc.Tree.leaf{Nt.Wd.none{}}), m, y, shown, w, x0), r)
    case Con{Fl.Frame{+g, +vs}, +rest} +x0:
      Fr.pointer(n, ms, m, w, l, h, Fr.header(Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), g}}, Gc.Tree.con{Re.Frames.tree(rest), Re.Val.tree(vs, True{})}}, m, y, shown, w, x0), r)

# LEMMA
def learned(+c: Ss.Call, +us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +ns: H.Spots(), +os: H.Spots(), +lane: Nat, +l: U32, +kl: U32, +kh: U32, +fs: S.Frames(), +bg: Begins(two, us, l, kl, kh, vs), +st: J.Stands(lane, S.Cells{m0, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}, v),
  +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}), +hi: W.In(v, 0, Gr.U(Po.L(two, 49n))), +fl: {N.fits(Nu.n32(), Po.L(two, 49n)) == True{} : Bool}, nu: Nw.Room.now(m0, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}, 0n), +hwo: Lw.Words(m0, n, ms, v, 1, 0n), +o: Nw.On(S.Call.frames(c), fs),
  fw: Points(n, m0, S.Lay{ns, os}, shown, fs, kl, kh)) ->
  Learned(c, us, vs, v, n, ms, two, m0, shown, notes, ss, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}}):
  (+fine, (+of, (+q, (+fq, (+pg, +le))))) = st
  (+w, (+hw, +hh)) = fw
  learned.at(c, us, vs, v, n, ms, two, m0, shown, notes, ss, start, lim, b, old, r, ns, os, lane, q, l, kl, kh, bg, fine, of, fq, pg, le, Nl.start.of(lane, m0, shown, notes, ss, start, lim, Nat.add(960n, b), old, r, S.Lay{ns, os}, v, (fine, (of, (q, (fq, (pg, le)))))), hsp, hi, fl, hwo, w, fs, o,
    Sk.stack(fs, n, ms, m0, ns, os, shown, b, v, w, kl, kh, q, fq, pg, open(m0, shown, notes, ss, lane, start, lim, b, old, r, ns, os, of, fine), hwo, word.is(fs, n, ms, m0, S.Lay{ns, os}, shown, w, kl, kh, hw, hh), hh), At.counts(m0, start, lim, b, old, r, S.Lay{ns, os}, 0n, nu))
