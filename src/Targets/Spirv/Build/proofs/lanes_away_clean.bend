# The first lane away takes an offer: its memory starts again
# ==========================================================
#
# Begin of ./lanes_enter.bend for the first lane. It has its memory from the start, so the part Fresh is not for it, and Clean gives it a memory without a cell. LEMMA begin: ./lanes_enter_begins.bend says the same of a helper.
import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32.bend as Ut
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/turn.bend as Tu
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../tuning.bend as Tune
import ./lanes_begin.bend as Be
import ./lanes_clean_code.bend as Cc
import ./lanes_due_places.bend as Dp
import ./lanes_enter.bend as E
import ./lanes_enter_again.bend as Ea
import ./lanes_enter_begin.bend as Eb
import ./lanes_enter_begins.bend as Eb0
import ./lanes_enter_counted.bend as Ec
import ./lanes_enter_join.bend as Ej
import ./lanes_enter_memory.bend as Em
import ./lanes_enter_pass.bend as Ep
import ./lanes_jumps.bend as J
import ./lanes_state.bend as S
import ./lanes_watch.bend as Wa
import ./lanes_words.bend as Lw

def Xs() -> Data:
  List<&2, U32>

def May() -> Data:
  Maybe<&2, Me.St>

# The places
# ----------

# a word of a memory of q pages has a small address
def low(+x: Nat, +q: Nat, +fq: Wa.Fits16(q), +le: Gc.Le(x, Dp.Total(q))) -> Cc.Low(x):
  +f = {Nu.fits.le(Nm.n29(), x, Dp.Total(q), le, D0.fits.times2(13n, Nm.n16(), q, fq)) : {Nu.fits(Nm.n29(), x) == True{} : Bool}}
  +f32 = {Nu.fits.more(Nm.n29(), 3n, x, f) : {Nu.fits(Nm.n32(), x) == True{} : Bool}}
  (f32, (%Equal.sym(U32, U32.shrn(U32.from_nat(x), Nm.n29()), U32.from_nat(Q.halved(Nm.n29(), x)), Ut.shrn(Nm.n29(), x, f32)) : {_ == 0 : U32}; (%Equal.sym(Nat, Q.halved(Nm.n29(), x), 0n, Tu.fits.halved(Nm.n29(), x, f)) : {U32.from_nat(_) == 0 : U32}; {==})))

# those of a lane whose memory ends in these pages
def lows(+start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +q: Nat, +fq: Wa.Fits16(q), +a: Gc.Le(base, start), +b: Gc.Le(start, Nat.add(64n, lim)), +c: Gc.Le(Nat.add(64n, lim), old), +d: Gc.Le(old, end), +e: Gc.Le(end, Dp.Total(q))) -> Cc.Lows(Eb0.Slack(), start, lim, base, old, end):
  +t = Dp.Total(q)
  +lo = {K.le.trans(old, end, t, d, e) : Gc.Le(old, t)}
  +ll = {K.le.trans(Nat.add(64n, lim), old, t, c, lo) : Gc.Le(Nat.add(64n, lim), t)}
  +ls = {K.le.trans(start, Nat.add(64n, lim), t, b, ll) : Gc.Le(start, t)}
  (low(start, q, fq, ls), (low(lim, q, fq, K.le.trans(lim, Nat.add(64n, lim), t, K.le.right(64n, lim), ll)), (low(base, q, fq, K.le.trans(base, start, t, a, ls)), (low(old, q, fq, lo), (low(end, q, fq, e), Eb0.low(Eb0.Slack(), 16n, {==}, {==}))))))

# The run
# -------

# a question whose answer is no
def not.when(+a: Sh.Code, +vs: Xs(), +v: Mm.Buffers, +hm: S.Vars.has(vs, G.Me(), 0)) -> {Me.Code.run(G.When(G.V(G.Me()), a), 0, 0, 0, vs, v) == Some{Me.St{vs, v}} : May()}:
  +r = Me.Code.run(a, 0, 0, 0, vs, v)
  +z = {Some{Me.St{vs, v}} : May()}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Me(), 0), Some{0}, hm) : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(May(), U32.is_ne(x, 0), r, z), ws => cs => Some{Me.St{ws, cs}})) == z : May()}
  {==}

# the first lane only cleans its memory
def first(+vs: Xs(), +v: Mm.Buffers, +hm: S.Vars.has(vs, G.Me(), 0)) -> {Me.Code.run(E.Begin(), 0, 0, 0, vs, v) == Me.Code.run(G.Clean(), 0, 0, 0, vs, v) : May()}:
  Equal.cong(May(), May(), x => Me.St.then(x, ws => cs => Me.Code.run(G.Clean(), 0, 0, 0, ws, cs)), Me.Code.run(G.When(G.V(G.Me()), G.Fresh()), 0, 0, 0, vs, v), Some{Me.St{vs, v}}, not.when(G.Fresh(), vs, v, hm))

def Wrote(+two: Nat, +start: Nat, +lim: Nat, +old: Nat) -> St.Stores():
  Be.Cleaned(start, lim, old, Eb0.Rel(two))

# what it sees then
def Begun(+two: Nat, +start: Nat, +lim: Nat, +old: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  St.After(Wrote(two, start, lim, old), v)

def ran(+n: Lr.Nums, +two: Nat, +vs: Xs(), +v: Mm.Buffers, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +r: Le.Room(vs), +hm: S.Vars.has(vs, G.Me(), 0), +hr: S.Vars.has(vs, G.Rel(), Eb0.Rel(two)), +sz: Eb0.Sized(v, two), +id: Cc.Idle(n, v, start, lim, base, old, end, next)) -> Em.Ran(vs, v, Cd.Low8(old), Begun(two, start, lim, old, v)):
  +rel = Eb0.Rel(two)
  +o = Cd.Low8(old)
  +u = Begun(two, start, lim, old, v)
  +e2 = {Le.selfs(Cc.Known(rel), vs, (hr, Unit{})) : {Le.Puts(Cc.Known(rel), vs) == vs : Xs()}}
  +cl = {Be.clean.idle(n, 0, vs, v, rel, start, lim, old, r, Eb0.cleaned(v, two, start, lim, old, sz), Eb0.far(v, two, 97n, sz, {==}), Eb0.far(v, two, 96n, sz, {==}), Be.idle.start(n, v, start, lim, base, old, end, next, id)) : {Me.Code.run(G.Clean(), 0, 0, 0, Le.Puts(Cc.Known(rel), vs), v) == Some{Me.St{Eb.Out(o, Le.Puts(Cc.Known(rel), vs)), u}} : May()}}
  +c2 = {(%e2 : {Me.Code.run(G.Clean(), 0, 0, 0, _, v) == Some{Me.St{Eb.Out(o, _), u}} : May()}; cl) : {Me.Code.run(G.Clean(), 0, 0, 0, vs, v) == Some{Me.St{Eb.Out(o, vs), u}} : May()}}
  (Equal.trans(May(), Me.Code.run(E.Begin(), 0, 0, 0, vs, v), Me.Code.run(G.Clean(), 0, 0, 0, vs, v), Some{Me.St{Eb.Out(o, vs), u}}, first(vs, v, hm), c2), ([Le.Known{G.T(), U32.add(o, Cc.Slack8())}, Le.Known{G.T(), o}], ({==}, ({==}, {==}))))

# The memory
# ----------

def size(+two: Nat, +start: Nat, +lim: Nat, +old: Nat, +v: Mm.Buffers, +sz: Eb0.Sized(v, two)) -> {W.Size(Begun(two, start, lim, old, v), 1) == W.Size(v, 1) : Maybe<&2, U32>}:
  St.after.size(Wrote(two, start, lim, old), v, 1, Eb0.cleaned(v, two, start, lim, old, sz))

def numbers(c: S.Cells, +l: Nat, +s: S.Space, +t: S.Space, +e0: {S.Space.watch(t, 0n) == S.Space.watch(s, 0n) : Nat}, +e9: {S.Space.watch(t, 958n) == S.Space.watch(s, 958n) : Nat}, h: Ec.Numbers(S.Cells.mem(c), s)) -> Ec.Numbers(S.Cells.mem(Ea.With(c, l, t)), t):
  match c h:
    case S.Cells{+m, _, _, _} Tuple{+k, Tuple{+x, Tuple{+a, +b}}}:
      (k, (x, ((%Equal.sym(Nat, S.Space.watch(t, 0n), S.Space.watch(s, 0n), e0) : {Nt.Mem.get(m, Nat.sub(_, 1n)) == Nt.Wd.num{k} : Nt.Wd}; a), (%Equal.sym(Nat, S.Space.watch(t, 958n), S.Space.watch(s, 958n), e9) : {Nt.Mem.get(m, _) == Nt.Wd.num{x} : Nt.Wd}; b))))

def Out(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +l: Nat, +cs: S.Cells, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +vs: Xs(), +v: Mm.Buffers) -> Data:
  +t = Ej.Emptied(start, lim, base, old, end, next)
  K.P2(Em.Ran(vs, v, Cd.Low8(old), Begun(two, start, lim, old, v)), K.P2(E.Has(n, ms, l, Ea.With(cs, l, t), t, Begun(two, start, lim, old, v)), Ec.Numbers(S.Cells.mem(Ea.With(cs, l, t)), t)))

# LEMMA: Begin for the first lane, whose room is the lane l of the cells
def begin(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +l: Nat, +cs: S.Cells, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +li: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +lm: Nat, +end: Nat, +next: Nt.Wd, +la: S.Lay, +vs: Xs(), +v: Mm.Buffers,
  +r: Le.Room(vs), +hm: S.Vars.has(vs, G.Me(), 0), +hr: S.Vars.has(vs, G.Rel(), Eb0.Rel(two)), +sz: Eb0.Sized(v, two), +id: Cc.Idle(n, v, start, lim, base, old, end, next), +ls: Cc.Lows(Eb0.Slack(), start, lim, base, old, end), st: J.Stands(l, cs, Eb0.Space.of(start, lim, base, old, hp, li, from, to, tp, lm, end, next, la), v), +w: Lw.Words(S.Cells.mem(cs), n, ms, v, 1, 0n), +nu: Ec.Numbers(S.Cells.mem(cs), Eb0.Space.of(start, lim, base, old, hp, li, from, to, tp, lm, end, next, la))) ->
  Out(n, ms, two, l, cs, start, lim, base, old, end, next, vs, v):
  (+f, (+e, +rc)) = st
  +y = Tune.layout()
  +k = Eb0.Slack()
  +s = Eb0.Space.of(start, lim, base, old, hp, li, from, to, tp, lm, end, next, la)
  +t = Ej.Emptied(start, lim, base, old, end, next)
  +u = Begun(two, start, lim, old, v)
  +th = Eb0.cleaned(v, two, start, lim, old, sz)
  (ran(n, two, vs, v, start, lim, base, old, end, next, r, hm, hr, sz, id),
    (((Ea.fine(y, cs, l, s, t, Ea.blank.fit(y, s, k, Ep.fit.at(cs, y, l, s, e, f)), {==}, {==}, e, f), (Ea.lanes.with(cs, l, s, t, e), Ep.reaches(v, u, S.Space.watch(s, 958n), size(two, start, lim, old, v, sz), rc))),
      ({==}, (Cc.clean.space(n, v, Eb0.Rel(two), k, start, lim, base, old, end, next, th, Eb0.far(v, two, 97n, sz, {==}), Eb0.far(v, two, 96n, sz, {==}), {==}, ls, id),
        (%Equal.sym(List<&2, Nt.Wd>, S.Cells.mem(Ea.With(cs, l, t)), S.Cells.mem(cs), Ea.mem.with(cs, l, t)) : Lw.Words(_, n, ms, u, 1, 0n); Ea.words(S.Cells.mem(cs), Lw.Marked(n, ms), Wrote(two, start, lim, old), v, 1, 0n, th, {==}, w))))),
      numbers(cs, l, s, t, {==}, {==}, nu)))
