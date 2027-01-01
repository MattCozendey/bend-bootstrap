# Bulk.law and Gave.law, from what the next turn has to say
# ==========================================================
#
# At a turn with a mark the kind is bulk (./lanes_inside_kind.bend). Where a helper gives up the kind is none of those that go (./lanes_inside_gave.bend).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_inside_ahead.bend as Ah
import ./lanes_lane.bend as L
import ./lanes_inside_goes.bend as Go
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as Ist
import ./lanes_block.bend as Bl
import ./lanes_inside_kind.bend as Ki
import ./lanes_meets.bend as Mt
import ./lanes_inside_gave.bend as Gv
import ./lanes_main.bend as M
import ./lanes_next_means.bend as Me2

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# PREMISE. At a turn with a mark the machine says its frame and its function. Nx.Bulk of ./lanes_next_turn.bend does not say it now
def Cells.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: Ist.Ts() -> @+ys: Ist.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+now: Ah.Now -> @+pg: Nat -> @+d: Mt.Pose -> @+p: Bl.Where -> @+n: Nat ->
    Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now) -> Go.Past.call(h, own, c, es, s, k, at, now, pg, d, p, n) -> Go.Next(Go.Case.bulk{}, h, s, at, now, pg, d, p) -> Ki.Mark(Go.Two(h), now)

# PREMISE. Where a helper gave up its head touches only what the lane may, and it gives up at this place. Nx.Gave of ./lanes_next_turn.bend does not say it now
def Says.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: Ist.Ts() -> @+ys: Ist.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+now: Ah.Now -> @+pg: Nat -> @+d: Mt.Pose -> @+p: Bl.Where -> @+n: Nat ->
    Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now) -> Go.Past.call(h, own, c, es, s, k, at, now, pg, d, p, n) -> Go.Next(Go.Case.gave{}, h, s, at, now, pg, d, p) -> Gv.Shown(h, own, es, s, at, now, pg, p)

# PREMISE. The pass of the kind bulk makes the turn with a mark
def Mark.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: Ist.Ts() -> @+ys: Ist.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+now: Ah.Now -> @+pg: Nat -> @+d: Mt.Pose -> @+p: Bl.Where -> @+n: Nat ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now) -> Me2.Low(own, es, Bl.Call.below(c)) -> Go.Past.call(h, own, c, es, s, k, at, now, pg, d, p, n) -> Ki.Mark(Go.Two(h), now) -> {q == L.Deed.bulk{} : L.Deed} -> Go.Ends(h, x, u, a, cs, own, es, vm, more, s, at, now)

# LEMMA. Bulk.law of ./lanes_inside_goes.bend, for each kind
def bulk(+q: L.Deed, cells: Cells.law(q), mark: Mark.law(q)) -> Go.Bulk.law(q):
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => +vm => +more => +s => +k => +at => +now => +pg => +d => +p => +n =>
    right => me => +to => +lo => +pc => +nx =>
      +mk = cells(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(now)(pg)(d)(p)(n)(to)(pc)(nx)
      mark(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(now)(pg)(d)(p)(n)(right)(me)(to)(lo)(pc)(mk)(Ki.at.mark(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now, to, mk))

# LEMMA. Gave.law of ./lanes_inside_goes.bend, for each kind
def gave(+q: L.Deed, says: Says.law(q)) -> Go.Gave.law(q):
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => +vm => +more => +s => +k => +at => +now => +pg => +d => +p => +n =>
    right => me => +to => +lo => +pc => +nx =>
      Empty.absurd(Go.Ends(h, x, u, a, cs, own, es, vm, more, s, at, now), Gv.no.gave(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now, pg, d, p, n, to, pc, says(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(now)(pg)(d)(p)(n)(to)(pc)(nx)))
