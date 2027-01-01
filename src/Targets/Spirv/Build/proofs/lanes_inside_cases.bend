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
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/ks.bend as Ks
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_own_notes.bend as On
import ./lanes_own_view.bend as O
import ./lanes_inside_loads.bend as Ld
import ./lanes_main.bend as M
import ./lanes_next_means.bend as Me2

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# at a turn with a mark the machine says its frame and its function
def cells(+h: L.Here, +s: S.Space, +at: Ah.At, now: Ah.Now, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, nx: Go.Next(Go.Case.bulk{}, h, s, at, now, pg, d, p)) -> Ki.Mark(Go.Two(h), now):
  match now nx:
    case Ah.Now{_, _, _, _, _} Tuple{+d3, Tuple{+w3, Tuple{+z1, Tuple{+u1, Tuple{+gs, Tuple{+t, +k}}}}}}:
      (k, (d3, (w3, (z1, (u1, (gs, t))))))

# the words that the head of this turn touches
def Touches(+h: L.Here, now: Ah.Now) -> T.Touches():
  match now:
    case Ah.Now{_, +z, +w, _, _}:
      T.Code.touches(Ks.Turn.head(), 0, 0, 0, S.Cpu.vars(z, Gr.U(Go.Two(h))), w)

def Noted(+own: Maybe<&2, S.Own>, +es: Es(), +s: S.Space, at: Ah.At) -> O.Ps():
  match at:
    case Ah.At{_, _, _, _, _, +ns, +ms}:
      On.Notes(ms, N.Task.count(own, es, ns), s)

# PREMISE, of the package of More.law. Where a helper gave up its head loads no word that the lane noted
def Free.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: Ist.Ts() -> @+ys: Ist.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+now: Ah.Now -> @+pg: Nat -> @+d: Mt.Pose -> @+p: Bl.Where -> @+n: Nat ->
    Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now) -> Go.Past.call(h, own, c, es, s, k, at, now, pg, d, p, n) -> Go.Next(Go.Case.gave{}, h, s, at, now, pg, d, p) -> O.Frees(Noted(own, es, s, at), Touches(h, now))

def says(+h: L.Here, +own: Maybe<&2, S.Own>, +es: Es(), +s: S.Space, at: Ah.At, now: Ah.Now, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, nx: Go.Next(Go.Case.gave{}, h, s, at, now, pg, d, p), fr: O.Frees(Noted(own, es, s, at), Touches(h, now))) -> Gv.Shown(h, own, es, s, at, now, pg, p):
  match at now nx fr:
    case Ah.At{_, _, _, _, _, +ns, +ms} Ah.Now{_, +z, +w, _, +last} Tuple{+l1, Tuple{Tuple{+up, Tuple{+my, +rd}}, _}} fr:
      (l1, (up, ((my, rd), (fr, Ld.head(L.Here.l(h), S.Cpu.vars(z, Gr.U(Go.Two(h))), w)))))

# PREMISE. The pass of the kind bulk makes the turn with a mark
def Mark.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: Ist.Ts() -> @+ys: Ist.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+now: Ah.Now -> @+pg: Nat -> @+d: Mt.Pose -> @+p: Bl.Where -> @+n: Nat ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now) -> Me2.Low(own, es, Bl.Call.below(c)) -> Go.Past.call(h, own, c, es, s, k, at, now, pg, d, p, n) -> Ki.Mark(Go.Two(h), now) -> {q == L.Deed.bulk{} : L.Deed} -> Go.Ends(h, x, u, a, cs, own, es, vm, more, s, at, now)

# LEMMA. Bulk.law of ./lanes_inside_goes.bend, for each kind
def bulk(+q: L.Deed, mark: Mark.law(q)) -> Go.Bulk.law(q):
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => +vm => +more => +s => +k => +at => +now => +pg => +d => +p => +n =>
    right => me => +to => +lo => +pc => +nx =>
      +mk = {cells(h, s, at, now, pg, d, p, nx) : Ki.Mark(Go.Two(h), now)}
      mark(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(now)(pg)(d)(p)(n)(right)(me)(to)(lo)(pc)(mk)(Ki.at.mark(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now, to, mk))

# LEMMA. Gave.law of ./lanes_inside_goes.bend, for each kind
def gave(+q: L.Deed, free: Free.law(q)) -> Go.Gave.law(q):
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => +vm => +more => +s => +k => +at => +now => +pg => +d => +p => +n =>
    right => me => +to => +lo => +pc => +nx =>
      Empty.absurd(Go.Ends(h, x, u, a, cs, own, es, vm, more, s, at, now), Gv.no.gave(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now, pg, d, p, n, to, pc, says(h, own, es, s, at, now, pg, d, p, nx, free(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(now)(pg)(d)(p)(n)(to)(pc)(nx))))
