# More.law and More.call.law, from facts of one turn
# ==================================================
#
# More.law of ./lanes_inside_stay.bend and More.call.law of ./lanes_inside_hop_ran.bend are the same facts, for the turn that stays in its call (Site.stay) and for the jump to the next call (Site.call). LEMMA stays, LEMMA calls: both, from
#
#   Guard.law    OPEN. The turn is one of the way of Ways.hops.law (./lanes_hops.bend), so it has Turn.more of ../../Machine/proofs/host/more.bend with Lane.asks of ./lanes_hops_asked.bend, and it does not leave the call. From Ways.hops.law, Follows.law, Asked.law and Kept.next.law
#   Blank.law    OPEN. In a helper the words of control that Named of ./lanes_inside_slice.bend names have high halves 0, and the counts of the pages are 0
#   Words.law    OPEN, of one turn alone: Turn.more gives each clause of More that names no noted word, and the two clauses for the first lane
#   Free.law     OPEN, package 12: the turn touches no noted word, and neither do the loads of the flags

import Base
import ./lanes_inside_ahead.bend as Ah
import ./lanes_behind_sees.bend as Be
import ./lanes_block.bend as Bl
import ./lanes_inside_case.bend as Cas
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_inside_goes.bend as Go
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_hops_asked.bend as Ha
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_inside_hop_ran.bend as Hr
import ./lanes_host_starts.bend as Hs
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as Ist
import ./lanes_inside_stay.bend as Isy
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_kept_rule.bend as Kr
import ./lanes_lane.bend as L
import ./lanes_says.bend as Lss
import ../../Machine/impl.bend as Ma
import ../../Shader/proofs/meaning.bend as Me
import ../../Model/shared/memory.bend as Mm
import ./lanes_inside_more.bend as Mr
import ./lanes_meets.bend as Mt
import ../../Machine/proofs/host/more.bend as Mw
import ./lanes_now.bend as N
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_next_turn.bend as Nx
import ./lanes_next_means.bend as Nxm
import ./lanes_own_view.bend as O
import ./lanes_own_notes.bend as On
import ./lanes_inside_owned.bend as Ow
import ./lanes_state.bend as S
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_inside_stays.bend as Sy
import ./lanes_track.bend as Tr

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the lane is in its call still
def Deep(+ws: Isy.Vs()) -> Data:
  Hp.Ex(U32, n => Gc.And(S.Vars.has(ws, Ma.Sp(), n), {U32.is_eq(n, 0) == False{} : Bool}))

# the guard of one turn. ss is free: no clause of Turn.more looks at it
def Guarded(+l: Nat, +s: S.Space, +q: Ck.Rule, +vs: Isy.Vs(), +w: Mm.Buffers, +ws: Isy.Vs()) -> Data:
  Gc.And(Yes(Mw.Turn.more(Ha.Lane.asks(l, s, q, Nil{}), vs, w)), Deep(ws))

# the words of ps are 0
def Zeros(ps: List<&2, Nat>, +w: Mm.Buffers) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{+p, rest}:
      Gc.And(S.Control.is(w, Gr.U(p), 0), Zeros(rest, w))

def Highs() -> List<&2, Nat>:
  [17n, 19n, 21n, 23n, 25n, 27n, 29n, 41n, 43n, 44n, 45n, 51n, 55n, 57n, 32n, 33n, 34n, 35n, 36n, 37n, 38n, 39n]

def Blank(l: Nat, +w: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Unit
    case 1n+_:
      Zeros(Highs(), w)

# a), c) and d) of ./lanes_inside_more.bend
def Apart(+two: Nat, +q: Ck.Rule, +ns: O.Ps(), +vs: Isy.Vs(), +w: Mm.Buffers, +ws: Isy.Vs(), +u: Mm.Buffers) -> Data:
  Gc.And(O.Frees(ns, Be.Touched(vs, w)), Gc.And(Hp.Ex(Gt.Mid, m => Gc.And(Gt.Mid.is(vs, w, m), Mr.Frames(q, ns, m, w))), Mr.Fork(q, ns, ws, u)))

# b), e), f), g) and h)
def Still(+l: Nat, +two: Nat, +s: S.Space, +vs: Isy.Vs(), +w: Mm.Buffers, +ws: Isy.Vs(), +u: Mm.Buffers) -> Type:
  Gc.And(Ow.Firsts(l, Be.Touched(vs, w)), Gc.And(Mr.Stays(l, two, w, u), Gc.And(Mr.High(u, Be.Touched(vs, w)), Isy.Count(l, s, w, u)))) & Sy.Ends(l, w, u)

def Notes(+own: Maybe<&2, S.Own>, +es: Isy.Es(), +s: S.Space, at: Ah.At) -> O.Ps():
  match at:
    case Ah.At{_, _, _, _, _, +ns, +ms}:
      On.Notes(ms, N.Task.count(own, es, ns), s)

def Guard.law(+q: L.Deed, +r: Cas.Site) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: Ist.Ts() -> @+ys: Ist.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Isy.Es() -> @+vm: Isy.Vs() -> @+more: Isy.Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+j: Nat -> @+z: S.Cpu -> @+w: Mm.Buffers -> @+t: Mm.Buffers -> @+last: Bool -> @+pg: Nat -> @+d: Mt.Pose -> @+p: Bl.Where -> @+n: Nat -> @+goes: Bool -> @+z1: S.Cpu -> @+u1: Mm.Buffers -> @+gs: N.Halfs() ->
    Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}) -> Nxm.Low(own, es, Bl.Call.below(c)) -> Go.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n) -> Cas.Made(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Ist.Prog(I.Tn(h)), z, w, z1, u1, gs) -> Cas.Site.is(r, goes, Ist.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1) ->
      @+vs: Isy.Vs() -> @+ws: Isy.Vs() -> Tr.From(Go.Two(h), vs, z) -> N.Turned(Go.Two(h), vs, w, ws, u1) -> S.Vars.cpu(ws, z1) -> Guarded(L.Here.l(h), s, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), vs, w, ws)

def Blank.law(+q: L.Deed, +r: Cas.Site) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: Ist.Ts() -> @+ys: Ist.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Isy.Es() -> @+vm: Isy.Vs() -> @+more: Isy.Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+j: Nat -> @+z: S.Cpu -> @+w: Mm.Buffers -> @+t: Mm.Buffers -> @+last: Bool -> @+pg: Nat -> @+d: Mt.Pose -> @+p: Bl.Where -> @+n: Nat -> @+goes: Bool -> @+z1: S.Cpu -> @+u1: Mm.Buffers -> @+gs: N.Halfs() ->
    Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}) -> Nxm.Low(own, es, Bl.Call.below(c)) -> Go.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n) -> Cas.Made(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Ist.Prog(I.Tn(h)), z, w, z1, u1, gs) -> Cas.Site.is(r, goes, Ist.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1) ->
      @+vs: Isy.Vs() -> @+ws: Isy.Vs() -> Tr.From(Go.Two(h), vs, z) -> N.Turned(Go.Two(h), vs, w, ws, u1) -> S.Vars.cpu(ws, z1) -> Blank(L.Here.l(h), w)

def Free.law(+q: L.Deed, +r: Cas.Site) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: Ist.Ts() -> @+ys: Ist.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Isy.Es() -> @+vm: Isy.Vs() -> @+more: Isy.Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+j: Nat -> @+z: S.Cpu -> @+w: Mm.Buffers -> @+t: Mm.Buffers -> @+last: Bool -> @+pg: Nat -> @+d: Mt.Pose -> @+p: Bl.Where -> @+n: Nat -> @+goes: Bool -> @+z1: S.Cpu -> @+u1: Mm.Buffers -> @+gs: N.Halfs() ->
    Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}) -> Nxm.Low(own, es, Bl.Call.below(c)) -> Go.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n) -> Cas.Made(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Ist.Prog(I.Tn(h)), z, w, z1, u1, gs) -> Cas.Site.is(r, goes, Ist.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1) ->
      @+vs: Isy.Vs() -> @+ws: Isy.Vs() -> Tr.From(Go.Two(h), vs, z) -> N.Turned(Go.Two(h), vs, w, ws, u1) -> S.Vars.cpu(ws, z1) -> Guarded(L.Here.l(h), s, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), vs, w, ws) -> Apart(Go.Two(h), Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Notes(own, es, s, at), vs, w, ws, u1)

def Words.law() -> Type:
  @+l: Nat -> @+two: Nat -> @+q: Ck.Rule -> @+s: S.Space -> @+more: Bool -> @+last: Bool -> @+z: S.Cpu -> @+z1: S.Cpu -> @+vs: Isy.Vs() -> @+ws: Isy.Vs() -> @+w: Mm.Buffers -> @+u1: Mm.Buffers ->
    Tr.From(two, vs, z) -> N.Turned(two, vs, w, ws, u1) -> S.Vars.cpu(ws, z1) -> Lss.Step.says(Tr.Act.turn{}, False{}, more, last, q, two, z, w, z1, u1) -> Blank(l, w) -> Guarded(l, s, q, vs, w, ws) -> Still(l, two, s, vs, w, ws, u1)

# Together
# --------

def joined(+own: Maybe<&2, S.Own>, +es: Isy.Es(), at: Ah.At, +l: Nat, +two: Nat, +q: Ck.Rule, +s: S.Space, +vs: Isy.Vs(), +w: Mm.Buffers, +ws: Isy.Vs(), +u: Mm.Buffers, ap: Apart(two, q, Notes(own, es, s, at), vs, w, ws, u), st: Still(l, two, s, vs, w, ws, u)) -> Isy.More.says(own, es, at, l, two, q, s, vs, w, ws, u) & Sy.Ends(l, w, u):
  match at ap st:
    case Ah.At{_, _, _, _, _, +ns, +ms} Tuple{fr, Tuple{fm, fk}} Tuple{Tuple{fi, Tuple{sa, Tuple{hi, co}}}, ed}:
      ((((fr, fi), ((fm, fk), (sa, hi))), co), ed)

# LEMMA
def stays(+q: L.Deed, guard: Guard.law(q, Cas.Site.stay{}), blank: Blank.law(q, Cas.Site.stay{}), free: Free.law(q, Cas.Site.stay{}), words: Words.law()) -> Isy.More.law(q):
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => +vm => +more => +s => +k => +at => +j => +z => +w => +t => +last => +pg => +d => +p => +n => +goes => +z1 => +u1 => +gs => +to => +lo => +pc => +mk => +si => +vs => +ws => +fr => +tu => +cy =>
    +g = {guard(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)(to)(lo)(pc)(mk)(si)(vs)(ws)(fr)(tu)(cy) : Guarded(L.Here.l(h), s, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), vs, w, ws)}
    joined(own, es, at, L.Here.l(h), Go.Two(h), Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), s, vs, w, ws, u1, free(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)(to)(lo)(pc)(mk)(si)(vs)(ws)(fr)(tu)(cy)(g), words(L.Here.l(h))(Go.Two(h))(Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p))(s)(goes)(last)(z)(z1)(vs)(ws)(w)(u1)(fr)(tu)(cy)(K.p2.snd(Tr.Step(Nx.T(), Go.Two(h), z, w, z1, u1, gs), Lss.Step.says(Nx.T(), False{}, goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Go.Two(h), z, w, z1, u1), mk))(blank(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)(to)(lo)(pc)(mk)(si)(vs)(ws)(fr)(tu)(cy))(g))

# LEMMA
def calls(+q: L.Deed, guard: Guard.law(q, Cas.Site.call{}), blank: Blank.law(q, Cas.Site.call{}), free: Free.law(q, Cas.Site.call{}), words: Words.law()) -> Hr.More.call.law(q):
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => +vm => +more => +s => +k => +at => +j => +z => +w => +t => +last => +pg => +d => +p => +n => +goes => +z1 => +u1 => +gs => +to => +lo => +pc => +mk => +si => +vs => +ws => +fr => +tu => +cy =>
    +g = {guard(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)(to)(lo)(pc)(mk)(si)(vs)(ws)(fr)(tu)(cy) : Guarded(L.Here.l(h), s, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), vs, w, ws)}
    joined(own, es, at, L.Here.l(h), Go.Two(h), Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), s, vs, w, ws, u1, free(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)(to)(lo)(pc)(mk)(si)(vs)(ws)(fr)(tu)(cy)(g), words(L.Here.l(h))(Go.Two(h))(Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p))(s)(goes)(last)(z)(z1)(vs)(ws)(w)(u1)(fr)(tu)(cy)(K.p2.snd(Tr.Step(Nx.T(), Go.Two(h), z, w, z1, u1, gs), Lss.Step.says(Nx.T(), False{}, goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Go.Two(h), z, w, z1, u1), mk))(blank(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)(to)(lo)(pc)(mk)(si)(vs)(ws)(fr)(tu)(cy))(g))
