# The way of a lane from a call, when it leaves the watched words
# ===============================================================
#
# LEMMA by.call: as `road` of ./lanes_road_law.bend, with the rule of ./lanes_kept_behind.bend, which allows no watched word, for a call that does not go to the collector. Made from that file.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../Model/shared/memory.bend as Mm
import ./lanes_ways.bend as Wy
import ./lane_named.bend as Nm
import ./lane_next.bend as Nx
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_kept_next.bend as Kn
import ./lanes_turns.bend as Tu
import ./lanes_there.bend as Te
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr
import ./lanes_quits.bend as Qt
import ./lanes_meets.bend as Mt
import ./lanes_road.bend as Rl
import ../../../../Compiler/Native/proofs/checked_more.bend as Cm
import ./lanes_says_rule.bend as Up
import ./lanes_road_sides.bend as Sd
import ./lanes_road_law.bend as Rw
import ./lanes_kept_behind.bend as Kb

# PREMISE: Done.law of ./lanes_road_law.bend with the rule of ./lanes_kept_behind.bend. Rt.done and Rt.output go to no collector, so they touch no watched word
def Done.behind.law() -> Type:
  @+n9: Nat -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+b: Fl.Val -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go ->
    @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> Nm.Fix.fine(x) -> Bl.Fix.lanes(x) -> Bl.Where.fine(p, zs) -> {Ss.Call.is_good(Ss.Call.done{b}) == True{} : Bool} -> {Sy.Shut(ps, Kb.Rule(n9, x, p)) == True{} : Bool} ->
      Tu.Given(g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh) -> Rl.End(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as)

# the registers are those of the space, whatever the engine answers
def roomy(+x: Ss.Fix, s: S.Space, +m: Bl.Words(), e: Hp.Eng, +oks: List<&2, Bool>, +c: Ss.Call, h: Kb.Roomy(x, Bl.Space.here(s, m, Tu.Eng.with(e, Nil{})), c)) -> Kb.Roomy(x, Bl.Space.here(s, m, Tu.Eng.with(e, oks)), c):
  match s e h:
    case S.Space{_, _, _, _, _, S.Lay{_, _}} Hp.Eng{_, _, _} h:
      h

def marked(+n9: Nat, x: Ss.Fix, p: Bl.Where) -> Tu.Marked(Kb.Rule(n9, x, p)):
  match x p:
    case Ss.Fix{_, _, _, _, _} Bl.Where{_, _, _, _, _, _}:
      {==}

def given.at(turns: Tu.Turns.law(), +n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +sh: {Sy.Shut(ps, Kb.Rule(n9, x, p)) == True{} : Bool}, +go: Ss.T(Rd.Call.goes(c)), +gd: {Ss.Call.is_good(c) == True{} : Bool}, +no: Kb.Roomy(x, Rw.Now(s, cs, e, Nil{}), c), +gi: Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh)) -> Rl.Road(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  (((w, (+bl, (_, (+wi, (+ti, (+al, ((+nm, +su), (+ph, (_, (_, (+kt, +ka))))))))))), (((_, +th), _), _)), _) = gi
  +m = S.Cells.mem(cs)
  +sum = Sd.Sum(p)
  +n2 = Nat.add(n9, sum)
  +ru = Kb.Rule(n2, x, p)
  +le = {K.le.right(n9, sum) : Gc.Le(sum, n2)}
  +ls = {Sd.less.behind(n9, n2, K.le.add(n9, sum), x, p, s, m, e, zs, le, ti) : Cm.More(ru, Kb.Rule(n9, x, p))}
  +mo = {Sd.more.behind(l, N.Prog.layout(g), n2, n2, K.le.refl(n2), x, p, cs, s, m, e, zs, le, wi, ti) : Cm.More(Kb.Rule(n2, x, Tu.Shown(p, cs)), ru)}
  +s2 = {Up.shut(ru, Kb.Rule(n9, x, p), ls, ps, sh) : {Sy.Shut(ps, ru) == True{} : Bool}}
  +ot = {Sd.others.behind(l, N.Prog.layout(g), Rw.layout.two(g, x, v, ph, fi), n2, x, p, cs, s, m, e, zs, le, wi, ti) : {Sy.Shut(N.Lane.others(l, N.Prog.layout(g), cs), ru) == True{} : Bool}}
  Rw.down(ru, Kb.Rule(n9, x, p), ls, ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), m, s, zs}, z, v, cs, as,
    Rw.turned(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, fi, la, wf, bl, wi, s2, gd, th, ti, al, nm,
      turns(ru)(ps)(g)(x)(l)(c)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(Rw.Steps(x))(as)(zh)(vh)(hh)(((fi, la), ((marked(n2, x, p), s2), ((wf, go), (gd, ot)))))(gi),
      +oks => Rw.goal.of(Kb.Rule(n2, x, Tu.Shown(p, cs)), ru, mo, x, p, cs, Rw.Now(s, cs, e, oks), zs, c, ws, o, Rw.Steps(x), Kb.next(n2, x, Tu.Shown(p, cs), Rw.Now(s, cs, e, oks), zs, c, ws, o, Rw.Steps(x), Rw.Steps(x), fi, la, Rw.fine.shown(p, cs, zs, wf), go, gd, Rw.tight.with(x, Tu.Shown(p, cs), s, m, e, oks, zs, la, kt), Rw.all.with(Tu.Shown(p, cs), s, m, e, oks, Ss.Call.trees(c), ws, ka), nm, su, {==}, K.le.refl(Rw.Steps(x)), roomy(x, s, m, e, oks, c, no)))))

def by.call(turns: Tu.Turns.law(), done: Done.behind.law(), +n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +sh: {Sy.Shut(ps, Kb.Rule(n9, x, p)) == True{} : Bool}, +gd: {Ss.Call.is_good(c) == True{} : Bool}, +no: Kb.Roomy(x, Rw.Now(s, cs, e, Nil{}), c), +gi: Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh)) -> Rl.Road(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match c no gd gi:
    case Ss.Call.done{+b} +no +gd +gi:
      Inr{Inr{done(n9)(ps)(g)(x)(l)(b)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(as)(zh)(vh)(hh)(fi)(la)(wf)(gd)(sh)(gi)}}
    case Ss.Call.block{+f, +w0, +b, +fs} +no +gd +gi:
      given.at(turns, n9, ps, g, x, l, Ss.Call.block{f, w0, b, fs}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, fi, la, wf, sh, {==}, gd, no, gi)
    case Ss.Call.eval{+b, +fs} +no +gd +gi:
      given.at(turns, n9, ps, g, x, l, Ss.Call.eval{b, fs}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, fi, la, wf, sh, {==}, gd, no, gi)
    case Ss.Call.apply{+t, +a, +b, +fs} +no +gd +gi:
      given.at(turns, n9, ps, g, x, l, Ss.Call.apply{t, a, b, fs}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, fi, la, wf, sh, {==}, gd, no, gi)
    case Ss.Call.call{+t, +q, +a, +b, +fs} +no +gd +gi:
      given.at(turns, n9, ps, g, x, l, Ss.Call.call{t, q, a, b, fs}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, fi, la, wf, sh, {==}, gd, no, gi)
