# Both frames of the first lane are in their places
# ==================================================
#
# The place of the walk (Where of ./lanes_near_walk.bend) says where the frames are (Banks of ./lanes_near_frames.bend). LEMMA placed: the variables Fp and Alt of the lane have such frames, in each case of Where. From the laws of the places:
#   Fm.Way.law     a turn of the run of its last call                  ./lanes_near_frames.bend
#   Past.law       behind this run
#   Deep.law       on a way whose last entry is not below its call
#   Gathers.law    in a collection before its call
# On the way to a call (Comes) it is proven here.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_inside_law.bend as I
import ./lanes_bulk.bend as Bk
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_before.bend as Bf
import ./lanes_meets.bend as Mt
import ./lanes_block.bend as Bl
import ./lanes_next_turn.bend as Nx
import ./lanes_kept_rule.bend as Kr
import ./lanes_host_starts.bend as Hs
import ./lanes_behind_ground.bend as Bg
import ./lanes_track.bend as Tr
import ./lanes_inside_step.bend as St
import ./lanes_near_frames.bend as Fm
import ./lanes_near_walk.bend as Wk
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ./lanes_inside_goes.bend as Go
import ../../../../Shared/proofs/num.bend as Num
import ./lanes_placed.bend as Pl
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ./lanes_hosted.bend as Ho

def Es() -> Data:
  List<&2, S.Entry>

def Vs() -> Data:
  List<&2, U32>

# What is said
# ------------

# the lane has the registers of a machine with such frames
def Seat(+top: Nat, +vs: Vs()) -> Data:
  Hp.Ex(S.Cpu, z => Gc.And(S.Vars.cpu(vs, z), Fm.Banks(top, z)))

# The laws
# --------

# OTHER (turns): the run of the last call d has its end, and the machine is at the return or at the depth 0
def Past.law() -> Type:
  @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+d: Mt.Pose -> @+cs: S.Cells -> @+zd: S.Cpu -> @+vd: Mm.Buffers -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hs: N.Halfs() -> {l == 0n : Nat} ->
    Mt.Here(g, x, l, d, zd, vd, cs) -> Ho.On(as, False{}, l, g, zd, vd, zh, vh, hs) -> Nx.Past(g, x, l, d, zh, vh) -> Fm.Banks(Pl.Top(g), zh)

# OTHER (the collector): as Stop.law of ./lanes_near_frames.bend, for the collection before a call
def Gathers.law() -> Type:
  @+g: N.Prog -> @+c: Ss.Call -> @+es: Es() -> @+k: Nt.Wd -> @+cs: S.Cells -> @+s: S.Space -> @+x0: S.Cpu -> @+x: S.Cpu -> @+u: Mm.Buffers -> @+m: Ah.Wds() -> @+ks: Ah.Spots() -> @+j: Nat -> @+z: S.Cpu -> @+w: Mm.Buffers -> @+last: Bool ->
    Ah.Before.call(g, c, es, k, cs, s, x0, x, u, m, ks) -> N.Collects.on(j, N.Prog.two(g), x, u, z, w, last) -> Fm.Banks(Pl.Top(g), z)

# OTHER (the entries): the lane is on the way from its call c, and its last entry is not below c
def Deep.law() -> Type:
  @+h: L.Here -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+cs: S.Cells -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+now: Ah.Now -> @+vs: Vs() -> @+v: Mm.Buffers -> {L.Here.l(h) == 0n : Nat} ->
    Ah.Start.is(St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, at) -> Ah.Goes.on(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, at, now, vs, v) -> Wk.Ready(now) -> Wk.Deep(own, c, es) -> Seat(Pl.Top(St.Prog(I.Tn(h))), vs)

# The variables of the lane
# -------------------------

def seat(+top: Nat, +vs: Vs(), +z: S.Cpu, +m: Ah.Machine(z, vs), +b: Fm.Banks(top, z)) -> Seat(top, vs):
  match m:
    case Tuple{+c, _}:
      (z, (c, b))

# On the way to a call
# --------------------

def loads(+j: Nat, +nn: Lr.Nums, +ms: Lw.Marks(), +tp: Nat, +two: Nat, +c: Ss.Call, +w: Nt.Wd, +x: S.Cpu, +v: Mm.Buffers, cs: S.Cells, +s: S.Space, h: N.Loads.at(j, nn, ms, tp, two, c, w, x, v, cs, s)) -> Fm.Banks(tp, x):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+pc, Tuple{_, Tuple{_, Tuple{Tuple{+e, _}, _}}}}}}}}}}:
      %Equal.sym(S.Cpu, x, S.Cpu{pc, U32.from_nat(N.Loads.frame(tp)), U32.from_nat(N.Loads.next(tp)), 1, 4294967295}, e) : Fm.Banks(tp, _)
      (1n, (False{}, ({==}, (Num.u32.from(N.Loads.frame(tp)), Num.u32.from(N.Loads.next(tp))))))

def way(j: Nat, +nn: Lr.Nums, +ms: Lw.Marks(), +tp: Nat, +two: Nat, +c: Ss.Call, +w: Nt.Wd, +x: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, h: N.Loads.way(j, nn, ms, tp, two, c, w, x, v, cs, s)) -> Fm.Banks(tp, x):
  match j:
    case 0n:
      Fm.call.at(nn, ms, tp, 0n, c, w, x, v, cs, s, h)
    case 1n+(+i):
      loads(1n+i, nn, ms, tp, two, c, w, x, v, cs, s, h)

def comes.on(g: N.Prog, +c: Ss.Call, +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +j: Nat, +x: S.Cpu, +u: Mm.Buffers, +vs: Vs(), +v: Mm.Buffers, h: Ah.Comes.on(g, c, k, cs, s, j, x, u, vs, v)) -> Seat(Pl.Top(g), vs):
  match g h:
    case N.Prog{_, +n, _, +top, +two, +ms} Tuple{Tuple{+m, _}, Tuple{_, +y}}:
      seat(top, vs, x, m, way(j, n, ms, top, two, c, k, x, u, cs, s, y))

def comes(+i: N.Far, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +vs: Vs(), +v: Mm.Buffers, h: Bf.Comes(i, g, l, own, c, es, cs, s, vs, v)) -> Seat(Pl.Top(g), Bk.Of.machine(vs)):
  match h:
    case Tuple{_, Tuple{+j, Tuple{+x, Tuple{+u, Tuple{+k, Tuple{Tuple{_, +y}, _}}}}}}:
      comes.on(g, c, k, cs, s, j, x, u, Bk.Of.machine(vs), v, y)

# In a collection
# ---------------

def gathers.on(rule: Gathers.law(), g: N.Prog, +c: Ss.Call, +es: Es(), +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +x0: S.Cpu, +x: S.Cpu, +u: Mm.Buffers, +m: Ah.Wds(), +ks: Ah.Spots(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +last: Bool, +vs: Vs(), +v: Mm.Buffers, +b: Ah.Before.call(g, c, es, k, cs, s, x0, x, u, m, ks), h: Ah.Gathers.on(g, cs, s, x, u, m, ks, j, z, w, last, vs, v)) -> Seat(Pl.Top(g), vs):
  match g b h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +b Tuple{+co, Tuple{Tuple{+ma, _}, _}}:
      seat(top, vs, z, ma, rule(N.Prog{bs, n, y, top, two, ms})(c)(es)(k)(cs)(s)(x0)(x)(u)(m)(ks)(j)(z)(w)(last)(b)(co))

def gathers(rule: Gathers.law(), +i: N.Far, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +vs: Vs(), +v: Mm.Buffers, h: Bf.Gathers(i, g, l, own, c, es, cs, s, vs, v)) -> Seat(Pl.Top(g), Bk.Of.machine(vs)):
  match h:
    case Tuple{_, Tuple{+x0, Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+k, Tuple{+last, Tuple{+xs, Tuple{Tuple{_, +b}, Tuple{+y, _}}}}}}}}}}}}}}:
      gathers.on(rule, g, c, es, k, cs, s, x0, x, u, m, ks, j, z, w, last, Bk.Of.machine(vs), v, b, y)

# On the way from a call
# ----------------------

def Laws() -> Type:
  Fm.Way.law() & Past.law() & Deep.law() & Gathers.law()

def there(rules: Laws(), +q0: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +zd: S.Cpu, +vd: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hs: N.Halfs(), +l0: {l == 0n : Nat}, +he: Mt.Here(g, x, l, d, zd, vd, cs), +on: Ho.On(as, False{}, l, g, zd, vd, zh, vh, hs), t: Nx.There(q0, last, g, x, l, d, cs, zh, vh)) -> Fm.Banks(Pl.Top(g), zh):
  match rules t:
    case Tuple{w, _} Inl{+y}:
      w(q0)(last)(g)(x)(l)(d)(cs)(zd)(vd)(as)(zh)(vh)(hs)(he)(on)(Inl{y})
    case Tuple{_, Tuple{p, _}} Inr{Inl{+y}}:
      p(g)(x)(l)(d)(cs)(zd)(vd)(as)(zh)(vh)(hs)(l0)(he)(on)(y)
    case Tuple{w, _} Inr{Inr{+y}}:
      w(q0)(last)(g)(x)(l)(d)(cs)(zd)(vd)(as)(zh)(vh)(hs)(he)(on)(Inr{y})

# the registers of the machine are those of the lane
def now.is(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +cs: S.Cells, +s: S.Space, at: Ah.At, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +vs: Vs(), +v: Mm.Buffers, h: Ah.Goes.on(g, l, own, es, cs, s, at, Ah.Now{j, z, w, t, last}, vs, v)) -> Ah.Machine(z, vs):
  match g at h:
    case N.Prog{_, _, _, _, _, _} Ah.At{_, _, _, _, _, _, _} Tuple{_, Tuple{Tuple{+m, _}, _}}:
      m

def behind(rules: Laws(), +h: L.Here, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +k: Nt.Wd, +at: Ah.At, now: Ah.Now, +vs: Vs(), +v: Mm.Buffers, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +l0: {L.Here.l(h) == 0n : Nat}, +go: Ah.Goes.on(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, at, now, vs, v), b: Wk.Behind(h, own, c, es, s, k, at, now, pg, d, p, n)) -> Seat(Pl.Top(St.Prog(I.Tn(h))), vs):
  match now go b:
    case Ah.Now{+j, +z, +w, +t, +last} +go Tuple{Tuple{_, Tuple{+hs, Tuple{_, Tuple{+zd, Tuple{+vd, Tuple{+q, Tuple{Tuple{+he, _}, +on}}}}}}}, +t0}:
      seat(Pl.Top(St.Prog(I.Tn(h))), vs, z, now.is(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, at, j, z, w, t, last, vs, v, go),
        there(rules, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), last, St.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), zd, vd, q, z, w, hs, l0, he, on, t0))

def site(rules: Laws(), +h: L.Here, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +k: Nt.Wd, +at: Ah.At, +now: Ah.Now, +vs: Vs(), +v: Mm.Buffers, +l0: {L.Here.l(h) == 0n : Nat}, +sr: Ah.Start.is(St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, at), +go: Ah.Goes.on(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, at, now, vs, v), +ct: Wk.Ready(now), y: Wk.Site(h, own, c, es, s, k, at, now)) -> Seat(Pl.Top(St.Prog(I.Tn(h))), vs):
  match rules y:
    case Tuple{_, Tuple{_, Tuple{d, _}}} Inl{+e}:
      d(h)(own)(c)(es)(cs)(s)(k)(at)(now)(vs)(v)(l0)(sr)(go)(ct)(e)
    case rules Inr{Tuple{+pg, Tuple{+d, Tuple{+p, Tuple{+n, +b}}}}}:
      behind(rules, h, own, c, es, cs, s, k, at, now, vs, v, pg, d, p, n, l0, go, b)

# Together
# --------

# LEMMA
def placed(rules: Laws(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +l0: {L.Here.l(h) == 0n : Nat}, w: Wk.Where(h, x, u, a, i, cs, xs, ys, own, c, es, s)) -> Seat(Pl.Top(St.Prog(I.Tn(h))), Bk.Of.machine(C.St.vs(x))):
  match rules w:
    case rules Inl{Tuple{+at, Tuple{+now, Tuple{+k, Tuple{Tuple{+sr, Tuple{+go, +ct}}, +y}}}}}:
      site(rules, h, own, c, es, cs, s, k, at, now, Bk.Of.machine(C.St.vs(x)), Bg.V0(h, x), l0, sr, go, ct, y)
    case _ Inr{Inl{+y}}:
      comes(i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x), y)
    case Tuple{_, Tuple{_, Tuple{_, gt}}} Inr{Inr{+y}}:
      gathers(gt, i, St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, cs, s, C.St.vs(x), Bg.V0(h, x), y)
