# The link base or many is the only word that is new
# ==================================================
#
# From the two runs of ./lanes_wants_pair.bend.
#
#   before   LEMMA: the buffers when the link is written, and those before (Ws of ./lanes_links_same.bend)
#   saved    LEMMA: what the lane saves with the link, and what it saves without

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_rest.bend as Re
import ./lanes_saved.bend as Sa
import ./lanes_links_slice.bend as Is
import ../../Machine/proofs/turn_touches.bend as Tc
import ./lanes_links_lens.bend as Le
import ./lanes_links_same.bend as Sm
import ./lanes_links_sims.bend as Si
import ./lanes_own_zones.bend as Oz
import ./lanes_joins_keeps.bend as Jk
import ./lanes_known_on.bend as Ko
import ./lanes_on_view.bend as V
import ./lanes_saves_on.bend as So
import ./lanes_jumps.bend as J
import ./lanes_turn_keeps.bend as Tk
import ./lanes_two_runs.bend as Tr
import ./lanes_shows_word.bend as Wd
import ./lanes_shows_asked.bend as Ak
import ./lanes_wants_pair.bend as Pi
import ./lanes_links_sims.bend as Ls
import ./lanes_wants_word.bend as Wn

def Num(li: Bool) -> Nat:
  match li:
    case True{}:
      55n
    case False{}:
      54n

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def tells(li: Bool) -> Ls.Tells(Num(li)):
  match li:
    case True{}:
      Inr{{==}}
    case False{}:
      Inl{{==}}

def num.is(li: Bool) -> {Gr.U(Num(li)) == Is.Li(li) : U32}:
  match li:
    case True{}:
      {==}
    case False{}:
      {==}

def nat.is(li: Bool) -> {U32.to_nat(Is.Li(li)) == Num(li) : Nat}:
  match li:
    case True{}:
      {==}
    case False{}:
      {==}

# The word is in the zones
# ------------------------

def here(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g))) -> Oz.Yes(Tc.Writes(Is.Zones(g, l, cs, li), 0, U32.add(Ko.Start(l, N.Prog.two(g)), Wd.Spot(N.Prog.two(g), Num(li))))):
  +two = N.Prog.two(g)
  +n = Num(li)
  Jk.link(l, two, Is.Zones(g, l, cs, li), Gr.U(n), n, {==}, Ls.low(n, tells(li)), hl, ro,
    Oz.links(g, l, cs, Nil{}, [Is.Li(li)], Nil{}, Sa.One.word(Nat.add(Nat.add(Oz.Start(g, l), Sl.Slice.links(two)), n)), Oz.ls.in([Is.Li(li)], Oz.Start(g, l), two, Is.Li(li), n, nat.is(li), Inl{{==}})))

def keeps(+c: Sh.Code, +d: Sh.Code, +g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +u: Bs(), +ds: Bs(), +ys: Vs(), +es: Bs(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +sz: So.Sized(N.Prog.two(g), u),
  +a: Tk.Turn(c, Gr.U(l), vs, v, bs, ws, u, ds, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g))), +b: Tk.Turn(d, Gr.U(l), vs, v, bs, ys, Wd.Told(N.Prog.two(g), Num(li), 0, u), es, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g)))) -> Sa.Keeps(Is.Zones(g, l, cs, li), ds, es):
  +two = N.Prog.two(g)
  Tr.keeps(c, d, Gr.U(l), Is.Zones(g, l, cs, li), vs, v, bs, ws, u, ds, ys, es, Ko.Start(l, two), Ko.Size(two), Wd.Spot(two, Num(li)), 1, Oz.on(g, l, cs, Nil{}, [Is.Li(li)], Nil{}), here(g, l, cs, li, hl, ro), Wn.at.link(two, u, Num(li), sz, tells(li)), a, b)

def ws.of(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +v: Bs(), +bs: Bs(), +ds: Bs(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +sz: So.Sized(N.Prog.two(g), v), +mf: Re.Memory.fits(bs), +kp: Sa.Keeps(Is.Zones(g, l, cs, li), bs, ds),
  +a: S.View.of(bs, l, N.Prog.two(g), v), +b: S.View.of(ds, l, N.Prog.two(g), Wd.Told(N.Prog.two(g), Num(li), 0, v))) -> Sm.Ws(g, l, cs, li, bs, ds):
  (+f32, _) = sm
  +two = N.Prog.two(g)
  (((hl, ro), (kp, (mf, Unit{}))), Si.moved(two, l, Num(li), 1, v, bs, ds, tells(li), Wn.at.link(two, v, Num(li), sz, tells(li)), f32, a, b))

# The two times
# -------------

def still(+n: U32, +vs: Vs(), +v: Bs(), +bs: Bs(), +start: U32, +size: Nat, +se: V.Sees(vs, v, bs, start, size)) -> Tk.Turn(Ma.End(), n, vs, v, bs, vs, v, bs, start, size):
  ({==}, (se, ({==}, {==})))

# LEMMA
def before(+d: Sh.Code, +g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +us: Bs(), +y: Bs(), +xs: Vs(), +zs: Vs(), +ds: Bs(), +es: Bs(), +fs: Bs(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +sz: So.Sized(N.Prog.two(g), v), +mf: Re.Memory.fits(bs),
  +se: V.Sees(vs, v, bs, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g))), h: Pi.Double(d, l, N.Prog.two(g), Num(li), vs, v, bs, ws, us, y, xs, zs, ds, es, fs)) -> Sm.Ws(g, l, cs, li, bs, ds):
  match h:
    case Tuple{Tuple{_, +td}, Tuple{_, Tuple{_, Tuple{_, Tuple{+w1, +w2}}}}}:
      +two = N.Prog.two(g)
      ws.of(g, l, cs, li, v, bs, ds, hl, ro, sm, sz, mf, keeps(Ma.End(), d, g, l, cs, li, vs, v, bs, vs, v, bs, vs, ds, hl, ro, sz, still(Gr.U(l), vs, v, bs, Ko.Start(l, two), Ko.Size(two), se), td), w1, w2)

# LEMMA
def saved(+d: Sh.Code, +g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +us: Bs(), +y: Bs(), +xs: Vs(), +zs: Vs(), +ds: Bs(), +es: Bs(), +fs: Bs(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +mf: Re.Memory.fits(us),
  h: Pi.Double(d, l, N.Prog.two(g), Num(li), vs, v, bs, ws, us, y, xs, zs, ds, es, fs)) -> Sm.Ws(g, l, cs, li, us, fs):
  match h:
    case Tuple{Tuple{+sy, _}, Tuple{_, Tuple{Tuple{+t1, +t2}, Tuple{Tuple{+v1, +v2}, _}}}}:
      ws.of(g, l, cs, li, y, us, fs, hl, ro, sm, sy, mf, keeps(G.Seq(Lc.Quiet.code(), L.Save.code()), G.Seq(G.Seq(d, Lc.Quiet.code()), L.Save.code()), g, l, cs, li, vs, v, bs, xs, y, us, zs, fs, hl, ro, sy, t1, t2), v1, v2)
