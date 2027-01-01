# The step of the lane that shows
# ===============================
#
# u: the buffers behind the pass without Show, w: those behind the pass with it. Both are the save of a pass that starts on the same buffers.
#
#   like     LEMMA: one pass writes only words of the zones
#   step     LEMMA: the step from u to w

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/state.bend as Ls
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_gives_step.bend as Gs
import ./lanes_joins_keeps.bend as Jk
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_more_keeps.bend as Mk
import ./lanes_more_runs.bend as Mr
import ./lanes_more_writes.bend as Mw
import ./lanes_more_zones.bend as Mz
import ./lanes_now.bend as N
import ./lanes_own_zones.bend as Oz
import ./lanes_rest.bend as Re
import ./lanes_rest_quiet.bend as Rq
import ./lanes_saved.bend as Sa
import ./lanes_saves_on.bend as So
import ./lanes_show_code.bend as Sc
import ./lanes_shows_ends.bend as Ed
import ./lanes_shows_late.bend as La
import ./lanes_shows_state.bend as Sm
import ./lanes_shows_tail.bend as Ta
import ./lanes_state.bend as S
import ./lanes_steps_known.bend as Kn
import ./lanes_topped.bend as Td2
import ./lanes_turn_keeps.bend as Tk

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Code() -> Sh.Code:
  G.Seq(Lc.After.code(), L.Save.code())

# Three lists
# -----------

def there.same(as: St.Stores(), cs: St.Stores(), +v: Bs(), h: Mr.Same(as, cs), t: St.There(as, v)) -> St.There(cs, v):
  match as cs h t:
    case Nil{} Nil{} _ _:
      Unit{}
    case Nil{} Con{St.Store{+c, +j, +y}, +cs} h _:
      Empty.absurd(St.There(Con{St.Store{c, j, y}, cs}, v), h)
    case Con{St.Store{_, _, _}, _} Nil{} h _:
      Empty.absurd(Unit, h)
    case Con{St.Store{+b, +i, _}, +rest} Con{St.Store{+c, +j, _}, +cs} Tuple{Tuple{+e, +f}, h} Tuple{+a, t}:
      ((%e : W.In(v, _, j); %f : W.In(v, b, _); a), there.same(rest, cs, v, h, t))

# the save of other variables and words has its places
def save.there(+two: Nat, +vs: Vs(), +m: Bs(), +v: Bs(), +sz: So.Sized(two, v)) -> St.There(So.Puts(two, vs, m), v):
  there.same(So.Puts(two, vs, v), So.Puts(two, vs, m), v, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))), So.there(two, vs, v, sz))

def All(+ss: St.Stores(), +gs: St.Stores(), +rs: St.Stores()) -> St.Stores():
  Kn.Over(ss, Kn.Over(gs, rs))

def all.after(+ss: St.Stores(), +gs: St.Stores(), +rs: St.Stores(), +v: Bs()) -> {St.After(ss, St.After(gs, St.After(rs, v))) == St.After(All(ss, gs, rs), v) : Bs()}:
  Equal.sym(Bs(), St.After(All(ss, gs, rs), v), St.After(ss, St.After(gs, St.After(rs, v))),
    Equal.trans(Bs(), St.After(All(ss, gs, rs), v), St.After(ss, St.After(Kn.Over(gs, rs), v)), St.After(ss, St.After(gs, St.After(rs, v))), Sm.after.over(ss, Kn.Over(gs, rs), v),
      Equal.cong(Bs(), Bs(), z => St.After(ss, z), St.After(Kn.Over(gs, rs), v), St.After(gs, St.After(rs, v)), Sm.after.over(gs, rs, v))))

# The two passes
# --------------

# ss, gs, rs: the save, the values of the jump and all before, of the pass without Show; ss2, rs2: of the pass with it
# LEMMA
def keeps(+l: Nat, +two: Nat, +zs: Zo.Zones(), +vs: Vs(), +v: Bs(), +bs: Bs(), +xs: Vs(), +u: Bs(), +ys: Vs(), +w: Bs(), +ss: St.Stores(), +ss2: St.Stores(), +gs: St.Stores(), +rs: St.Stores(), +rs2: St.Stores(), +o: Yes(Sa.Zones.on(zs, 0)),
  +t: Tk.Turn(Code(), Gr.U(l), vs, v, bs, xs, St.After(ss, St.After(gs, St.After(rs, v))), u, Ko.Start(l, two), Ko.Size(two)), +t2: Tk.Turn(Code(), Gr.U(l), vs, v, bs, ys, St.After(ss2, St.After(gs, St.After(rs2, v))), w, Ko.Start(l, two), Ko.Size(two)),
  +a1: St.There(ss, v), +a2: St.There(ss2, v), +a3: St.There(gs, v), +a4: St.There(rs, v), +a5: St.There(rs2, v), +i1: Mk.Ins(ss, zs, Ko.Start(l, two)), +i2: Mk.Ins(ss2, zs, Ko.Start(l, two)), +i3: Mk.Ins(gs, zs, Ko.Start(l, two)), +i4: Mk.Ins(rs, zs, Ko.Start(l, two)), +i5: Mk.Ins(rs2, zs, Ko.Start(l, two))) -> Sa.Keeps(zs, u, w):
  Mk.keeps(Code(), Code(), Gr.U(l), vs, v, bs, xs, u, ys, w, Ko.Start(l, two), Ko.Size(two), All(ss, gs, rs), All(ss2, gs, rs2), zs, o,
    (%all.after(ss, gs, rs, v) : Tk.Turn(Code(), Gr.U(l), vs, v, bs, xs, _, u, Ko.Start(l, two), Ko.Size(two)); t), (%all.after(ss2, gs, rs2, v) : Tk.Turn(Code(), Gr.U(l), vs, v, bs, ys, _, w, Ko.Start(l, two), Ko.Size(two)); t2),
    Sc.there.over(ss, Kn.Over(gs, rs), v, a1, Sc.there.over(gs, rs, v, a3, a4)), Sc.there.over(ss2, Kn.Over(gs, rs2), v, a2, Sc.there.over(gs, rs2, v, a3, a5)),
    Mk.over(ss, Kn.Over(gs, rs), zs, Ko.Start(l, two), i1, Mk.over(gs, rs, zs, Ko.Start(l, two), i3, i4)), Mk.over(ss2, Kn.Over(gs, rs2), zs, Ko.Start(l, two), i2, Mk.over(gs, rs2, zs, Ko.Start(l, two), i3, i5)))

def fine() -> Re.Links.fine(Mz.Links()):
  ((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))

# ts: what Top writes, hs: what Show writes
def kept(+g: N.Prog, +l: Nat, +cs: S.Cells, +t: U32, +i: Nat, +p: La.Two, +gv: Ta.Gave, +bb: Nat, +c: Nat, +x: Nat, +hs: St.Stores(), +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +xs: Vs(), +ys: Vs(), +ws2: Vs(), +u: Bs(), +w: Bs(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +sz: So.Sized(N.Prog.two(g), v),
  +t1: Tk.Turn(Code(), Gr.U(l), vs, v, bs, xs, So.Out(N.Prog.two(g), ws, Ed.Last(p, gv, t, i, v)), u, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g))), +t2: Tk.Turn(Code(), Gr.U(l), vs, v, bs, ys, So.Out(N.Prog.two(g), ws2, Mr.Last(gv, i, Td2.Cs(bb, c, x), hs, v)), w, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g))),
  +lo: Gc.Le(64n, i), +wi: Ta.Within(gv, i, Sl.Slice.links(N.Prog.two(g))), +tw: Mw.Two(t, bb), +a3: St.There(Ta.Gives(gv, Gr.U(i)), v), +a4: St.There(La.Puts(p, t), v), +a5: St.There(Td2.Cs(bb, c, x), v), +a6: St.There(hs, v),
  +ce: Tk.Cells.in([Ls.At(bb), Ls.At(Td2.Late(bb))], Re.Zones(g, l, cs, Nil{}, Mz.Links(), Nil{})), +ih: Mk.Ins(hs, Re.Zones(g, l, cs, Nil{}, Mz.Links(), Nil{}), Ko.Start(l, N.Prog.two(g)))) -> Sa.Keeps(Re.Zones(g, l, cs, Nil{}, Mz.Links(), Nil{}), u, w):
  +two = N.Prog.two(g)
  +zs = Re.Zones(g, l, cs, Nil{}, Mz.Links(), Nil{})
  +ts = Td2.Cs(bb, c, x)
  +gs = Ta.Gives(gv, Gr.U(i))
  +st = Ko.Start(l, two)
  +ss = So.Puts(two, ws, Ed.Last(p, gv, t, i, v))
  +ss2 = So.Puts(two, ws2, Mr.Last(gv, i, ts, hs, v))
  +lw = Jk.step(g, l, cs, Nil{}, Mz.Links(), Nil{})
  +z = {Oz.control(g, l, cs, Nil{}, Mz.Links(), Nil{}, Zo.Zone{True{}, 0, Nat.add(Oz.Start(g, l), 6n), Nat.sub(Sl.Slice.links(two), 6n)}, Inl{{==}}) : Oz.In(zs, Zo.Zone{True{}, 0, Nat.add(Oz.Start(g, l), 6n), Nat.sub(Sl.Slice.links(two), 6n)})}
  keeps(l, two, zs, vs, v, bs, xs, u, ys, w, ss, ss2, gs, La.Puts(p, t), Kn.Over(ts, hs), {==}, t1,
    (%Equal.sym(Bs(), St.After(Kn.Over(ts, hs), v), St.After(ts, St.After(hs, v)), Sm.after.over(ts, hs, v)) : Tk.Turn(Code(), Gr.U(l), vs, v, bs, ys, St.After(ss2, St.After(gs, _)), w, st, Ko.Size(two)); t2),
    save.there(two, ws, Ed.Last(p, gv, t, i, v), v, sz), save.there(two, ws2, Mr.Last(gv, i, ts, hs, v), v, sz), a3, a4, Sc.there.over(ts, hs, v, a5, a6),
    Mw.saves(l, two, zs, ws, Ed.Last(p, gv, t, i, v), hl, ro, lw), Mw.saves(l, two, zs, ws2, Mr.Last(gv, i, ts, hs, v), hl, ro, lw), Mw.gives(gv, l, two, zs, i, lo, wi, hl, ro, z), Mw.puts(p, t, bb, zs, st, tw, ce), Mk.over(ts, hs, zs, st, Mw.tops(bb, c, x, zs, st, ce), ih))

# LEMMA
def step(+g: N.Prog, +l: Nat, +cs: S.Cells, +cs2: S.Cells, +u: Bs(), +w: Bs(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +mu: Re.Memory.fits(u), +k: Sa.Keeps(Re.Zones(g, l, cs, Nil{}, Mz.Links(), Nil{}), u, w), c: Re.Cells.step(N.Prog.layout(g), l, Nil{}, Nil{}, cs, cs2), e: Re.Ends.right(l, g, cs2, w)) -> Re.Step(g, l, Nil{}, Mz.Links(), Nil{}, cs, cs2, u, w):
  ((hl, ro), (k, (c, ((Inl{{==}}, Unit{}), (fine(), (e, Gs.fits.at(u, w, Equal.sym(Maybe<&2, U32>, W.Size(u, 1), W.Size(w, 1), Rq.sizes(Re.Zones(g, l, cs, Nil{}, Mz.Links(), Nil{}), u, w, 1, k, {==})), mu)))))))
