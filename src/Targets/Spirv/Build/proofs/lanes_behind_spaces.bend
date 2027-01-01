# The cells at the next call of a jump
# ====================================
#
# The lane came from the call c to the call e, and has the space s2 there. LEMMA spaces: the cells are in order with that space, and the step from s to s2 is one that the state allows (Shift of ./lanes_joins_step.bend). The limit of the first lane, while there is no checkpoint, is a premise:
# it is Keeps.law of ./lanes_limit.bend.

import Base
import ./lanes_apart.bend as Ap
import ./lanes_block.bend as Bl
import ./lanes_behind_open.bend as Bo
import ./lanes_next_cells.bend as Ce
import ./lanes_inside_clause.bend as Cl
import ./lanes_call_now.bend as Cn
import ./lanes_next_done.bend as Dn
import ./lanes_due_places.bend as Dp
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_goes.bend as Go
import ./lanes_ground.bend as Gr
import ../../../../Shared/proofs/u32_group.bend as Gu
import ./lanes_holds.bend as H
import ./lanes_here_flat.bend as Hf
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_here_thin.bend as Ht
import ./lanes_jumps.bend as J
import ./lanes_next_joined.bend as Jo
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_lane_call.bend as Lc
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ./lanes_main.bend as M
import ./lanes_meets.bend as Me
import ./lanes_next_means.bend as Me2
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Mr
import ./lanes_meets.bend as Mt
import ./lanes_next_moved.bend as Mv
import ./lanes_now.bend as N
import ./lanes_next_call.bend as Nc
import ./lanes_next_watch.bend as Nh
import ./lanes_next_memory.bend as Nm
import ./lanes_next_notes.bend as No
import ./lanes_start_saved.bend as Ns
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ./lanes_next_watched.bend as Nw
import ./lanes_next_opens.bend as Nx
import ./lanes_next_on.bend as On
import ./lanes_own_view.bend as Oo
import ./lanes_next_over.bend as Ov
import ./lanes_pieces.bend as P
import ./lanes_place_state.bend as Ps
import ../../../../Shared/proofs/numop.bend as Q
import ./lanes_next_room.bend as Rm
import ./lanes_room.bend as Ro
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ./lanes_save_counts.bend as Sc
import ./lanes_sees.bend as Se
import ./lanes_behind_still.bend as Sl
import ./lanes_saves_on.bend as So
import ./lanes_next_space.bend as Sp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_next_start.bend as St
import ./lanes_stands_watch.bend as Sw
import ./lanes_steps.bend as T
import ./lanes_turns.bend as Tu
import ./lanes_next_view.bend as Vw
import ../../Machine/proofs/writes.bend as W
import ./lanes_watch.bend as Wa
import ./lanes_next_walk.bend as Wk
import ./lanes_walk_turn.bend as Wt
import ./lanes_next_way.bend as Wy
import ./lanes_behind_here.bend as Be
import ./lanes_behind_next.bend as Bn
import ./lanes_behind_saved.bend as Sv
import ./lanes_behind_jump.bend as Bj
import ./lanes_inside_ahead.bend as Ah
import ./lanes_joins_parked.bend as Jd
import ./lanes_here_state.bend as He
import ./lanes_room_rest.bend as Rr
import ./lanes_memory.bend as Em
import ./lanes_joins_step.bend as Js
import ./lanes_rest.bend as Re
import ./lanes_enter_step.bend as Es
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_memory.bend as Mk
import ./lanes_shows_cells.bend as Cs
import ./lanes_behind_now.bend as Bw

def Spots() -> Data:
  List<&2, Gc.Spot>

def Lanes() -> Data:
  List<&2, S.Lane>

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# The limit of the first lane
# ---------------------------

def Limit(+l: Nat, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +s: S.Space) -> Data:
  Ro.First.has(l, Em.First(q, ck, Go.Space.regs(s)))

def limit(l: Nat, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +s: S.Space, h: Limit(l, q, ck, s)) -> Gc.Alt({Nat.is_eq(0n, l) == False{} : Bool}, Em.First(q, ck, Go.Space.regs(s))):
  match l h:
    case 0n h:
      Inr{h}
    case 1n+_ _:
      Inl{{==}}

def regs(+y: Rt.Layout, +x: Ss.Fix, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +l: Nat, +r: Gc.Regs, s2: S.Space, b: Sp.Facts(y, x, l, s2), o: N.Regs.ends(Go.Space.regs(s2)), li: Limit(l, q, ck, s2)) -> Go.Regs.go(y, q, ck, l, r, Go.Space.regs(s2)):
  match s2 b o li:
    case S.Space{+a, +b0, +c, +d, +r2, S.Lay{+e, +f}} Tuple{_, Tuple{p, _}} o li:
      Inr{((p, o), limit(l, q, ck, S.Space{a, b0, c, d, r2, S.Lay{e, f}}, li))}

# The end of the first lane's place
# ---------------------------------

def sized(+ps: Spots(), +v: Mm.Buffers, +q: Nat, +lq: Dp.Small(q), +pg: Wa.Pages(v, q), h: Ap.Within(ps, 0n, Dp.Total(q))) -> Hp.Ex(U32, n => Gc.And({W.Size(v, 1) == Some{n} : Mu()}, Ap.Within(ps, 0n, U32.to_nat(U32.shrn(n, 1n))))):
  (U32.mul(U32.from_nat(q), 16384), (pg, (%Equal.sym(Nat, U32.to_nat(U32.shrn(U32.mul(U32.from_nat(q), 16384), 1n)), Mn.W(q), Mk.half.size(q, lq)) : Ap.Within(ps, 0n, _); (%Equal.sym(Nat, Mn.W(q), Dp.Total(q), Dp.total(q)) : Ap.Within(ps, 0n, _); h))))

def right(l: Nat, +g: N.Prog, +m: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +v: Mm.Buffers, +w: Mm.Buffers, +q: Nat, +lq: Dp.Small(q), +pg: Wa.Pages(v, q), +pw: Wa.Pages(w, q), +of: Ap.Of(ss, l, s), +k: Tu.Space.like(s, s2), +e: Ce.Ends(s, s2, Nm.T(q)), +re: N.Cells.real(N.Prog.layout(g), v, S.Cells{m, shown, notes, ss})) -> Re.Ends.right(l, g, S.Cells{m2, shown, notes, P.Lanes.put(ss, l, s2)}, w):
  match l of:
    case 0n +of:
      +y = N.Prog.layout(g)
      +pp = {Ce.parts(y, shown, notes, ss, 0n, s, Nm.T(q), of, Ce.real(y, v, m, shown, notes, ss, q, lq, pg, re)) : Gc.And(Ap.Within(Ap.app(shown, notes), 2n, Nm.T(q)), Ap.Within(S.Space.spans(y, s), 2n, Nm.T(q)))}
      sized(Re.Own.spans(P.Lanes.put(ss, 0n, s2), 0n, y), w, q, lq, pw, (%Equal.sym(H.Spots(), Re.Own.spans(P.Lanes.put(ss, 0n, s2), 0n, y), Ap.app(S.Space.spans(y, s2), Nil{}), Es.own(P.Lanes.put(ss, 0n, s2), y, 0n, s2, Cs.put.of(ss, 0n, s2))) : Ap.Within(_, 0n, Dp.Total(q));
        Nm.low(Ap.app(S.Space.spans(y, s2), Nil{}), Nm.T(q), Ce.joint(S.Space.spans(y, s2), Nil{}, 2n, Nm.T(q), Ce.within(y, s, s2, Nm.T(q), k, e, Bn.snd(Ap.Within(Ap.app(shown, notes), 2n, Nm.T(q)), Ap.Within(S.Space.spans(y, s), 2n, Nm.T(q)), pp)), Unit{}))))
    case 1n+_ _:
      Unit{}

# Together
# --------

def Known(+y: Rt.Layout, +x: Ss.Fix, +l: Nat, +s: S.Space, +s2: S.Space, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Sp.Facts(y, x, l, s), Sp.Facts(y, x, l, s2)), Gc.And(Tu.Space.like(s, s2), Hp.Ex(Nat, q => Rm.Paged(l, s2, u, q))))

def known.of(+y: Rt.Layout, +top: Nat, +two: Nat, +x: Ss.Fix, +l: Nat, +a: Me.Pose, +b: Me.Pose, +c: Ss.Call, +e: Ss.Call, +s: S.Space, +s2: S.Space, +v: Mm.Buffers, +u: Mm.Buffers, h: Ov.Known(y, top, two, x, l, c, s, v), g: Gc.And(Wy.Liked(a, b), Ov.Known(y, top, two, x, l, e, s2, u)), li: Wy.Liked(a, b) -> Tu.Space.like(s, s2)) -> Known(y, x, l, s, s2, u):
  match h g:
    case Tuple{_, Tuple{+fa, _}} Tuple{k, Tuple{_, Tuple{+fb, Tuple{_, +pg}}}}:
      ((fa, fb), (li(k), pg))

def known(+n1: Nat, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +x: Ss.Fix, +l: Nat, +c: Ss.Call, +k: Nt.Wd, +m: H.Mem(), +s: S.Space, +t0: Gc.Tree, +z: S.Cpu, +b: Mm.Buffers, +ks: H.Spots(), +ns: H.Spots(), +zz: Lanes(), +e: Ss.Call, +w1: Nt.Wd, +m0: H.Mem(), +s2: S.Space, +zs: Gc.Tree, +z1: S.Cpu, +u1: Mm.Buffers, +hs: N.Halfs(),
  ha: Me.Here(N.Prog{ps, n, y, top, two, ms}, x, l, Me.Pose{c, k, m, s, t0}, z, b, S.Cells{m, ks, ns, zz}), h: Me.Next(1n+n1, N.Prog{ps, n, y, top, two, ms}, x, l, Me.Pose{c, k, m, s, t0}, S.Cells{m, ks, ns, zz}, Me.Pose{e, w1, m0, s2, zs}, z1, u1, hs)) -> Known(y, x, l, s, s2, u1):
  known.of(y, top, two, x, l, Me.Pose{c, k, m, s, t0}, Me.Pose{e, w1, m0, s2, zs}, c, e, s, s2, b, u1, Ov.known(ps, n, y, top, two, ms, x, l, c, k, m, s, t0, z, b, ks, ns, zz, ha), Ov.behind(ps, n, y, top, two, ms, x, l, n1, Me.Pose{c, k, m, s, t0}, m, ks, ns, zz, e, w1, m0, s2, zs, z1, u1, hs, h), a => a)

def first(-A: Data, -B: Data, h: Gc.And(A, B)) -> A:
  (a, _) = h
  a

def second(-A: Data, -B: Data, h: Gc.And(A, B)) -> B:
  (_, b) = h
  b

def fit(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +s2: S.Space, f: S.Cells.fine(y, S.Cells{m, shown, notes, P.Lanes.put(ss, l, s2)})) -> S.Space.fit(y, s2):
  Rr.space.fit(y, m, shown, notes, P.Lanes.put(ss, l, s2), l, s2, Cs.put.of(ss, l, s2), f)

def ends(+y: Rt.Layout, s: S.Space, f: S.Space.fit(y, s)) -> N.Regs.ends(Go.Space.regs(s)):
  match s f:
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, S.Lay{_, _}} Tuple{_, Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, t}}}}}}:
      t
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, S.Lay{_, _}} Tuple{_, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, t}}}}}}}}}:
      t

# LEMMA. bs, w: buffers as long as the memory before the jump, and behind it
def spaces(+g: N.Prog, +x: Ss.Fix, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +l: Nat, +s: S.Space, +s2: S.Space, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +bs: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +qq: Nat, kn: Known(N.Prog.layout(g), x, l, s, s2, u), sd: Gc.And(Gc.And(S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), N.Cells.real(N.Prog.layout(g), bs, S.Cells{m, shown, notes, ss})), Gc.And(Gc.And(Gc.Le(S.Watch.words(), Rt.Layout.start(N.Prog.layout(g))), Gc.And(Ap.Of(ss, l, s), N.Spaces.order(ss, N.Prog.layout(g)))), Gc.And(Dp.Small(qq), Wa.Pages(bs, qq)))),
  +pu: Ro.First.has(l, Wa.Pages(u, qq)), +pw: Wa.Pages(w, qq), la: Sp.Later(l, s, s2), li: Limit(l, q, ck, s2)) ->
  Gc.And(Ap.Of(ss, l, s), Gc.And(Js.Shift(g, q, l, ck, s, s2), Gc.And(S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, P.Lanes.put(ss, l, s2)}), Re.Ends.right(l, g, S.Cells{m, shown, notes, P.Lanes.put(ss, l, s2)}, w)))):
  match kn sd:
    case Tuple{Tuple{+fa, +fb}, Tuple{+k, +pg}} Tuple{Tuple{+fi, +re}, Tuple{Tuple{+ws, Tuple{+of, +od}}, Tuple{+sq, +pb}}}:
      +y = N.Prog.layout(g)
      +f2 = {Sp.fine(y, x, m, m, shown, notes, ss, l, s, s2, ws, of, k, fa, fb, od, la, fi) : S.Cells.fine(y, S.Cells{m, shown, notes, P.Lanes.put(ss, l, s2)})}
      (of, ((Sp.same(s, s2, k), (regs(y, x, q, ck, l, Go.Space.regs(s), s2, fb, ends(y, s2, fit(y, m, shown, notes, ss, l, s2, f2)), li), Sp.ended(l, y, x, s, s2, fa, fb))),
        (f2, right(l, g, m, m, shown, notes, ss, s, s2, bs, w, qq, sq, pb, pw, of, k, second(Vw.Ends(l, N.Space.last(s), N.Space.last(s2), qq), Ce.Ends(s, s2, Nm.T(qq)), Ov.ends(l, y, x, s, s2, u, qq, Dp.small.fits(qq, sq), pu, fa, fb, pg)), re))))
