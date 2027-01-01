# The first lane in a dispatch, from Boots to its first turn
# ==========================================================
#
# The parts of ./lanes_boots_run.bend, ./lanes_boots_opens.bend, ./lanes_boots_start.bend, ./lanes_boots_near.bend and ./lanes_boots_at.bend in one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32.bend as U3
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/first_start.bend as Fs
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/decides.bend as Dc
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/boots_given.bend as Bg
import ../../Machine/proofs/boots_hears.bend as Bh
import ../../Machine/proofs/owner_start_text.bend as Yo
import ../../Machine/proofs/idle_loop.bend as Il
import ../../Machine/proofs/idle_end.bend as Ie
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_links.bend as Ln
import ./lanes_idle_run.bend as Ru
import ./lanes_boots_words.bend as Bw
import ./lanes_boots_decide.bend as De
import ./lanes_boots_begin.bend as Bg2
import ./lanes_boots_pass.bend as Bp
import ./lanes_boots_start.bend as Bs
import ./lanes_boots_given.bend as Gi
import ./lanes_idle_after.bend as Af
import ./lanes_boots_opens.bend as Op
import ./lanes_boots_near.bend as Ne
import ./lanes_idle_slice.bend as Ls
import ./lanes_idle_whole.bend as Wh
import ./lanes_idle_prelude.bend as Pe
import ./lanes_idle_lane.bend as Ll
import ../../Machine/proofs/width_text.bend as Wt
import ./lanes_idle_words.bend as Wd
import ./lanes_boots_at.bend as Vt
import ./lanes_idle_law.bend as Iw
import ./lanes_idle_ready.bend as Rd
import ../../Shader/proofs/code.bend as Co
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_boots_loop.bend as Bl
import ./lanes_boots_seen.bend as Sn
import ./lanes_first_watches.bend as Fw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/rooms.bend as Ro
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/back_flat.bend as Bf
import ./lanes_boots.bend as B
import ./lanes_boards.bend as Bo
import ./lanes_idle_board.bend as Rb
import ./lanes_boots_act.bend as Act
import ../../Model/proofs/up.bend as Up
import ../../Link/proofs/boot.bend as Lb
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/order.bend as Oo
import ../../../../Shared/proofs/order_inc.bend as Oi
import ./lanes_boots_run.bend as Br
import ./lanes_idle_clock.bend as Ck
import ./lanes_first.bend as Fi
import ./lanes_first_turn.bend as Ft
import ./lanes_epoch.bend as Le
import ./lanes_idle_apart.bend as Ap
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/spares.bend as Sp
import ./lanes_boots_opened.bend as Ot
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/control_sites.bend as Cs

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def RS(+two: Nat) -> A.Areas():
  Y.Areas(two)

# After the start
# ---------------

# a word of control, in the two views
def ctl(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +vw: S.View.of(bs, 0n, two, v), +uw: S.View.of(ds, 0n, two, u), +j: Nat, +le: Gc.Le(1n+j, Sl.Slice.size(two)), +n: Ne.Still(two, j), +h: Ne.Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> {Me.Read(v, 0, Gr.U(j)) == Me.Read(u, 0, Gr.U(j)) : Maybe<&2, U32>}:
  +z = Sl.Slice.size(two)
  +lt = K.le.lt(j, z, le)
  +fj = Ne.fits.at(two, j, Ne.sees.fits(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h), K.le.trans(j, 1n+j, z, K.le.succ(j, j, K.le.refl(j)), le))
  Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(j)), Me.Read(bs, 0, Gr.U(j)), Me.Read(u, 0, Gr.U(j)), Ft.inside(v, bs, z, j, lt, vw), Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, Gr.U(j)), Me.Read(ds, 0, Gr.U(j)), Me.Read(u, 0, Gr.U(j)), Ne.word(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, j, fj, h, n), Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(j)), Me.Read(ds, 0, Gr.U(j)), Ft.inside(u, ds, z, j, lt, uw))))

def lnk(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +vw: S.View.of(bs, 0n, two, v), +uw: S.View.of(ds, 0n, two, u), +i: Nat, +x: U32, +hi: Gc.Le(1n+i, 128n), +n: Ne.Still(two, Nat.add(Sl.Slice.links(two), i)), +h: Ne.Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds), l: S.Link.is(v, two, Gr.U(i), x)) -> S.Link.is(u, two, Gr.U(i), x):
  Ne.control.link(two, u, i, x, (%ctl(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, Nat.add(Sl.Slice.links(two), i), Sl.link.word(two, i, hi), n, h) : {_ == Some{x} : Maybe<&2, U32>}; Ne.link.control(two, v, i, x, l)))

def low(+two: Nat, +j: Nat, +h: Gc.Le(1n+j, 128n), +a: {Nat.is_eq(j, 34n) == False{} : Bool}, +c: {Nat.is_eq(j, 38n) == False{} : Bool}) -> Ne.Still(two, j):
  Ne.still.low(two, j, Ne.low.le(two, 1n+j, h), a, c)

def low.in(+two: Nat, +j: Nat, +h: Gc.Le(1n+j, 128n)) -> Gc.Le(1n+j, Sl.Slice.size(two)):
  K.le.trans(1n+j, Sl.Slice.links(two), Sl.Slice.size(two), Ne.low.le(two, 1n+j, h), Ne.links.start(two))

# the first word of the watched frames
def count.first(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +a: {Mm.Buffers.at(v, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>}, +c: {Mm.Buffers.at(u, 1) == Mm.Buffers.at(ds, 1) : Maybe<&2, Mm.Buffer>}, +h: Ne.Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds), +c1: {Me.Read(v, 1, 128) == Some{0} : Maybe<&2, U32>}, t: Ne.Way(q, cs, ds, v)) -> {Me.Read(u, 1, 128) == Some{0} : Maybe<&2, U32>}:
  match t:
    case Inl{+y}:
      %Ne.far.view(v, u, bs, ds, 1, 128, a, c, Ne.other(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, 1, 128, {==}, Inl{y}, h)) : {_ == Some{0} : Maybe<&2, U32>}
      c1
    case Inr{Tuple{_, Tuple{_, Tuple{+d1, _}}}}:
      Ne.of.u(u, ds, 128, 0, c, d1)

def count.of(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +vw: S.View.of(bs, 0n, two, v), +uw: S.View.of(ds, 0n, two, u), +h: Ne.Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds), +t: Ne.Way(q, cs, ds, v), sv: Ne.Shared(v, bs), su: Ne.Shared(u, ds), cz: B.Count.zero(v)) -> B.Count.zero(u):
  match sv su cz:
    case _ _ Inl{+y}:
      Inl{(%ctl(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 40n, low.in(two, 40n, {==}), low(two, 40n, {==}, {==}, {==}), h) : {_ == Some{0} : Maybe<&2, U32>}; y)}
    case Tuple{+a1, Tuple{+a2, _}} Tuple{+c1, Tuple{+c2, _}} Inr{Tuple{+y, Tuple{+y1, Tuple{+x, +y2}}}}:
      Inr{((%ctl(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 54n, low.in(two, 54n, {==}), low(two, 54n, {==}, {==}, {==}), h) : {_ == Some{8192} : Maybe<&2, U32>}; y),
        (count.first(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, a1, c1, h, y1, t), (x, (%Ne.far.view(v, u, bs, ds, 2, 0, a2, c2, Ne.other(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, 2, 0, {==}, Inr{Inr{Inr{({==}, {==})}}}, h)) : {_ == Some{x} : Maybe<&2, U32>}; y2))))}

def kept.of(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +keep: Bool, +vw: S.View.of(bs, 0n, two, v), +uw: S.View.of(ds, 0n, two, u), +h: Ne.Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds), ke: B.Kept(keep, v)) -> B.Kept(keep, u):
  match ke:
    case Inl{+y}:
      Inl{y}
    case Inr{+y}:
      Inr{(%ctl(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 5n, low.in(two, 5n, {==}), low(two, 5n, {==}, {==}, {==}), h) : {_ == Some{0} : Maybe<&2, U32>}; y)}

# the words of the lane that it changed by itself
def Heard(+two: Nat, +u: Mm.Buffers) -> Data:
  K.P2(S.Link.is(u, two, G.At.asks(), 0), Sigma<&2, &2, U32, s2 => K.P2(S.Link.is(u, two, G.At.short(), s2), {U32.is_eq(s2, 2) == False{} : Bool})>)

def in.u(+two: Nat, +u: Mm.Buffers, +ds: Mm.Buffers, +i: Nat, +x: U32, +hi: Gc.Le(1n+i, 128n), +uw: S.View.of(ds, 0n, two, u), h: S.Link.is(ds, two, Gr.U(i), x)) -> S.Link.is(u, two, Gr.U(i), x):
  Ne.control.link(two, u, i, x, Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(Nat.add(Sl.Slice.links(two), i))), Me.Read(ds, 0, Gr.U(Nat.add(Sl.Slice.links(two), i))), Some{x}, Ft.inside(u, ds, Sl.Slice.size(two), Nat.add(Sl.Slice.links(two), i), K.le.lt(Nat.add(Sl.Slice.links(two), i), Sl.Slice.size(two), Sl.link.word(two, i, hi)), uw), Ne.link.control(two, ds, i, x, h)))

def heard(+two: Nat, +q: Bool, +u: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +uw: S.View.of(ds, 0n, two, u), h: K.P2(Bs.Watched(q, cs, ds), Bs.Said(two, cs, ds))) -> Heard(two, u):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+y, Tuple{+s2, Tuple{+z, +o}}}}}}}:
      (in.u(two, u, ds, 123n, 0, {==}, uw, y), (s2, (in.u(two, u, ds, 89n, s2, {==}, uw, z), o)))

# The slices of the others
# ------------------------

def slice.words(n: Nat, +two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +q1: Nat, +hq: Gc.Le(2n+q1, 64n), +hn: Gc.Le(n, Sl.Slice.size(two)), +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}, +h: Ne.Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> Af.Words.kept(n, Nat.mul(1n+q1, Sl.Slice.size(two)), bs, ds):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +z = Sl.Slice.size(two)
      +j = Nat.add(Nat.mul(1n+q1, z), p)
      +in = Ls.inside(1n+q1, two, p, hq, hn)
      +fj = Nu.fits.more(Nm.n30(), 2n, j, Nu.fits.le(Nm.n30(), j, Nat.mul(64n, z), K.le.trans(j, 1n+j, Nat.mul(64n, z), K.le.succ(j, j, K.le.refl(j)), in), f30))
      +up = K.le.trans(z, Nat.mul(1n+q1, z), j, K.le.add(z, Nat.mul(q1, z)), K.le.add(Nat.mul(1n+q1, z), p))
      (Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, Gr.U(j)), Me.Read(ds, 0, Gr.U(j)), Ne.word(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, j, fj, h, Ne.still.far(two, j, up))), slice.words(p, two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, q1, hq, K.le.trans(p, 1n+p, z, K.le.succ(p, p, K.le.refl(p)), hn), f30, h))

def slices(k: Nat, +two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +hk: Gc.Le(k, 64n), +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}, +h: Ne.Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> Af.Slices.kept(k, 0n, two, bs, ds):
  match k:
    case 0n:
      Unit{}
    case 1n:
      (Inl{{==}}, Unit{})
    case 2n++q1:
      (Inr{slice.words(Sl.Slice.size(two), two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, q1, hk, K.le.refl(Sl.Slice.size(two)), f30, h)}, slices(1n+q1, two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, K.le.trans(1n+q1, 2n+q1, 64n, K.le.succ(q1, q1, K.le.refl(q1)), hk), f30, h))

# From Boots to the first turn
# ----------------------------

# what the last code of the shader reads
def Lane.vars(+vs: Vs(), +n: Nat, +b: Bool, +tn: U32) -> Data:
  K.P2(S.Vars.has(vs, G.Vars(), Gr.U(Wt.Wide(n))), K.P2(S.Vars.has(vs, G.Bank(), Me.Bit(b)), S.Vars.has(vs, G.Turns(), tn)))

def Sizes(+bs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  K.P2({W.Size(ds, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, K.P2({W.Size(ds, 1) == W.Size(bs, 1) : Maybe<&2, U32>}, K.P2({W.Size(ds, 2) == W.Size(bs, 2) : Maybe<&2, U32>}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>})))

# WHERE THE FIRST TURN BEGINS. v, u: what the first lane sees before the dispatch and here. p: how many passes are left
def Opened(+two: Nat, +b: Bool, +e: U32, +n: Nat, +size: U32, +kk: Nat, +w: Nat, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +keep: Bool, +v: Mm.Buffers, +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, Bool, q => Sigma<&2, &2, U32, tn => Sigma<&2, &2, Vs(), xs => Sigma<&2, &2, Vs(), more => Sigma<&2, &2, Mm.Buffers, u => Sigma<&2, &2, Mm.Buffers, ds => Sigma<&2, &2, Nat, p =>
    K.P2({M.Run(M.Disp{n, size, kk}, 0n, bs) == Bs.Finish(p, Bl.All(xs, more), ds) : Mst()}, K.P2(K.P2(Gc.Le(Bl.Need(two, De.Md(q), tn), p), K.P2({1n+p == kk : Nat}, S.Control.is(bs, 2, tn))), K.P2(Bl.At(two, tn, De.Md(q), xs, more, S.Cpu{pc, kp, ax, sp, ac}, u, ds, keep),
      K.P2(B.Near(keep, two, v, u), K.P2(Ne.Links(two, v, u), K.P2(Af.Slices.kept(64n, 0n, two, bs, ds), K.P2(Lane.vars(Bl.All(xs, more), n, b, tn), K.P2(Heard(two, u), K.P2(Sizes(bs, ds), K.P2(K.P2(L.Room(Bl.All(xs, more)), Br.Long(n, size, Bl.All(xs, more))), K.P2(K.P2({Me.Read(bs, 0, 2) == Me.Read(ds, 0, 2) : Maybe<&2, U32>}, Ot.Past(Ot.Zs(two, bs, b, w), n, size, kk, bs, p, Bl.All(xs, more), ds)), Gc.Alt(S.Control.is(u, G.Reg.start(), 0), Sn.Seen(two, Bl.All(xs, more), u, ds)))))))))))))>>>>>>>

def need.way(q: Bool, +two: Nat, +tn: U32, +p: Nat, +a: Gc.Le(2n+Bl.Left(two, tn), p)) -> Gc.Le(Bl.Need(two, De.Md(q), tn), p):
  match q:
    case True{}:
      a
    case False{}:
      K.le.trans(1n+Bl.Left(two, tn), 2n+Bl.Left(two, tn), p, K.le.succ(Bl.Left(two, tn), Bl.Left(two, tn), K.le.refl(Bl.Left(two, tn))), a)

def pass.most(+two: Nat, +t: Nat) -> Gc.Le(3n+Nat.add(t, Nat.add(4n, two)), Nat.add(t, Nat.add(16n, Nat.double(two)))):
  %Equal.sym(Nat, Nat.double(two), Nat.add(two, two), No.twice(two)) : Gc.Le(3n+Nat.add(t, Nat.add(4n, two)), Nat.add(t, Nat.add(16n, _)))
  Li.lin([t, two], [], Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}}}, {==}, {==})

def need.of(+q: Bool, +tn: U32, +two: Nat, +kk: Nat, +p: Nat, +ek: {1n+p == kk : Nat}, +hp: Gc.Le(M.Passes(tn, two), kk)) -> Gc.Le(Bl.Need(two, De.Md(q), tn), p):
  +t = U32.to_nat(tn)
  +l = pass.most(two, t)
  +a = {(%Equal.sym(Nat, 1n+p, kk, ek) : Gc.Le(3n+Bl.Left(two, tn), _); K.le.trans(3n+Bl.Left(two, tn), M.Passes(tn, two), kk, l, hp)) : Gc.Le(3n+Bl.Left(two, tn), 1n+p)}
  need.way(q, two, tn, p, a)

def size.first(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +h: Ne.Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> C.Kept(bs, ds, 0, 0):
  Ne.seen(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, 0, 0, Br.kept(bs, cs, two, 0n, Ne.sees.fits(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h), {==}, {==}, Ne.sees.put(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h)), Inl{(0n, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))}, Inr{Inl{(0n, ({==}, ({==}, ({==}, {==}))))}}, h)

def sizes(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +h: Ne.Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> Sizes(bs, ds):
  (K.p2.snd({Me.Read(ds, 0, 0) == Me.Read(bs, 0, 0) : Maybe<&2, U32>}, {W.Size(ds, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, size.first(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h)), (K.p2.snd({Me.Read(ds, 1, 0) == Me.Read(bs, 1, 0) : Maybe<&2, U32>}, {W.Size(ds, 1) == W.Size(bs, 1) : Maybe<&2, U32>}, Ne.other(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, 1, 0, {==}, Inr{Inr{Inl{({==}, ({==}, {==}))}}}, h)),
    (K.p2.snd({Me.Read(ds, 2, 0) == Me.Read(bs, 2, 0) : Maybe<&2, U32>}, {W.Size(ds, 2) == W.Size(bs, 2) : Maybe<&2, U32>}, Ne.other(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, 2, 0, {==}, Inr{Inr{Inr{({==}, {==})}}}, h)), K.p2.snd({Mm.Buffers.at(ds, 2) == Mm.Buffers.at(bs, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}, Ne.program(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h)))))

# M.Fits, part by part
def turns.fit(+two: Nat, +w: Nat, +n: Nat, +size: U32, +kk: Nat, +bs: Mm.Buffers, h: M.Fits(M.Disp{n, size, kk}, two, w, bs)) -> Sigma<&2, &2, U32, tn => Gc.And(S.Control.is(bs, 2, tn), Gc.Le(M.Passes(tn, two), kk))>:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+t, _}}}}}}:
      t

def wide.fit(+two: Nat, +w: Nat, +n: Nat, +size: U32, +kk: Nat, +bs: Mm.Buffers, h: M.Fits(M.Disp{n, size, kk}, two, w, bs)) -> K.P2(Gc.Le(1n, Wt.Wide(n)), Gc.Le(1n, n)):
  match h:
    case Tuple{+e, Tuple{Tuple{+w1, Tuple{+wn, _}}, _}}:
      ((%e : Gc.Le(1n, _); w1), K.le.trans(1n, w, n, w1, wn))

def code.fit(+n: Nat, +size: U32, +two: Nat, +bs: Mm.Buffers, +h: Ll.Host(n, size, two, bs)) -> {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}:
  Ll.host.two(n, size, two, bs, h)

def small.fits(+two: Nat, h: Sw.Small(two)) -> Bw.Fits(Sl.Slice.size(two)):
  match h:
    case Tuple{+a, _}:
      a

def view.u(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), k: C.Kept(bs, ds, 0, 0)) -> Sigma<&2, &2, Mm.Buffers, u => S.View.of(ds, 0n, two, u)>:
  match k:
    case Tuple{_, +s}:
      Sw.view.move(0n, two, v, bs, ds, sm, vw, s)

def lane.vars(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +n: Nat, +ws: Vs(), +vs: Vs(), +sf: U32, +rf: U32, +lv: U32, +wa: U32, +e: {ws == vs : Vs()}, +ew: {w == Gr.U(Wt.Wide(n)) : U32}, +ha: L.Has.all(V.Un(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), RS(two)), ws)) -> Lane.vars(vs, n, b, tn):
  %e : Lane.vars(_, n, b, tn)
  %ew : K.P2(S.Vars.has(ws, G.Vars(), _), K.P2(S.Vars.has(ws, G.Bank(), Me.Bit(b)), S.Vars.has(ws, G.Turns(), tn)))
  (V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Vars(), A.Num{w}, RS(two), ha, {==}), (V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Bank(), A.Num{Me.Bit(b)}, RS(two), ha, {==}), V.known(De.Ready(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), ws, G.Turns(), A.Num{tn}, RS(two), ha, {==})))

def run.of(+n: Nat, +size: U32, +kk: Nat, +p: Nat, +bs: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +xs: Vs(), +ds: Mm.Buffers, +ek: {1n+p == kk : Nat}, +e: {ws == xs : Vs()}, +r: {Pe.Shader(kk, 0, Wt.Vars(n, size), bs) == Wh.Whole(kk, 0, vs, cs) : Mst()}, +g: {Me.St.then(T.Code(G.Group.start(), 0, vs, cs), a => b => Bs.Finish(1n+p, a, b)) == Bs.Finish(p, ws, ds) : Mst()}) ->
  {M.Run(M.Disp{n, size, kk}, 0n, bs) == Bs.Finish(p, xs, ds) : Mst()}:
  %e : {M.Run(M.Disp{n, size, kk}, 0n, bs) == Bs.Finish(p, _, ds) : Mst()}
  Equal.trans(Mst(), Pe.Shader(kk, 0, Wt.Vars(n, size), bs), Wh.Whole(kk, 0, vs, cs), Bs.Finish(p, ws, ds), r, (%ek : {Wh.Whole(_, 0, vs, cs) == Bs.Finish(p, ws, ds) : Mst()}; g))

def mode.calm(q: Bool) -> B.Calm.mode(De.Md(q)):
  match q:
    case True{}:
      Inr{{==}}
    case False{}:
      Inl{{==}}

# What Top left, in the words of the view
# ---------------------------------------

def seen.flat(z: Bool, +ws: Vs(), +ds: Mm.Buffers, +u: Mm.Buffers, +x: U32, +e: {U32.is_eq(x, 0) == z : Bool}, +eu: {Me.Read(u, 2, 0) == Some{x} : Maybe<&2, U32>}, +h: S.Vars.has(ws, G.Flat(), Me.Bit(Bool.not(z)))) -> Sn.Flat(ws, u):
  match z:
    case True{}:
      Inl{(%U3.u32.eq(x, 0, e) : {Me.Read(u, 2, 0) == Some{_} : Maybe<&2, U32>}; eu)}
    case False{}:
      Inr{(1, (h, {==}))}

def seen.two(+two: Nat, +ds: Mm.Buffers, +u: Mm.Buffers, +x: U32, +hx: {Me.Read(ds, 2, 0) == Some{x} : Maybe<&2, U32>}, h: K.P2({Mm.Buffers.at(u, 1) == Mm.Buffers.at(ds, 1) : Maybe<&2, Mm.Buffer>}, K.P2({Mm.Buffers.at(u, 2) == Mm.Buffers.at(ds, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(u, 3) == Mm.Buffers.at(ds, 3) : Maybe<&2, Mm.Buffer>}))) -> {Me.Read(u, 2, 0) == Some{x} : Maybe<&2, U32>}:
  match h:
    case Tuple{_, Tuple{+e, _}}:
      (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 2), Mm.Buffers.at(ds, 2), e) : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, 0)) == Some{x} : Maybe<&2, U32>}; hx)

def seen.class(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +vw: S.View.of(bs, 0n, two, v), +uw: S.View.of(ds, 0n, two, u), +cl: U32, +hc: {Me.Read(cs, 0, A.Addr(RS(two), 0, 1n, G.At.class())) == Some{cl} : Maybe<&2, U32>}, +hs: Ne.Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> S.Link.is(u, two, G.At.class(), cl):
  +fs = Ne.sees.fits(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, hs)
  +j = Nat.add(Sl.Slice.links(two), 100n)
  +hc2 = {(%Ln.place(two, 0n, Ln.Halves(two), 100n, Ln.halves(two)) : {Me.Read(cs, 0, _) == Some{cl} : Maybe<&2, U32>}; hc) : {Me.Read(cs, 0, Gr.U(j)) == Some{cl} : Maybe<&2, U32>}}
  +le = Sl.link.word(two, 100n, {==})
  +ev = Ne.of.cs(two, v, bs, cs, j, K.le.lt(j, Sl.Slice.size(two), le), fs, Ne.fits.at(two, j, fs, K.le.trans(j, 1n+j, Sl.Slice.size(two), K.le.succ(j, j, K.le.refl(j)), le)), Ne.of.left(two, 100n, 23n, {==}), vw, Ne.sees.put(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, hs))
  lnk(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 100n, cl, {==}, Ne.still.link(two, 100n, {==}, {==}, {==}), hs, Ne.control.link(two, v, 100n, cl, Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(j)), Me.Read(cs, 0, Gr.U(j)), Some{cl}, ev, hc2)))

def seen.of(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +vw: S.View.of(bs, 0n, two, v), +uw: S.View.of(ds, 0n, two, u), +zs: Vs(), +hs: Ne.Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds), +rw: L.Room(ws), +e: {ws == zs : Vs()}, h: Bs.Lefts(two, cs, ws, ds)) -> Gc.Alt(S.Control.is(u, G.Reg.start(), 0), Sn.Seen(two, zs, u, ds)):
  match h:
    case Inl{+z}:
      +fs = Ne.sees.fits(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, hs)
      Inl{(%ctl(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 40n, low.in(two, 40n, {==}), low(two, 40n, {==}, {==}, {==}), hs) : {_ == Some{0} : Maybe<&2, U32>}; Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 40), Me.Read(cs, 0, 40), Some{0}, Ne.of.cs(two, v, bs, cs, 40n, {==}, fs, {==}, {==}, vw, Ne.sees.put(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, hs)), z))}
    case Inr{Tuple{+cl, Tuple{+hc, Tuple{+tp, Tuple{+hr, Tuple{+hp, Tuple{+x, Tuple{+hx, +hf}}}}}}}}:
      %e : Gc.Alt(S.Control.is(u, G.Reg.start(), 0), Sn.Seen(two, _, u, ds))
      Inr{(hr, (((cl, (seen.class(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, cl, hc, hs), hp)), seen.flat(U32.is_eq(x, 0), ws, ds, u, x, {==}, seen.two(two, ds, u, x, hx, Op.shared(two, ds, u, uw)), hf)), Fw.watches(0, ws, ds, rw, tp)))}

def first.shape(+vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +ef: {Bs.First(vs, cs) == Some{Me.St{ws, ds}} : Mst()}) -> {Gt.Shape(ws) == Gt.Shape(vs) : Vs()}:
  Co.ran({Gt.Shape(ws) == Gt.Shape(vs) : Vs()}, T.Code(G.Group.start(), 0, vs, cs), as0 => bs0 => Me.Code.run(Re.Loop(), 0, 0, 0, as0, bs0), Me.St{ws, ds}, ef, +as0 => +bs0 => p => q =>
    Bl.shape.run(Re.Loop(), 0, 0, 0, as0, bs0, Gt.Shape(vs), Me.St{ws, ds}, q, Bl.shape.run(G.Group.slice(G.Group.start()), 0, 0, 0, vs, cs, Gt.Shape(vs), Me.St{as0, bs0}, p, {==})))

# the first pass keeps the number of the variables
def first.long(+n: Nat, +size: U32, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +ef: {Bs.First(vs, cs) == Some{Me.St{ws, ds}} : Mst()}, +lg: Br.Long(n, size, vs)) -> Br.Long(n, size, ws):
  Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs), List.length(&2, U32, Wt.Vars(n, size)), Br.len.same(ws, vs, first.shape(vs, cs, ws, ds, ef)), lg)

def root.ground(+two: Nat, +e: U32, +v: Mm.Buffers, h: B.Root.quiet(two, e, v)) -> Bl.Ground(two, v):
  (_, (_, (_, (+g, _)))) = h
  g

def by.vars(+two: Nat, +b: Bool, +e: U32, +n: Nat, +size: U32, +kk: Nat, +w: Nat, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +keep: Bool, +v: Mm.Buffers, +bs: Mm.Buffers, +fw: M.Fits(M.Disp{n, size, kk}, two, w, bs), +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}, +vw: S.View.of(bs, 0n, two, v), +par: S.Link.is(bs, two, G.At.parity(), Me.Bit(b)), +sv: S.Cpu.saved(S.Cpu{pc, kp, ax, sp, ac}, v), +rq: B.Root.quiet(two, e, v), +mem: B.Memory(v), +cz: B.Count.zero(v), +as: B.Asks.said(two, v), +sh: Gc.Alt(B.Short.is(two, v, False{}), B.Pages.said(v, 1)), +ke: B.Kept(keep, v), +br: N.Board.quiet(bs, two, Me.Bit(b), e, 0n), +st0: S.Control.is(v, 0, 0), +pl: {U32.is_eq(kp, 0) == False{} : Bool}, +tn: U32, +hp: K.P2(S.Control.is(bs, 2, tn), Gc.Le(M.Passes(tn, two), kk)), +q: Bool, +hm: S.Link.is(v, two, G.At.mode(), De.Md(q)), +gv: Bs.Vals, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +sf: U32, +rf: U32, +lv: U32, +wa: U32, +p: Nat, +ek: {1n+p == kk : Nat}, +run: {Pe.Shader(kk, 0, Wt.Vars(n, size), bs) == Wh.Whole(kk, 0, vs, cs) : Mst()}, +g: {Me.St.then(T.Code(G.Group.start(), 0, vs, cs), a => b => Bs.Finish(1n+p, a, b)) == Bs.Finish(p, ws, ds) : Mst()}, +hs: Ne.Sees(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds), +rw: L.Room(ws), +ha: L.Has.all(V.Un(De.Ready(two, b, q, tn, Gr.U(Wt.Wide(n)), 0, 0, 0, pc, kp, ax, sp, ac, sf, rf, lv, wa), RS(two)), ws), +lg: Br.Long(n, size, ws), +lf: Bs.Lefts(two, cs, ws, ds), +pa: Ot.Past(Ot.Zs(two, bs, b, w), n, size, kk, bs, p, ws, ds),
  a: Vt.Ran.some(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, ws), +gr0: Bl.Ground(two, v), c: Sigma<&2, &2, Mm.Buffers, u => S.View.of(ds, 0n, two, u)>) -> Opened(two, b, e, n, size, kk, w, pc, kp, ax, sp, ac, keep, v, bs):
  match a c:
    case Tuple{+xs, Tuple{+more, Tuple{+e, Tuple{+ru, Tuple{+id, +ba}}}}} Tuple{+u, +uw}:
      +sd = Ne.said(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, hs)
      +o = Sl.Slice.links(two)
      +fs = Ne.sees.fits(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, hs)
      +put = Ne.sees.put(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, hs)
      +wy = Ne.way(q, cs, ds, v, two, Ne.of.cs(two, v, bs, cs, 40n, {==}, fs, {==}, {==}, vw, put), cz, sd)
      +hd = heard(two, q, u, cs, ds, uw, sd)
      (q, (tn, (xs, (more, (u, (ds, (p, (run.of(n, size, kk, p, bs, vs, cs, ws, Bl.All(xs, more), ds, ek, e, run, g), ((need.of(q, tn, two, kk, p, ek, K.p2.snd(S.Control.is(bs, 2, tn), Gc.Le(M.Passes(tn, two), kk), hp)), (ek, K.p2.fst(S.Control.is(bs, 2, tn), Gc.Le(M.Passes(tn, two), kk), hp))),
        (((ru, (id, (mode.calm(q), (lnk(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 49n, De.Md(q), {==}, Ne.still.link(two, 49n, {==}, {==}, {==}), hs, hm), K.p2.snd(S.Link.is(u, two, G.At.asks(), 0), B.Short.is(two, u, False{}), hd))))),
          (((%ctl(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 0n, low.in(two, 0n, {==}), low(two, 0n, {==}, {==}, {==}), hs) : {_ == Some{0} : Maybe<&2, U32>}; st0), (K.p2.fst(S.Link.is(u, two, G.At.asks(), 0), Sigma<&2, &2, U32, s2 => K.P2(S.Link.is(u, two, G.At.short(), s2), {U32.is_eq(s2, 2) == False{} : Bool})>, hd), lnk(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 124n, 0, {==}, Ne.still.link(two, 124n, {==}, {==}, {==}), hs, gr0))),
            ((uw, ba), (count.of(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, hs, wy, Op.shared(two, bs, v, vw), Op.shared(two, ds, u, uw), cz), kept.of(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, keep, vw, uw, hs, ke))))),
        (Ne.near(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, keep, vw, uw, as, sh, ke, cz, mem, hs), (Ne.links(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, hs), (slices(64n, two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, {==}, f30, hs),
          (lane.vars(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, n, ws, Bl.All(xs, more), sf, rf, lv, wa, e, {==}, ha), (hd, (sizes(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, hs), (((%e : L.Room(_); rw), (%e : Br.Long(n, size, _); lg)), ((Ne.word(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, 2n, {==}, hs, low(two, 2n, {==}, {==}, {==})), (%e : Ot.Past(Ot.Zs(two, bs, b, w), n, size, kk, bs, p, _, ds); pa)), seen.of(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, Bl.All(xs, more), hs, rw, e, lf)))))))))))))))))))

def by.out(+two: Nat, +b: Bool, +e: U32, +n: Nat, +size: U32, +kk: Nat, +w: Nat, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +keep: Bool, +v: Mm.Buffers, +bs: Mm.Buffers, +fw: M.Fits(M.Disp{n, size, kk}, two, w, bs), +k: Nat, +hk: {Nat.is_lt(k, 7n) == True{} : Bool}, +ew: {Bn.Pow(k) == w : Nat}, +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}, +vw: S.View.of(bs, 0n, two, v), +par: S.Link.is(bs, two, G.At.parity(), Me.Bit(b)), +sv: S.Cpu.saved(S.Cpu{pc, kp, ax, sp, ac}, v), +rq: B.Root.quiet(two, e, v), +mem: B.Memory(v), +cz: B.Count.zero(v), +as: B.Asks.said(two, v), +sh: Gc.Alt(B.Short.is(two, v, False{}), B.Pages.said(v, 1)), +ke: B.Kept(keep, v), +br: N.Board.quiet(bs, two, Me.Bit(b), e, 0n), +st0: S.Control.is(v, 0, 0), +pl: {U32.is_eq(kp, 0) == False{} : Bool}, +tn: U32, +hp: K.P2(S.Control.is(bs, 2, tn), Gc.Le(M.Passes(tn, two), kk)), +q: Bool, +hm: S.Link.is(v, two, G.At.mode(), De.Md(q)), +gv: Bs.Vals, +vs: Vs(), +cs: Mm.Buffers, +p: Nat, +ek: {1n+p == kk : Nat}, +run: {Pe.Shader(kk, 0, Wt.Vars(n, size), bs) == Wh.Whole(kk, 0, vs, cs) : Mst()}, +sm: Sw.Small(two), +code: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +r: L.Room(vs), +lg: Br.Long(n, size, vs), +hb: L.Has.all(V.Un(De.Before(two, b, q, tn, Gr.U(Wt.Wide(n)), 0, 0, 0, pc, kp, ax, sp, ac), RS(two)), vs), +put: Ck.Put(bs, cs, two, 0n), +g2: Bs.Given(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, cs), +fc: Cs.Fits(two), +bg: Br.Begun(n, size, vs, cs, bs, Ot.Zs(two, bs, b, w)), o: Bs.Out(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, vs, cs, 3, 0)) -> Opened(two, b, e, n, size, kk, w, pc, kp, ax, sp, ac, keep, v, bs):
  match o:
    case Tuple{+ws, Tuple{+ds, Tuple{+sf, Tuple{+rf, Tuple{+lv, Tuple{+wa, Tuple{+ef, Tuple{+rw, Tuple{+ha, Tuple{+late, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +lf}}}}}}}}}}}}}}:
      +fs = small.fits(two, sm)
      +hs = {(code, (sm, (fs, (r, (hb, (g2, (put, ef))))))) : Ne.Sees(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)}
      by.vars(two, b, e, n, size, kk, w, pc, kp, ax, sp, ac, keep, v, bs, fw, f30, vw, par, sv, rq, mem, cz, as, sh, ke, br, st0, pl, tn, hp, q, hm, gv, vs, cs, ws, ds, sf, rf, lv, wa, p, ek, run, Bs.begins(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, p, vs, cs, ws, ds, code, sm, r, hb, ef, g2), hs, rw, ha, first.long(n, size, vs, cs, ws, ds, ef, lg), lf, (%ek : Ot.Past(Ot.Zs(two, bs, b, w), n, size, _, bs, p, ws, ds); Ot.past(two, b, q, n, size, w, k, hk, ew, p, bs, vs, cs, ws, ds, Ot.sized.put(bs, cs, two, b, w, put, Ot.sized(two, n, size, kk, b, w, bs, fw)), Ot.start(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, cs, fc, code, r, hb, g2), ef, bg, Ot.began(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, cs, code, sm, r, hb, g2))), Vt.ran(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, ws, sf, rf, lv, wa, pl, rw, ha, late), root.ground(two, e, v, rq), view.u(two, v, bs, ds, sm, vw, size.first(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, hs)))

def by.start(+two: Nat, +b: Bool, +e: U32, +n: Nat, +size: U32, +kk: Nat, +w: Nat, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +keep: Bool, +v: Mm.Buffers, +bs: Mm.Buffers, +fw: M.Fits(M.Disp{n, size, kk}, two, w, bs), +k: Nat, +hk: {Nat.is_lt(k, 7n) == True{} : Bool}, +ew: {Bn.Pow(k) == w : Nat}, +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}, +vw: S.View.of(bs, 0n, two, v), +par: S.Link.is(bs, two, G.At.parity(), Me.Bit(b)), +sv: S.Cpu.saved(S.Cpu{pc, kp, ax, sp, ac}, v), +rq: B.Root.quiet(two, e, v), +mem: B.Memory(v), +cz: B.Count.zero(v), +as: B.Asks.said(two, v), +sh: Gc.Alt(B.Short.is(two, v, False{}), B.Pages.said(v, 1)), +ke: B.Kept(keep, v), +br: N.Board.quiet(bs, two, Me.Bit(b), e, 0n), +st0: S.Control.is(v, 0, 0), +pl: {U32.is_eq(kp, 0) == False{} : Bool}, +tn: U32, +hp: K.P2(S.Control.is(bs, 2, tn), Gc.Le(M.Passes(tn, two), kk)), +q: Bool, +hm: S.Link.is(v, two, G.At.mode(), De.Md(q)), +gv: Bs.Vals, +g: Bs.Given(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, bs), +p: Nat, +ek: {1n+p == kk : Nat}, +sm: Sw.Small(two), +host: Ll.Host(n, size, two, bs), +fc: Cs.Fits(two), s: Br.Started(two, n, size, kk, b, q, tn, pc, kp, ax, sp, ac, bs, Ot.Zs(two, bs, b, w))) -> Opened(two, b, e, n, size, kk, w, pc, kp, ax, sp, ac, keep, v, bs):
  match s:
    case Tuple{+vs, Tuple{+cs, Tuple{+run, Tuple{+put, Tuple{Tuple{+r, +lg}, Tuple{+hb, +bg}}}}}}:
      +fs = small.fits(two, sm)
      +code = Ll.code.kept(bs, cs, two, 0n, put, code.fit(n, size, two, bs, host))
      +g2 = Gi.after(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, bs, cs, fs, put, g)
      by.out(two, b, e, n, size, kk, w, pc, kp, ax, sp, ac, keep, v, bs, fw, k, hk, ew, f30, vw, par, sv, rq, mem, cz, as, sh, ke, br, st0, pl, tn, hp, q, hm, gv, vs, cs, p, ek, run, sm, code, r, lg, hb, put, g2, fc, bg, Bs.start(two, b, q, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, gv, vs, cs, 3, 0, code, sm, fs, r, hb, Inr{{==}}, Inr{Inr{Inr{({==}, {==})}}}, g2))

def by.opens(+two: Nat, +b: Bool, +e: U32, +n: Nat, +size: U32, +kk: Nat, +w: Nat, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +keep: Bool, +v: Mm.Buffers, +bs: Mm.Buffers, +fw: M.Fits(M.Disp{n, size, kk}, two, w, bs), +k: Nat, +hk: {Nat.is_lt(k, 7n) == True{} : Bool}, +ew: {Bn.Pow(k) == w : Nat}, +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}, +vw: S.View.of(bs, 0n, two, v), +par: S.Link.is(bs, two, G.At.parity(), Me.Bit(b)), +sv: S.Cpu.saved(S.Cpu{pc, kp, ax, sp, ac}, v), +rq: B.Root.quiet(two, e, v), +mem: B.Memory(v), +cz: B.Count.zero(v), +as: B.Asks.said(two, v), +sh: Gc.Alt(B.Short.is(two, v, False{}), B.Pages.said(v, 1)), +ke: B.Kept(keep, v), +br: N.Board.quiet(bs, two, Me.Bit(b), e, 0n), +st0: S.Control.is(v, 0, 0), +pl: {U32.is_eq(kp, 0) == False{} : Bool}, +tn: U32, +ht: S.Control.is(bs, 2, tn), +hp: Gc.Le(M.Passes(tn, two), kk), +fit: Rd.Fit(bs, two, size), +sm: Sw.Small(two), +host: Ll.Host(n, size, two, bs), +on: K.P2(Gc.Le(1n, Wt.Wide(n)), Gc.Le(1n, n)), o: Op.Opens(two, b, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, v, bs)) -> Opened(two, b, e, n, size, kk, w, pc, kp, ax, sp, ac, keep, v, bs):
  match o:
    case Tuple{+q, Tuple{+hm, Tuple{+gv, +g}}}:
      +p = Nat.sub(kk, 1n)
      +fc = Ot.fits32(bs, two, size, fit)
      +g3 = code.fit(n, size, two, bs, host)
      +sz = Ot.sized(two, n, size, kk, b, w, bs, fw)
      +k1 = K.le.trans(1n, M.Passes(tn, two), kk, Li.lin([U32.to_nat(tn), Nat.double(two)], [], Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{1n}}}, {==}, {==}), hp)
      by.start(two, b, e, n, size, kk, w, pc, kp, ax, sp, ac, keep, v, bs, fw, k, hk, ew, f30, vw, par, sv, rq, mem, cz, as, sh, ke, br, st0, pl, tn, (ht, hp), q, hm, gv, g, p, K.le.sub(1n, kk, k1), sm, host, fc, Br.started(two, n, size, kk, b, q, tn, pc, kp, ax, sp, ac, bs, Ot.Zs(two, bs, b, w), Ot.sides(two, bs, b, w, fc, g3, sz), Ot.goes(two, b, q, tn, n, pc, kp, ax, sp, ac, gv, bs, w, k, hk, ew, fc, sm, small.fits(two, sm), g3, sz, g), Rd.fit.fine(bs, two, size, fit), small.fits(two, sm), host, K.p2.fst(Gc.Le(1n, Wt.Wide(n)), Gc.Le(1n, n), on), K.p2.snd(Gc.Le(1n, Wt.Wide(n)), Gc.Le(1n, n), on), ht))

def by.turns(+two: Nat, +b: Bool, +e: U32, +n: Nat, +size: U32, +kk: Nat, +w: Nat, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +keep: Bool, +v: Mm.Buffers, +bs: Mm.Buffers, +fw: M.Fits(M.Disp{n, size, kk}, two, w, bs), +k: Nat, +hk: {Nat.is_lt(k, 7n) == True{} : Bool}, +ew: {Bn.Pow(k) == w : Nat}, +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}, +vw: S.View.of(bs, 0n, two, v), +par: S.Link.is(bs, two, G.At.parity(), Me.Bit(b)), +sv: S.Cpu.saved(S.Cpu{pc, kp, ax, sp, ac}, v), +rq: B.Root.quiet(two, e, v), +mem: B.Memory(v), +cz: B.Count.zero(v), +as: B.Asks.said(two, v), +sh: Gc.Alt(B.Short.is(two, v, False{}), B.Pages.said(v, 1)), +ke: B.Kept(keep, v), +br: N.Board.quiet(bs, two, Me.Bit(b), e, 0n), +st0: S.Control.is(v, 0, 0), +pl: {U32.is_eq(kp, 0) == False{} : Bool}, t: Sigma<&2, &2, U32, tn => Gc.And(S.Control.is(bs, 2, tn), Gc.Le(M.Passes(tn, two), kk))>) -> Opened(two, b, e, n, size, kk, w, pc, kp, ax, sp, ac, keep, v, bs):
  match t:
    case Tuple{+tn, Tuple{+ht, +hp}}:
      +fit = Iw.fit.of(two, w, n, size, kk, bs, f30, fw)
      +sm = Rd.fit.small(bs, two, size, fit)
      by.opens(two, b, e, n, size, kk, w, pc, kp, ax, sp, ac, keep, v, bs, fw, k, hk, ew, f30, vw, par, sv, rq, mem, cz, as, sh, ke, br, st0, pl, tn, ht, hp, fit, sm, Iw.host(two, w, n, size, kk, bs, fw), wide.fit(two, w, n, size, kk, bs, fw), Op.opens(two, b, tn, Gr.U(Wt.Wide(n)), pc, kp, ax, sp, ac, e, v, bs, size, Rd.fit.fine(bs, two, size, fit), small.fits(two, sm), sm, vw, par, sv, rq, mem, cz, as, br))

# LEMMA. The state between two dispatches brings the first lane to its first turn
def opened(+two: Nat, +b: Bool, +e: U32, +n: Nat, +size: U32, +kk: Nat, +w: Nat, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +keep: Bool, +v: Mm.Buffers, +bs: Mm.Buffers, +fw: M.Fits(M.Disp{n, size, kk}, two, w, bs), +k: Nat, +hk: {Nat.is_lt(k, 7n) == True{} : Bool}, +ew: {Bn.Pow(k) == w : Nat}, +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}, +vw: S.View.of(bs, 0n, two, v), +par: S.Link.is(bs, two, G.At.parity(), Me.Bit(b)), +sv: S.Cpu.saved(S.Cpu{pc, kp, ax, sp, ac}, v), +rq: B.Root.quiet(two, e, v), +mem: B.Memory(v), +cz: B.Count.zero(v), +as: B.Asks.said(two, v), +sh: Gc.Alt(B.Short.is(two, v, False{}), B.Pages.said(v, 1)), +ke: B.Kept(keep, v), +br: N.Board.quiet(bs, two, Me.Bit(b), e, 0n), +st0: S.Control.is(v, 0, 0), +pl: {U32.is_eq(kp, 0) == False{} : Bool}) -> Opened(two, b, e, n, size, kk, w, pc, kp, ax, sp, ac, keep, v, bs):
  by.turns(two, b, e, n, size, kk, w, pc, kp, ax, sp, ac, keep, v, bs, fw, k, hk, ew, f30, vw, par, sv, rq, mem, cz, as, sh, ke, br, st0, pl, turns.fit(two, w, n, size, kk, bs, fw))
