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
import ./lanes_boots_loop.bend as Bl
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
def count.first(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +a: {Mm.Buffers.at(v, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>}, +c: {Mm.Buffers.at(u, 1) == Mm.Buffers.at(ds, 1) : Maybe<&2, Mm.Buffer>}, +h: Ne.Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds), +c1: {Me.Read(v, 1, 128) == Some{0} : Maybe<&2, U32>}, t: Ne.Way(cs, ds, v)) -> {Me.Read(u, 1, 128) == Some{0} : Maybe<&2, U32>}:
  match t:
    case Inl{+y}:
      %Ne.far.view(v, u, bs, ds, 1, 128, a, c, Ne.other(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, 1, 128, {==}, Inl{y}, h)) : {_ == Some{0} : Maybe<&2, U32>}
      c1
    case Inr{Tuple{_, Tuple{_, Tuple{+d1, _}}}}:
      Ne.of.u(u, ds, 128, 0, c, d1)

def count.of(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +vw: S.View.of(bs, 0n, two, v), +uw: S.View.of(ds, 0n, two, u), +h: Ne.Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds), +t: Ne.Way(cs, ds, v), sv: Ne.Shared(v, bs), su: Ne.Shared(u, ds), cz: B.Count.zero(v)) -> B.Count.zero(u):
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

def heard(+two: Nat, +u: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +uw: S.View.of(ds, 0n, two, u), h: K.P2(Bs.Watched(cs, ds), Bs.Said(two, cs, ds))) -> Heard(two, u):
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
    K.P2({M.Run(M.Disp{n, size, kk}, 0n, bs) == Bs.Finish(p, Bl.All(xs, more), ds) : Mst()}, K.P2(Gc.Le(Bl.Need(De.Md(q), tn), p), K.P2(Bl.At(two, tn, De.Md(q), xs, more, S.Cpu{pc, kp, ax, sp, ac}, u, ds, keep),
      K.P2(B.Near(keep, two, v, u), K.P2(Ne.Links(two, v, u), K.P2(Af.Slices.kept(64n, 0n, two, bs, ds), K.P2(Lane.vars(Bl.All(xs, more), n, b, tn), K.P2(Heard(two, u), Sizes(bs, ds)))))))))>>>>>>>

def need.way(q: Bool, +tn: U32, +p: Nat, +a: Gc.Le(2n+U32.to_nat(tn), p)) -> Gc.Le(Bl.Need(De.Md(q), tn), p):
  match q:
    case True{}:
      a
    case False{}:
      K.le.trans(1n+U32.to_nat(tn), 2n+U32.to_nat(tn), p, K.le.succ(U32.to_nat(tn), U32.to_nat(tn), K.le.refl(U32.to_nat(tn))), a)

def need.of(+q: Bool, +tn: U32, +two: Nat, +kk: Nat, +p: Nat, +ek: {1n+p == kk : Nat}, +hp: Gc.Le(M.Passes(tn, two), kk)) -> Gc.Le(Bl.Need(De.Md(q), tn), p):
  +t = U32.to_nat(tn)
  +a = {(%Equal.sym(Nat, 1n+p, kk, ek) : Gc.Le(3n+t, _); K.le.trans(3n+t, M.Passes(tn, two), kk, Li.lin([t, Nat.double(two)], [], Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{1n}}}, {==}, {==}), hp)) : Gc.Le(3n+t, 1n+p)}
  need.way(q, tn, p, a)

def size.first(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +h: Ne.Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> C.Kept(bs, ds, 0, 0):
  Ne.seen(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, 0, 0, Br.kept(bs, cs, two, 0n, Ne.sees.fits(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h), {==}, {==}, Ne.sees.put(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h)), Inl{(0n, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))}, Inr{Inl{(0n, ({==}, ({==}, ({==}, {==}))))}}, h)

def sizes(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +h: Ne.Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> Sizes(bs, ds):
  (K.p2.snd({Me.Read(ds, 0, 0) == Me.Read(bs, 0, 0) : Maybe<&2, U32>}, {W.Size(ds, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, size.first(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h)), (K.p2.snd({Me.Read(ds, 1, 0) == Me.Read(bs, 1, 0) : Maybe<&2, U32>}, {W.Size(ds, 1) == W.Size(bs, 1) : Maybe<&2, U32>}, Ne.other(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, 1, 0, {==}, Inr{Inr{Inl{({==}, ({==}, {==}))}}}, h)),
    (K.p2.snd({Me.Read(ds, 2, 0) == Me.Read(bs, 2, 0) : Maybe<&2, U32>}, {W.Size(ds, 2) == W.Size(bs, 2) : Maybe<&2, U32>}, Ne.other(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, 2, 0, {==}, Inr{Inr{Inr{({==}, {==})}}}, h)), Ne.program(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h))))
