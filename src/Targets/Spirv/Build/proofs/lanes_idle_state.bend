import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/stores.bend as St
import ./lanes_boards.bend as Bs
import ./lanes_end_other.bend as Oh
import ./lanes_enter_back.bend as Eb
import ./lanes_enter_deal.bend as Ed
import ./lanes_enter_way.bend as Ew
import ./lanes_first_back.bend as Fb
import ./lanes_idle_none.bend as Nn
import ./lanes_idle_save.bend as Is
import ./lanes_idle_way.bend as Wy
import ./lanes_kept_back.bend as Kb
import ./lanes_lane.bend as La
import ./lanes_lane_looks.bend as Lo
import ./lanes_lane_other.bend as Ot
import ./lanes_lane_sets.bend as Ls
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_board.bend as Lx
import ./lanes_left_boards.bend as Lb
import ./lanes_left_pass.bend as Lp
import ./lanes_left_shared.bend as Sh
import ./lanes_left_which.bend as Lh
import ./lanes_links.bend as Ln
import ./lanes_now.bend as N
import ./lanes_reads.bend as Rd
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_takes_on.bend as Tk

# What the state says of a lane that has nothing to do
# ====================================================
#
# bs: the memory that the lane 1 + k reads, with the variables vs. ds: the one after Kept.code, of which the state speaks. The lane does nothing (LEMMA calm), so it has no entries, in its variables too (LEMMA bare), and no board gives it something or
# says that it offers (LEMMA board).

def Xs() -> Data:
  List<&2, U32>

def Tasks() -> Data:
  List<&2, S.Task>

def Len(xs: Xs()) -> Nat:
  List.length(&2, U32, xs)

# b: the bank that it reads
def Base(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.And(Le.Enough(vs), Se.Small(1n+k)), Gc.And(Sw.Small(two), Kb.Fits(two))), Gc.And(Gc.And(Kb.Saves(1n+k, two, Gr.U(1n+k), vs, bs, v, ws, ds), Gc.Le(2n+k, 64n)),
    Gc.And(Gc.And(L.Has.all(Lv.Where(1n+k, two, tn), vs), Bt.Vars.has(vs, G.Bank(), Me.Bit(b))), Gc.And(Bt.Slot.is(bs, two, 1n+k, 47n, e), Wy.Says(Gr.U(1n+k), Me.St{vs, bs})))))

# What the lane does
# ------------------

def calm.of(+k: Nat, +two: Nat, +ds: Mm.Buffers, +u: Mm.Buffers, +d: U32, +c: U32, +sm: Sw.Small(two), +vu: S.View.of(ds, 1n+k, two, u), +e: {d == c : U32}, +n1: {U32.is_eq(d, 1) == False{} : Bool}, +n4: {U32.is_eq(d, 4) == False{} : Bool}, +a: S.Link.is(u, two, 17, c)) -> Nn.Calm(ds, two, 1n+k):
  (u, (vu, (d, ((%Equal.sym(U32, d, c, e) : S.Link.is(u, two, 17, _); a), (n1, n4)))))

# LEMMA
def calm(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, h: Base(k, two, tn, b, e, vs, bs, v, ws, ds)) -> Nn.Calm(ds, two, 1n+k):
  match h:
    case Tuple{Tuple{Tuple{+en, +sl}, Tuple{+sm, +ff}}, Tuple{Tuple{+sa, +hl}, Tuple{Tuple{+wh, +bk}, Tuple{+ep, Tuple{_, Tuple{_, Tuple{+y4, +y1}}}}}}}:
      +l = {1n+k : Nat}
      +nn = Gr.U(1n+k)
      +r = Le.room(vs, en)
      +vw = {K.p2.snd(Sw.Small(two), S.View.of(bs, l, two, v), Kb.view.of(l, two, nn, vs, bs, v, ws, ds, sa)) : S.View.of(bs, l, two, v)}
      +u = Is.Us(two, vs, v)
      +vu = {K.p2.fst(S.View.of(ds, l, two, u), Sc.Kept(Ln.Start(l, two), Sl.Slice.size(two), bs, ds, 0), Kb.end(l, two, nn, vs, bs, v, ws, ds, 0, sa)) : S.View.of(ds, l, two, u)}
      +d = Tk.Val(v, two, 17)
      +c = Tk.Val(u, two, 17)
      +ps = {[V.Cell{1n, 17, A.Num{d}}] : V.Cells()}
      +hd = {Ls.link(17, d, nn, vs, bs, two, Ls.At(l, two), ps, r, Ln.fine(two, sm), Ls.near(k, two, tn, vs, wh), (Tk.read(bs, two, l, v, 17n, 17, sm, vw, {==}, {==}, {==}), Unit{}), {==}) : {V.Num(G.M(G.K(17)), nn, vs, bs) == Some{d} : Maybe<&2, U32>}}
      +a = {Tk.val(ds, two, l, u, 17n, {==}, sm, vu) : S.Link.is(u, two, 17, c)}
      +l1 = {K.le.trans(1n+l, 2n+k, 64n, K.le.refl(2n+k), hl) : Gc.Le(1n+l, 64n)}
      +s0 = {Kb.slot(l, two, nn, vs, bs, v, ws, ds, l, 17n, c, sa, ff, l1, l1, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), Sw.link.slot(ds, l, two, u, 17n, c, Ln.fits(two, sm), vu, a)) : Bt.Slot.is(bs, two, l, 17n, c)}
      +s1 = {Sw.link.slot(bs, l, two, v, 17n, d, Ln.fits(two, sm), vw, Tk.val(bs, two, l, v, 17n, {==}, sm, vw)) : Bt.Slot.is(bs, two, l, 17n, d)}
      calm.of(k, two, ds, u, d, c, sm, vu, Rd.one(bs, two, l, 17n, d, c, s1, s0), Wy.does(1, nn, vs, bs, d, r, hd, y1), Wy.does(4, nn, vs, bs, d, r, hd, y4), a)

# Its entries
# -----------

def Bare(+vs: Xs()) -> Data:
  Gc.And(Bt.Vars.has(vs, G.Fc(), 0), Bt.Vars.has(vs, G.Ripe(), 0))

# x: the word in ds of the link q, and i is the variable of it
def bare.one(+two: Nat, +l: Nat, +ds: Mm.Buffers, +vs: Xs(), +v: Mm.Buffers, +u: Mm.Buffers, +j: Nat, +q: U32, +i: U32, +x: U32, +sm: Sw.Small(two), +r: L.Room(vs), +t: St.There(Kb.Six(two, vs), v), +vq: S.View.of(ds, l, two, Is.Us(two, vs, v)), +vu: S.View.of(ds, l, two, u), +ej: {Gr.U(j) == q : U32}, +ok: L.Yes(L.Ok(i)),
    +g: Fb.Got(Kb.Six(two, vs), v, two, q, T.D(vs, i)), +h: S.Link.is(u, two, q, x)) -> Bt.Vars.has(vs, i, x):
  +f = Ln.fits(two, sm)
  +a = {(%Equal.sym(U32, Gr.U(j), q, ej) : S.Link.is(Is.Us(two, vs, v), two, _, T.D(vs, i)); Is.link(two, vs, v, q, T.D(vs, i), T.D(vs, i), t, {==}, g)) : S.Link.is(Is.Us(two, vs, v), two, Gr.U(j), T.D(vs, i))}
  +c = {(%Equal.sym(U32, Gr.U(j), q, ej) : S.Link.is(u, two, _, x); h) : S.Link.is(u, two, Gr.U(j), x)}
  %Rd.one(ds, two, l, j, T.D(vs, i), x, Sw.link.slot(ds, l, two, Is.Us(two, vs, v), j, T.D(vs, i), f, vq, a), Sw.link.slot(ds, l, two, u, j, x, f, vu, c)) : Bt.Vars.has(vs, i, _)
  T.held(vs, i, r, ok)

# the state has no entry of the lane
def Free(+ds: Mm.Buffers, +two: Nat, +l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, u => Gc.And(Gc.And(S.View.of(ds, l, two, u), S.Control.is(u, 0, 0)), Gc.And(S.Link.is(u, two, 17, 0), Gc.And(S.Link.is(u, two, 44, 0), S.Link.is(u, two, 45, 0)))))

# LEMMA
def bare(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, h: Base(k, two, tn, b, e, vs, bs, v, ws, ds), f: Free(ds, two, 1n+k)) -> Bare(vs):
  match h f:
    case Tuple{Tuple{Tuple{+en, +sl}, Tuple{+sm, +ff}}, Tuple{Tuple{+sa, +hl}, _}} Tuple{+u, Tuple{Tuple{+vu, _}, Tuple{_, Tuple{+a, +c}}}}:
      +l = {1n+k : Nat}
      +nn = Gr.U(1n+k)
      +r = Le.room(vs, en)
      +vw = {K.p2.snd(Sw.Small(two), S.View.of(bs, l, two, v), Kb.view.of(l, two, nn, vs, bs, v, ws, ds, sa)) : S.View.of(bs, l, two, v)}
      +vq = {K.p2.fst(S.View.of(ds, l, two, Is.Us(two, vs, v)), Sc.Kept(Ln.Start(l, two), Sl.Slice.size(two), bs, ds, 0), Kb.end(l, two, nn, vs, bs, v, ws, ds, 0, sa)) : S.View.of(ds, l, two, Is.Us(two, vs, v))}
      +t = {Kb.there(two, vs, v, Kb.room(bs, two, l, v, sm, vw)) : St.There(Kb.Six(two, vs), v)}
      (bare.one(two, l, ds, vs, v, u, 44n, 44, G.Fc(), 0, sm, r, t, vq, vu, {==}, {==}, Fb.got.fc(two, vs, v), a), bare.one(two, l, ds, vs, v, u, 45n, 45, G.Ripe(), 0, sm, r, t, vq, vu, {==}, {==}, Fb.got.ripe(two, vs, v), c))

# LEMMA. What it does is 0
def zero(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, h: Base(k, two, tn, b, e, vs, bs, v, ws, ds), f: Free(ds, two, 1n+k)) -> Bt.Slot.is(bs, two, 1n+k, 17n, 0):
  match h f:
    case Tuple{Tuple{_, Tuple{+sm, +ff}}, Tuple{Tuple{+sa, +hl}, _}} Tuple{+u, Tuple{Tuple{+vu, _}, Tuple{+a, _}}}:
      Kb.slot(1n+k, two, Gr.U(1n+k), vs, bs, v, ws, ds, 1n+k, 17n, 0, sa, ff, hl, hl, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), Sw.link.slot(ds, 1n+k, two, u, 17n, 0, Ln.fits(two, sm), vu, a))

# LEMMA. Its status
def status(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, h: Base(k, two, tn, b, e, vs, bs, v, ws, ds), f: Free(ds, two, 1n+k)) -> S.Control.is(v, 0, 0):
  match h f:
    case Tuple{Tuple{_, Tuple{+sm, _}}, Tuple{Tuple{+sa, _}, _}} Tuple{+u, Tuple{Tuple{+vu, +su}, _}}:
      Kb.own(1n+k, two, Gr.U(1n+k), vs, bs, v, ws, ds, u, 0n, 0, sa, vu, K.le.lt(0n, Sl.Slice.size(two), {==}), Eb.not.reg(two, vs, 0n, K.p2.snd(Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Sc.Yes(Nu.fits(Nm.n30(), Sl.Slice.size(two))), sm), {==}), su)

# the lane 1 + k of the state is free, or it has a task, or it is at a dispatch before
def free.alt(+k: Nat, +two: Nat, +e: U32, +bs: Mm.Buffers, +ds: Mm.Buffers, +u: Mm.Buffers, +x: U32, +ep: Bt.Slot.is(bs, two, 1n+k, 47n, x), +eq: Bt.Slot.is(bs, two, 1n+k, 47n, e), +lt: S.Yes(U32.is_lt(x, e))) -> Empty:
  K.ff(Empty, (%Oh.lt.same(e) : {_ == True{} : Bool}; (%Rd.one(bs, two, 1n+k, 47n, x, e, ep, eq) : S.Yes(U32.is_lt(_, e)); lt)))

# LEMMA
def free(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Tasks(), +said: List<&2, Nat>, +cs: S.Cells, +p: U32, +n: U32, +c: U32, +et: {N.Prog.two(g) == two : Nat}, +h: Base(k, two, tn, b, e, vs, bs, v, ws, ds), +no: {S.Nats.has(S.Tasks.lanes(ts), 1n+k) == False{} : Bool},
    a: Rd.One(k, t, g, e, o, ts, said, cs, ds, p, n, c)) -> Free(ds, two, 1n+k):
  match h a:
    case Tuple{Tuple{_, Tuple{+sm, +ff}}, Tuple{Tuple{+sa, +hl}, Tuple{_, Tuple{+ep, _}}}} Tuple{+u, Tuple{Tuple{+vu, _}, Inl{Tuple{Tuple{+x, Tuple{+lk, +lt}}, _}}}}:
      +l1 = {K.le.trans(2n+k, 2n+k, 64n, K.le.refl(2n+k), hl) : Gc.Le(2n+k, 64n)}
      +sx = {Sw.link.slot(ds, 1n+k, two, u, 47n, x, Ln.fits(two, sm), (%et : S.View.of(ds, 1n+k, _, u); vu), (%et : S.Link.is(u, _, 47, x); lk)) : Bt.Slot.is(ds, two, 1n+k, 47n, x)}
      Empty.absurd(Free(ds, two, 1n+k), free.alt(k, two, e, bs, ds, u, x, Kb.slot(1n+k, two, Gr.U(1n+k), vs, bs, v, ws, ds, 1n+k, 47n, x, sa, ff, l1, l1, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), sx), ep, lt))
    case +h Tuple{+u, Tuple{Tuple{+vu, _}, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{Inl{+y}, _}}}}}}}:
      K.ft(Free(ds, two, 1n+k), Equal.trans(Bool, True{}, S.Nats.has(S.Tasks.lanes(ts), 1n+k), False{}, Equal.sym(Bool, S.Nats.has(S.Tasks.lanes(ts), 1n+k), True{}, y), no))
    case +h Tuple{+u, Tuple{Tuple{+vu, Tuple{+su, _}}, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{Inr{Inl{Tuple{+a1, Tuple{+a4, +a5}}}}, _}}}}}}}:
      (u, (((%et : S.View.of(ds, 1n+k, _, u); vu), su), ((%et : S.Link.is(u, _, 17, 0); a1), ((%et : S.Link.is(u, _, 44, 0); a4), (%et : S.Link.is(u, _, 45, 0); a5)))))
    case Tuple{Tuple{+h1, Tuple{+sm, +ff}}, +h2} Tuple{+u, Tuple{Tuple{+vu, _}, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{Inr{Inr{Tuple{+a4, _}}}, _}}}}}}}:
      Empty.absurd(Free(ds, two, 1n+k), Nn.never(ds, two, 1n+k, u, 4, sm, (%et : S.View.of(ds, 1n+k, _, u); vu), (%et : S.Link.is(u, _, 17, 4); a4), Inr{{==}}, calm(k, two, tn, b, e, vs, bs, v, ws, ds, ((h1, (sm, ff)), h2))))

# The board of the lane offers nothing
# ------------------------------------

# the lane l shows no offer in the bank b of ds
def Mute(+ds: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32) -> Data:
  Hp.Ex(U32, w => Gc.And(Bt.Slot.is(ds, two, l, Bt.Place(b, 0n), w), {As.Open(Bt.Counted(w, e)) == 0n : Nat}))

# or it was not there in the last dispatch
def Mutes(+ds: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +w0: Nat) -> Data:
  Gc.Alt({Nat.is_lt(l, w0) == False{} : Bool}, Mute(ds, two, l, b, e))

def mute.lane(+ds: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +ts: Tasks(), +no: {S.Tasks.offers(ts, l) == Nil{} : List<&2, Nat>}, h: Bs.Lane(l, e, ts, ds, two, b)) -> Mute(ds, two, l, b, e):
  match h:
    case Tuple{+x, Tuple{Tuple{+w, Tuple{+sl, +ex}}, +s}}:
      (w, (sl, (%ex : {As.Open(_) == 0n : Nat}; Lb.none(x, e, ts, ds, two, l, b, no, s))))

def mutes.lane(q: Bool, +ds: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +ts: Tasks(), +w0: Nat, +sm: Sw.Small(two), +eq: {Nat.is_lt(l, w0) == q : Bool}, +no: {S.Tasks.offers(ts, l) == Nil{} : List<&2, Nat>}, +bo: N.Boards.now(w0, ds, two, Me.Bit(b), e, ts)) -> Mutes(ds, two, l, b, e, w0):
  match q:
    case True{}:
      Inr{mute.lane(ds, two, l, b, e, ts, no, Bs.lane(l, e, ts, ds, two, b, Ln.fits(two, sm), Bs.at(w0, l, ds, two, Me.Bit(b), e, ts, bo, K.lt.le(l, w0, eq))))}
    case False{}:
      Inl{eq}

# in a stop
def mute.quiet(+ds: Mm.Buffers, +two: Nat, +l: Nat, b: Bool, +e: U32, +sm: Sw.Small(two), +h: N.Board.quiet(ds, two, Me.Bit(b), e, l), g: N.Board.quiet(ds, two, Me.Bit(b), e, l)) -> Mute(ds, two, l, b, e):
  match b g:
    case True{} Tuple{+u, Tuple{+vu, Tuple{+x, Tuple{+lk, _}}}}:
      +sl = {Sw.link.slot(ds, l, two, u, 114n, x, Ln.fits(two, sm), vu, lk) : Bt.Slot.is(ds, two, l, 114n, x)}
      (x, (sl, Rd.shut.one(ds, two, True{}, e, l, x, sm, sl, h)))
    case False{} Tuple{+u, Tuple{+vu, Tuple{+x, Tuple{+lk, _}}}}:
      +sl = {Sw.link.slot(ds, l, two, u, 109n, x, Ln.fits(two, sm), vu, lk) : Bt.Slot.is(ds, two, l, 109n, x)}
      (x, (sl, Rd.shut.one(ds, two, False{}, e, l, x, sm, sl, h)))

def mutes.quiet(q: Bool, +ds: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +w0: Nat, +sm: Sw.Small(two), +eq: {Nat.is_lt(l, w0) == q : Bool}, +bo: N.Boards.quiet(w0, ds, two, Me.Bit(b), e)) -> Mutes(ds, two, l, b, e, w0):
  match q:
    case True{}:
      +h = {Rd.quiet.at(w0, l, ds, two, Me.Bit(b), e, bo, K.lt.le(l, w0, eq)) : N.Board.quiet(ds, two, Me.Bit(b), e, l)}
      Inr{mute.quiet(ds, two, l, b, e, sm, h, h)}
    case False{}:
      Inl{eq}

def mute.back(+k: Nat, +two: Nat, +b: Bool, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+k, two, Gr.U(1n+k), vs, bs, v, ws, ds), +ff: Kb.Fits(two), +hl: Gc.Le(2n+k, 64n), h: Mute(ds, two, 1n+k, b, e)) -> Mute(bs, two, 1n+k, b, e):
  match h:
    case Tuple{+w, Tuple{+sl, +o}}:
      +z = {Ed.zero.free(b) : K.P2(Gc.Le(1n+Bt.Place(b, 0n), 128n), Kb.Free(Gr.U(Bt.Place(b, 0n))))}
      (w, (Kb.slot(1n+k, two, Gr.U(1n+k), vs, bs, v, ws, ds, 1n+k, Bt.Place(b, 0n), w, sa, ff, hl, hl, K.p2.fst(Gc.Le(1n+Bt.Place(b, 0n), 128n), Kb.Free(Gr.U(Bt.Place(b, 0n))), z), K.p2.snd(Gc.Le(1n+Bt.Place(b, 0n), 128n), Kb.Free(Gr.U(Bt.Place(b, 0n))), z), sl), o))

def open.in(+xs: Xs(), +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +sh: Bt.Shown(xs, 0n, bs, two, b, e), +lt: Gc.Le(1n+l, Len(xs)), h: Mute(bs, two, l, b, e)) -> {As.Open(Gr.Nth(l, xs)) == 0n : Nat}:
  match h:
    case Tuple{+w, Tuple{+sl, +o}}:
      %Lb.at.one(bs, two, b, e, l, Bt.Counted(w, e), Gr.Nth(l, xs), (w, (sl, {==})), (%K.add.zero(l) : Lb.At(bs, two, b, e, _, Gr.Nth(l, xs)); Lb.nth(xs, l, 0n, bs, two, b, e, sh, lt))) : {As.Open(_) == 0n : Nat}
      o

def open.at(q: Bool, +xs: Xs(), +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +w0: Nat, +eq: {Nat.is_lt(l, Len(xs)) == q : Bool}, +sh: Bt.Shown(xs, 0n, bs, two, b, e), +le: Gc.Le(Len(xs), w0), h: Mutes(bs, two, l, b, e, w0)) -> {As.Open(Gr.Nth(l, xs)) == 0n : Nat}:
  match q h:
    case False{} _:
      %Equal.sym(U32, Gr.Nth(l, xs), 0, Lb.past(xs, l, eq)) : {As.Open(_) == 0n : Nat}
      {==}
    case True{} Inl{+no}:
      K.ft({As.Open(Gr.Nth(l, xs)) == 0n : Nat}, Equal.trans(Bool, True{}, Nat.is_lt(l, w0), False{}, Equal.sym(Bool, Nat.is_lt(l, w0), True{}, K.le.lt(l, w0, K.le.trans(1n+l, Len(xs), w0, K.lt.le(l, Len(xs), eq), le))), no))
    case True{} Inr{+m}:
      open.in(xs, l, bs, two, b, e, sh, K.lt.le(l, Len(xs), eq), m)

# What it reads
# -------------

# as in Boarded
def Seen(+k: Nat, +two: Nat, +b: Bool, +e: U32, +w: Nat, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.Alt({La.Is(La.Sees(1n+k), Gr.U(1n+k), Me.St{vs, bs}) == False{} : Bool}, Hp.Ex(Xs(), xs => Gc.And(Bt.Shown(xs, 0n, bs, two, b, e), Gc.And({Len(xs) == Nat.min(w, w0) : Nat}, Bt.Board.read(vs, xs)))))

# its own board says nothing, or the boards that it read give it nothing
def Told(+k: Nat, +two: Nat, +b: Bool, +e: U32, +w: Nat, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, bw => Gc.And(Bt.Slot.is(bs, two, 1n+k, Bt.Place(b, 0n), bw), Gc.Alt({U32.and(bw, 29) == 0 : U32}, Hp.Ex(Xs(), xs => Gc.And(Gc.And(Bt.Shown(xs, 0n, bs, two, b, e), {Len(xs) == Nat.min(w, w0) : Nat}), Gc.And(Bt.Board.read(vs, xs), {Ew.Given(1n+k, xs) == False{} : Bool}))))))

def told.if(z: Bool, +k: Nat, +two: Nat, +b: Bool, +e: U32, +w: Nat, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +bw: U32, +h0: Gc.Le(w0, 64n), +hl: Gc.Le(2n+k, 64n), +ez: {U32.is_eq(U32.and(bw, 29), 0) == z : Bool}, +r: L.Room(vs), +kn: Bt.Knows(vs, bs, two, 1n+k, b, e), +hw: Bt.Slot.is(bs, two, 1n+k, Bt.Place(b, 0n), bw),
    +hv: {V.Num(G.Board(G.V(G.Me()), G.K(0)), Gr.U(1n+k), vs, bs) == Some{bw} : Maybe<&2, U32>}, +sh: Bt.Shown(xs, 0n, bs, two, b, e), +ln: {Len(xs) == Nat.min(w, w0) : Nat}, +br: Bt.Board.read(vs, xs), +sy: Wy.Says(Gr.U(1n+k), Me.St{vs, bs})) -> Told(k, two, b, e, w, w0, vs, bs):
  match z:
    case True{}:
      (bw, (hw, Inl{No.eq.of(U32.and(bw, 29), 0, ez)}))
    case False{}:
      +len = {K.le.trans(Len(xs), w0, 64n, (%Equal.sym(Nat, Len(xs), Nat.min(w, w0), ln) : Gc.Le(_, w0); Mx.min.r(w, w0)), h0) : Gc.Le(Len(xs), 64n)}
      (bw, (hw, Inr{(xs, ((sh, ln), (br, Wy.given(1n+k, vs, bs, xs, two, b, e, bw, r, len, K.le.lt(1n+k, 64n, hl), kn, br, hv, Lx.ne.zero(U32.and(bw, 29), ez), sy))))}))

def told.at(+k: Nat, +two: Nat, +b: Bool, +e: U32, +w: Nat, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers, +h0: Gc.Le(w0, 64n), +hl: Gc.Le(2n+k, 64n), +sl: Se.Small(1n+k), +r: L.Room(vs), +kn: Bt.Knows(vs, bs, two, 1n+k, b, e), +sy: Wy.Says(Gr.U(1n+k), Me.St{vs, bs}), s: Hp.Ex(U32, x => Bt.Slot.is(bs, two, 1n+k, Bt.Place(b, 0n), x)), h: Seen(k, two, b, e, w, w0, vs, bs)) -> Told(k, two, b, e, w, w0, vs, bs):
  match s h:
    case Tuple{+bw, +hw} Inl{+a}:
      (bw, (hw, Inl{Lx.bits(k, two, b, bw, vs, bs, r, Ot.board(vs, bs, 1n+k, two, b, bw, sl, r, Lo.own(vs, bs, two, 1n+k, b, e, kn), hw), a)}))
    case Tuple{+bw, +hw} Inr{Tuple{+xs, Tuple{+sh, Tuple{+ln, +br}}}}:
      told.if(U32.is_eq(U32.and(bw, 29), 0), k, two, b, e, w, w0, vs, bs, xs, bw, h0, hl, {==}, r, kn, hw, Ot.board(vs, bs, 1n+k, two, b, bw, sl, r, Lo.own(vs, bs, two, 1n+k, b, e, kn), hw), sh, ln, br, sy)

# LEMMA
def told(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +e: U32, +w: Nat, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +h0: Gc.Le(w0, 64n), h: Base(k, two, tn, b, e, vs, bs, v, ws, ds), +se: Seen(k, two, b, e, w, w0, vs, bs)) -> Told(k, two, b, e, w, w0, vs, bs):
  match h:
    case Tuple{Tuple{Tuple{+en, +sl}, Tuple{+sm, _}}, Tuple{Tuple{+sa, +hl}, Tuple{Tuple{+wh, +bk}, Tuple{+ep, +sy}}}}:
      +r = Le.room(vs, en)
      +vw = {K.p2.snd(Sw.Small(two), S.View.of(bs, 1n+k, two, v), Kb.view.of(1n+k, two, Gr.U(1n+k), vs, bs, v, ws, ds, sa)) : S.View.of(bs, 1n+k, two, v)}
      told.at(k, two, b, e, w, w0, vs, bs, h0, hl, sl, r, Lx.knows(k, two, tn, b, e, vs, bs, r, bk, ep, wh), sy, Sh.place(k, two, b, bs, v, sm, vw), se)

def heard(+k: Nat, +two: Nat, +b: Bool, +e: U32, +w: Nat, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers, h: Told(k, two, b, e, w, w0, vs, bs)) -> Nn.Heard(k, two, b, e, w, w0, bs):
  match h:
    case Tuple{+bw, Tuple{+hw, Inl{+z}}}:
      Inl{(bw, (z, hw))}
    case Tuple{_, Tuple{_, Inr{Tuple{+xs, Tuple{Tuple{+sh, +ln}, Tuple{_, +g}}}}}}:
      Inr{(xs, (sh, (ln, g)))}

def Board(+k: Nat, +two: Nat, +b: Bool, +e: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, bw => Hp.Ex(Xs(), xs => Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs)))

def mutes.back(+k: Nat, +two: Nat, +b: Bool, +e: U32, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+k, two, Gr.U(1n+k), vs, bs, v, ws, ds), +ff: Kb.Fits(two), +hl: Gc.Le(2n+k, 64n), h: Mutes(ds, two, 1n+k, b, e, w0)) -> Mutes(bs, two, 1n+k, b, e, w0):
  match h:
    case Inl{+a}:
      Inl{a}
    case Inr{+m}:
      Inr{mute.back(k, two, b, e, vs, bs, v, ws, ds, sa, ff, hl, m)}

# LEMMA
def board(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +e: U32, +w: Nat, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +h0: Gc.Le(w0, 64n), h: Base(k, two, tn, b, e, vs, bs, v, ws, ds), +mu: Mutes(ds, two, 1n+k, b, e, w0), t: Told(k, two, b, e, w, w0, vs, bs)) -> Board(k, two, b, e, vs, bs):
  match h t:
    case _ Tuple{+bw, Tuple{+hw, Inl{+z}}}:
      (bw, (Nil{}, (hw, Inl{z})))
    case Tuple{Tuple{_, Tuple{_, +ff}}, Tuple{Tuple{+sa, +hl}, Tuple{_, Tuple{+ep, _}}}} Tuple{+bw, Tuple{+hw, Inr{Tuple{+xs, Tuple{Tuple{+sh, +ln}, Tuple{+br, +g}}}}}}:
      +le = {(%Equal.sym(Nat, Len(xs), Nat.min(w, w0), ln) : Gc.Le(_, w0); Mx.min.r(w, w0)) : Gc.Le(Len(xs), w0)}
      (bw, (xs, (hw, Inr{((K.le.trans(Len(xs), w0, 64n, le, h0), K.le.lt(1n+k, 64n, hl)), ((ep, br), (sh, (Wy.goes(1n+k, xs, g), open.at(Nat.is_lt(1n+k, Len(xs)), xs, 1n+k, bs, two, b, e, w0, {==}, sh, le, mutes.back(k, two, b, e, w0, vs, bs, v, ws, ds, sa, ff, hl, mu))))))})))
