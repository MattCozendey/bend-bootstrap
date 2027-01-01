import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_echo_touched.bend as Nb
import ./lanes_idle_none.bend as Nn
import ./lanes_idle_state.bend as Is
import ./lanes_kept_back.bend as Kb
import ./lanes_left_shared.bend as Sh
import ./lanes_left_which.bend as Lh
import ./lanes_now.bend as N
import ./lanes_reads.bend as Rd
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wz

# A lane with nothing to do, in each state
# ========================================
#
# From N.Within of the state to what the pass of such a lane takes: it has no task (when the cells stand), no entries, and its board (LEMMAs on, off and stop). bs, vs and ds are those of ./lanes_idle_state.bend.

def Xs() -> Data:
  List<&2, U32>

def Tasks() -> Data:
  List<&2, S.Task>

def T(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat) -> N.Turn:
  N.Turn{g, q, s, Me.Bit(c), e, wd}

def no.or(a: Bool, +b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> K.P2({a == False{} : Bool}, {b == False{} : Bool}):
  match a:
    case True{}:
      K.ft(K.P2({True{} == False{} : Bool}, {b == False{} : Bool}), h)
    case False{}:
      ({==}, h)

def offers.runs(q: Bool, +l: Nat, +m: Nat, +ys: List<&2, Nat>, +eq: {Nat.is_eq(m, l) == q : Bool}, +h: {Nat.is_eq(l, m) == False{} : Bool}) -> {Bool.pick(List<&2, Nat>, q, ys, Nil{}) == Nil{} : List<&2, Nat>}:
  match q:
    case True{}:
      K.ft({ys == Nil{} : List<&2, Nat>}, Equal.trans(Bool, True{}, Nat.is_eq(l, l), False{}, Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)), (%K.eq.nat(m, l, eq) : {Nat.is_eq(l, _) == False{} : Bool}; h)))
    case False{}:
      {==}

# a lane without a task offers nothing
def offers.none(ts: Tasks(), +l: Nat, h: {S.Nats.has(S.Tasks.lanes(ts), l) == False{} : Bool}) -> {S.Tasks.offers(ts, l) == Nil{} : List<&2, Nat>}:
  match ts h:
    case Nil{} _:
      {==}
    case Con{S.Task{_, S.Hand.runs{+m}, _, +es}, +rest} +h:
      +z = {no.or(Nat.is_eq(l, m), S.Nats.has(S.Tasks.lanes(rest), l), h) : K.P2({Nat.is_eq(l, m) == False{} : Bool}, {S.Nats.has(S.Tasks.lanes(rest), l) == False{} : Bool})}
      %Equal.sym(List<&2, Nat>, Bool.pick(List<&2, Nat>, Nat.is_eq(m, l), S.Entries.open(es), Nil{}), Nil{}, offers.runs(Nat.is_eq(m, l), l, m, S.Entries.open(es), {==}, K.p2.fst({Nat.is_eq(l, m) == False{} : Bool}, {S.Nats.has(S.Tasks.lanes(rest), l) == False{} : Bool}, z))) : {List.append(&2, Nat, _, S.Tasks.offers(rest, l)) == Nil{} : List<&2, Nat>}
      offers.none(rest, l, K.p2.snd({Nat.is_eq(l, m) == False{} : Bool}, {S.Nats.has(S.Tasks.lanes(rest), l) == False{} : Bool}, z))
    case Con{S.Task{_, S.Hand.leaves{+m}, _, _}, +rest} +h:
      offers.none(rest, l, K.p2.snd({Nat.is_eq(l, m) == False{} : Bool}, {S.Nats.has(S.Tasks.lanes(rest), l) == False{} : Bool}, no.or(Nat.is_eq(l, m), S.Nats.has(S.Tasks.lanes(rest), l), h)))
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest} h:
      offers.none(rest, l, h)
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest} h:
      offers.none(rest, l, h)

# What follows
# ------------

# v: what the lane sees in bs
def Rest(+k: Nat, +two: Nat, +b: Bool, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Is.Bare(vs), Gc.And(Is.Board(k, two, b, e, vs, bs), Gc.And(Bt.Slot.is(bs, two, 1n+k, 17n, 0), S.Control.is(v, 0, 0))))

def small(+w0: Nat, +h0: Gc.Le(w0, 64n)) -> Gc.Le(U32.to_nat(Gr.U(w0)), w0):
  %Equal.sym(Nat, U32.to_nat(Gr.U(w0)), w0, Nb.number(w0, Nu.fits.le(Nm.n32(), w0, 64n, h0, {==}))) : Gc.Le(_, w0)
  K.le.refl(w0)

def width(+two: Nat, +r: U32, +w0: Nat, +m: U32, +ds: Mm.Buffers, +h0: Gc.Le(w0, 64n), h: Gc.Alt(Gc.And({U32.is_eq(m, G.Mode.many()) == False{} : Bool}, Hp.Ex(U32, x => Gc.And(S.Link.is(ds, two, U32.add(G.At.width(), r), x), Gc.Le(U32.to_nat(x), w0)))), S.Link.is(ds, two, U32.add(G.At.width(), r), Gr.U(w0)))) -> Nn.Wide(ds, two, r, w0):
  match h:
    case Inl{Tuple{_, +z}}:
      z
    case Inr{+a}:
      (Gr.U(w0), (a, small(w0, h0)))

def wide(+two: Nat, +r: U32, +e: U32, +w0: Nat, +ds: Mm.Buffers, +h0: Gc.Le(w0, 64n), h: Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, d => N.Firsts(ds, two, r, e, w0, m, p, k, d)))))) -> Nn.Wide(ds, two, r, w0):
  match h:
    case Tuple{+m, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}}:
      width(two, r, w0, m, ds, h0, a)

def deaf(+k: Nat, +two: Nat, +tn: U32, +c: Bool, +e: U32, +w: Nat, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +h0: Gc.Le(w0, 64n), h: Is.Base(k, two, tn, Bool.not(c), e, vs, bs, v, ws, ds), +wi: Nn.Wide(ds, two, N.Other(Me.Bit(c)), w0), +t: Is.Told(k, two, Bool.not(c), e, w, w0, vs, bs)) -> Nn.Deaf(k, two, Me.Bit(c), e, w, w0, vs, bs, v, ws, ds):
  match h:
    case Tuple{Tuple{_, Tuple{_, +ff}}, Tuple{Tuple{+sa, +hl}, _}}:
      ((sa, (ff, (hl, h0))), (wi, (%Equal.sym(Bool, U32.is_eq(N.Other(Me.Bit(c)), 1), Bool.not(c), Sh.is.one(c)) : Nn.Heard(k, two, _, e, w, w0, bs); Is.heard(k, two, Bool.not(c), e, w, w0, vs, bs, t))))

def small.of(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, h: Is.Base(k, two, tn, b, e, vs, bs, v, ws, ds)) -> Gc.And(Sw.Small(two), Gc.Le(1n+k, 63n)):
  match h:
    case Tuple{Tuple{_, Tuple{+sm, _}}, Tuple{Tuple{_, +hl}, _}}:
      (sm, hl)

# Where the cells stand. us: the tasks of which the state speaks
# --------------------------------------------------------------

# LEMMA
def stands(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +tn: U32, +a: S.All, +us: Tasks(), +cl: S.Cells, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +p: U32, +n: U32, +d: U32, +hw: Gc.Le(2n+k, wd), +h0: Gc.Le(w0, 64n), +h: Is.Base(k, N.Prog.two(g), tn, Bool.not(c), e, vs, bs, v, ws, ds), +se: Is.Seen(k, N.Prog.two(g), Bool.not(c), e, wd, w0, vs, bs),
    sz: Gc.And(Sw.Small(N.Prog.two(g)), Gc.Le(1n+k, 63n)), pt: Gc.Alt({us == N.All.tasks(a) : Tasks()}, {us == S.Tasks.rest(N.All.tasks(a)) : Tasks()}), oth: N.Others.now.far(ix, T(g, q, s, c, e, wd), 1n+k, a, us, cl, ds, p, n, d), rd: N.Read.now(T(g, q, s, c, e, wd), 1n+k, w0, N.All.tasks(a), ds)) -> Gc.And(Nn.Both(N.All.tasks(a), k), Rest(k, N.Prog.two(g), Bool.not(c), e, vs, bs, v)):
  match sz oth rd:
    case Tuple{+sm, +l63} Tuple{Tuple{_, Tuple{_, +on}}, Tuple{+ta, Tuple{_, Tuple{_, Tuple{_, +la}}}}} Tuple{_, Tuple{+fi, Tuple{+ts0, Tuple{+bo, +sa}}}}:
      +two = N.Prog.two(g)
      +ts = N.All.tasks(a)
      +said = S.Said.ids(N.All.said(a))
      +r = N.Other(Me.Bit(c))
      +b = Bool.not(c)
      +to = {Is.told(k, two, tn, b, e, wd, w0, vs, bs, v, ws, ds, h0, h, se) : Is.Told(k, two, b, e, wd, w0, vs, bs)}
      +df = deaf(k, two, tn, c, e, wd, w0, vs, bs, v, ws, ds, h0, h, wide(two, r, e, w0, ds, h0, fi), to)
      +bt = {Nn.none(us, ix, g, q, s, c, e, wd, 1n+k, said, cl, k, w0, vs, bs, v, ws, ds, sm, Is.calm(k, two, tn, b, e, vs, bs, v, ws, ds, h), df, a, pt, on, ta) : Nn.Both(ts, k)}
      +no = {K.p2.fst({S.Nats.has(S.Tasks.lanes(ts), 1n+k) == False{} : Bool}, {S.Nats.has(S.Tasks.lanes(S.Tasks.rest(ts)), 1n+k) == False{} : Bool}, bt) : {S.Nats.has(S.Tasks.lanes(ts), 1n+k) == False{} : Bool}}
      +fr = Is.free(k, two, tn, b, vs, bs, v, ws, ds, T(g, q, s, c, e, wd), g, e, 1n+k, ts, said, cl, p, n, d, {==}, h, no, Rd.lane.at(63n, k, T(g, q, s, c, e, wd), g, e, 1n+k, ts, said, cl, ds, p, n, d, la, l63))
      +n0 = {Equal.trans(List<&2, Nat>, S.Tasks.offers(ts0, 1n+k), S.Tasks.offers(ts, 1n+k), Nil{}, Sh.same.first(Nat.sub(wd, 2n+k), k, wd, ts0, ts, Sh.less(wd, 1n+k, hw), sa), offers.none(ts, 1n+k, no)) : {S.Tasks.offers(ts0, 1n+k) == Nil{} : List<&2, Nat>}}
      +mu = {Is.mutes.lane(Nat.is_lt(1n+k, w0), ds, two, 1n+k, b, e, ts0, w0, sm, {==}, n0, (%Equal.sym(U32, Me.Bit(b), r, Lh.turn(c)) : N.Boards.now(w0, ds, two, _, e, ts0); bo)) : Is.Mutes(ds, two, 1n+k, b, e, w0)}
      (bt, (Is.bare(k, two, tn, b, e, vs, bs, v, ws, ds, h, fr), (Is.board(k, two, tn, b, e, wd, w0, vs, bs, v, ws, ds, h0, h, mu, to), (Is.zero(k, two, tn, b, e, vs, bs, v, ws, ds, h, fr), Is.status(k, two, tn, b, e, vs, bs, v, ws, ds, h, fr)))))

# In a stop
# ---------

# LEMMA
def stop(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +tn: U32, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +h0: Gc.Le(w0, 64n), +h: Is.Base(k, N.Prog.two(g), tn, Bool.not(c), e, vs, bs, v, ws, ds), +se: Is.Seen(k, N.Prog.two(g), Bool.not(c), e, wd, w0, vs, bs),
    sz: Gc.And(Sw.Small(N.Prog.two(g)), Gc.Le(1n+k, 63n)), st: N.Mid.stop.far(ix, T(g, q, s, c, e, wd), 1n+k, w0, a, ds)) -> Rest(k, N.Prog.two(g), Bool.not(c), e, vs, bs, v):
  match sz st:
    case Tuple{+sm, +l63} Tuple{Tuple{_, Tuple{+la, _}}, Tuple{Tuple{_, +qt}, _}}:
      +two = N.Prog.two(g)
      +b = Bool.not(c)
      +to = {Is.told(k, two, tn, b, e, wd, w0, vs, bs, v, ws, ds, h0, h, se) : Is.Told(k, two, b, e, wd, w0, vs, bs)}
      +ce = {S.Cells{Nil{}, Nil{}, Nil{}, Nil{}} : S.Cells}
      +fr = Is.free(k, two, tn, b, vs, bs, v, ws, ds, T(g, q, s, c, e, wd), g, e, 1n+k, Nil{}, Nil{}, ce, 0, 0, 0, {==}, h, {==}, Rd.lane.at(63n, k, T(g, q, s, c, e, wd), g, e, 1n+k, Nil{}, Nil{}, ce, ds, 0, 0, 0, la, l63))
      +mu = {Is.mutes.quiet(Nat.is_lt(1n+k, w0), ds, two, 1n+k, b, e, w0, sm, {==}, (%Equal.sym(U32, Me.Bit(b), N.Other(Me.Bit(c)), Lh.turn(c)) : N.Boards.quiet(w0, ds, two, _, e); qt)) : Is.Mutes(ds, two, 1n+k, b, e, w0)}
      (Is.bare(k, two, tn, b, e, vs, bs, v, ws, ds, h, fr), (Is.board(k, two, tn, b, e, wd, w0, vs, bs, v, ws, ds, h0, h, mu, to), (Is.zero(k, two, tn, b, e, vs, bs, v, ws, ds, h, fr), Is.status(k, two, tn, b, e, vs, bs, v, ws, ds, h, fr))))

# As ./lanes_stay_ways.bend names the states
# ------------------------------------------

# what it has in all of them. wc: the cells, and there are none in a stop
def Has(wc: Wz.Cells(), +a: S.All, +k: Nat) -> Data:
  match wc:
    case None{}:
      Unit
    case Some{_}:
      Nn.Both(N.All.tasks(a), k)

# LEMMA
def mid(wc: Wz.Cells(), +j: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +tn: U32, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +hw: Gc.Le(2n+k, wd), +h0: Gc.Le(w0, 64n), +h: Is.Base(k, N.Prog.two(g), tn, Bool.not(c), e, vs, bs, v, ws, ds), +se: Is.Seen(k, N.Prog.two(g), Bool.not(c), e, wd, w0, vs, bs),
    m: Wz.Mid.cells(wc, Some{j}, T(g, q, s, c, e, wd), 1n+k, w0, a, ds)) -> Gc.And(Has(wc, a, k), Rest(k, N.Prog.two(g), Bool.not(c), e, vs, bs, v)):
  match wc m:
    case None{} m:
      (Unit{}, stop(Some{j}, g, q, s, c, e, wd, k, w0, tn, a, vs, bs, v, ws, ds, h0, h, se, small.of(k, N.Prog.two(g), tn, Bool.not(c), e, vs, bs, v, ws, ds, h), m))
    case Some{+cl} Inl{Tuple{_, Tuple{+p, Tuple{+n, Tuple{+d, Tuple{Tuple{+oth, _}, Tuple{Tuple{+rd, _}, _}}}}}}}:
      stands(Some{j}, g, q, s, c, e, wd, k, w0, tn, a, N.All.tasks(a), cl, vs, bs, v, ws, ds, p, n, d, hw, h0, h, se, small.of(k, N.Prog.two(g), tn, Bool.not(c), e, vs, bs, v, ws, ds, h), Inl{{==}}, oth, rd)
    case Some{+cl} Inr{Tuple{+p, Tuple{+n, Tuple{+d, Tuple{_, Tuple{+oth, Tuple{_, Tuple{Tuple{+rd, _}, _}}}}}}}}:
      stands(None{}, g, q, s, c, e, wd, k, w0, tn, a, S.Tasks.rest(N.All.tasks(a)), cl, vs, bs, v, ws, ds, p, n, d, hw, h0, h, se, small.of(k, N.Prog.two(g), tn, Bool.not(c), e, vs, bs, v, ws, ds, h), Inr{{==}}, oth, rd)
