# More that Show wants
# ====================
#
# Premises of LEMMA turn of ./lanes_shows_turn.bend, for the lane of ./lanes_more_call.bend.
#
#   says   the mode of the first lane, as Top uses it, is the mode of the saved state; a helper keeps nothing
#   far    the next nursery stands far up
#   fits   it is in the room of the lane
#   ons    the words of Show on the lane as it was at the start of the call
#   call   the call there

import Base
import ./lanes_shows_asked.bend as Ak
import ./lanes_atop.bend as At
import ./lanes_enter_state.bend as Ens
import ../../Machine/proofs/floats/add.bend as Fad
import ./lanes_shows_free.bend as Fe
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_holds.bend as H
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_shows_join.bend as Jo
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ./lanes_more_class.bend as Mcl
import ./lanes_more_call.bend as Mcx
import ./lanes_more_due.bend as Mdu
import ../../Shader/proofs/meaning.bend as Me
import ../../Model/shared/memory.bend as Mm
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_regs.bend as Mrg
import ./lanes_more_saves.bend as Msa
import ./lanes_more_stand.bend as Msd
import ./lanes_more_seen.bend as Mse
import ./lanes_more_shown.bend as Msh
import ./lanes_more_slots.bend as Msl
import ./lanes_more_view.bend as Mvi
import ./lanes_now.bend as N
import ./lanes_next_call.bend as Nc
import ./lanes_more_news.bend as Ne
import ./lanes_start_saved.bend as Ns
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_show_room.bend as Rm
import ./lanes_records.bend as Rs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ./lanes_shows_start.bend as Sa
import ./lanes_shows_base.bend as Sb
import ./lanes_sees.bend as Se
import ./lanes_shows_fits.bend as Sfi
import ../../Machine/proofs/group.bend as Sl
import ./lanes_saves_on.bend as So
import ./lanes_show_space.bend as Ss
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../Machine/proofs/stores.bend as St
import ./lanes_steps.bend as T
import ./lanes_topped_cap.bend as Tc
import ./lanes_topped.bend as Td2
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/writes.bend as W
import ./lanes_watch.bend as Wa

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

# The mode
# --------

def three(a: Bool, b: Bool, c: Bool) -> {Td2.Keep(U32.is_ne(U32.or(0, U32.or(Me.Bit(a), U32.or(Me.Bit(b), Me.Bit(c)))), 0)) == Bool.pick(Nat, a || (b || c), 0n, 24n) : Nat}:
  match a b c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def own(+m: U32) -> {Td2.Keep(Td2.Alone(0, m)) == Se.Cap.of(m) : Nat}:
  three(U32.is_eq(m, G.Mode.many()), U32.is_eq(m, G.Mode.stop()), U32.is_eq(m, G.Mode.new()))

def other(+i: Nat, +m: U32, +l63: Gc.Le(2n+i, 64n)) -> {Td2.Keep(Td2.Alone(Gr.U(1n+i), m)) == 0n : Nat}:
  Equal.cong(Bool, Nat, z => Td2.Keep(z), Td2.Alone(Gr.U(1n+i), m), True{}, Fad.or.nz.l(Gr.U(1n+i), U32.or(Me.Bit(U32.is_eq(m, G.Mode.many())), U32.or(Me.Bit(U32.is_eq(m, G.Mode.stop())), Me.Bit(U32.is_eq(m, G.Mode.new())))), Ens.not.first(i, l63)))

# the variable of the mode is the mode of the board
def Moded(l: Nat, +two: Nat, +vs: Vs(), +w: Bs()) -> Data:
  match l:
    case 0n:
      Hp.Ex(U32, m => Gc.And(Tw.Is(vs, G.Mode(), m), S.Link.is(w, two, G.At.mode(), m)))
    case 1n+_:
      Unit

def keep(+xs: Vs(), +me: U32, +m: U32, +x: Nat, +a: {T.D(xs, G.Me()) == me : U32}, +b: {T.D(xs, G.Mode()) == m : U32}, +e: {Td2.Keep(Td2.Alone(me, m)) == x : Nat}) -> {At.Keep(xs) == x : Nat}:
  %e : {At.Keep(xs) == _ : Nat}
  %a : {At.Keep(xs) == Td2.Keep(Td2.Alone(_, m)) : Nat}
  %b : {At.Keep(xs) == Td2.Keep(Td2.Alone(T.D(xs, G.Me()), _)) : Nat}
  {==}

# LEMMA
def says(l: Nat, +es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +w: Bs(), +lj: Gc.Le(1n+l, 64n), +em: {T.D(vs, G.Me()) == Gr.U(l) : U32}, h: Moded(l, two, vs, w)) -> Tc.Says(l, At.Keep(Msa.Xs(es, two, vs, v, hp, bb, c)), w, two):
  match l h:
    case 0n Tuple{+m, Tuple{+a, +b}}:
      (m, (b, keep(Msa.Xs(es, two, vs, v, hp, bb, c), 0, m, Se.Cap.of(m), Equal.trans(U32, T.D(Msa.Xs(es, two, vs, v, hp, bb, c), G.Me()), T.D(vs, G.Me()), 0, Msa.old(es, two, vs, v, hp, bb, c, G.Me(), {==}, {==}, {==}, {==}, {==}), em), Equal.trans(U32, T.D(Msa.Xs(es, two, vs, v, hp, bb, c), G.Mode()), T.D(vs, G.Mode()), m, Msa.old(es, two, vs, v, hp, bb, c, G.Mode(), {==}, {==}, {==}, {==}, {==}), Ns.known(vs, G.Mode(), m, a)), own(m))))
    case 1n++i _:
      keep(Msa.Xs(es, two, vs, v, hp, bb, c), Gr.U(1n+i), T.D(vs, G.Mode()), 0n, Equal.trans(U32, T.D(Msa.Xs(es, two, vs, v, hp, bb, c), G.Me()), T.D(vs, G.Me()), Gr.U(1n+i), Msa.old(es, two, vs, v, hp, bb, c, G.Me(), {==}, {==}, {==}, {==}, {==}), em), Msa.old(es, two, vs, v, hp, bb, c, G.Mode(), {==}, {==}, {==}, {==}, {==}), other(i, T.D(vs, G.Mode()), lj))

def keep.le(b: Bool) -> Gc.Le(Td2.Keep(b), 24n):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# LEMMA
def keep.most(+xs: Vs()) -> Gc.Le(At.Keep(xs), 24n):
  keep.le(Td2.Alone(T.D(xs, G.Me()), T.D(xs, G.Mode())))

# The next nursery
# ----------------

# LEMMA
def far(+nb: U32, +np: Nat, +o: Nat, h: Rm.Nursery(nb, np)) -> Gc.Le(64n, Ss.Far(np, o)):
  (_, (_, (_, (+a, _)))) = h
  K.le.trans(64n, Mn.W(np), Ss.Far(np, o), Mrg.whole64(np, a), K.le.add(Mn.W(np), o))

def fits.own(+two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +ne: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +pu: Nat, +pa: Nat, +em: {Mdu.M(vs) == 0 : U32}, +r: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en), +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +so: Mcl.Some(two, vs, v), +nu: Mcx.Nums(Ak.Limit(v), ne, start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en), h: Mse.Pu(u, v, en, pu, pa)) ->
  Fe.Fits(Mdu.Q(two, vs, v, S.Bytes(ne)), Mdu.Gq(two, vs, v, S.Bytes(ne)), 0n, Ss.At(Ak.Limit(v), tp, ne), en, Mcl.Np(two, vs, v)):
  ((_, ((+nne, _), (+ntp, +nen))), _) = nu
  ((_, (_, (+hpa, _))), (_, +e34)) = h
  +sa = {Mcx.says(two, vs, v, 0, Gr.U(pa), ne, start, lim, Ne.Base(bb), hp, lr, tp, en, em, e34, r, yes) : Mcx.Says(two, vs, v, 0, Gr.U(pa), ne, start, lim, hp, lr, tp, en)}
  Sfi.first(Ak.Limit(v), Mdu.Q(two, vs, v, S.Bytes(ne)), Mdu.Gq(two, vs, v, S.Bytes(ne)), Mdu.Tq(two, vs, v, S.Bytes(ne)), Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), Ak.Link(two, v, G.At.need()), Ak.Link(two, v, G.At.short()), ne, lr, tp, en, pa, start, lim, Mcl.Np(two, vs, v), Mdu.Nb(two, vs, v), Mcl.nursery(two, vs, v, so), ntp, nne, nen, hpa, Wa.fst(Mcx.Ans(two, vs, v, 0, Gr.U(pa), ne, lr, start, lim, tp, en), Mcx.Rm1(two, vs, v, 0, Gr.U(pa), S.Bytes(hp), S.Bytes(start), S.Bytes(lim), S.Bytes(tp), S.Bytes(en)), sa))

def fits.other(+i: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +ne: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +lj: Gc.Le(2n+i, 64n), +em: {Mdu.M(vs) == Gr.U(1n+i) : U32}, +r: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en), +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +so: Mcl.Some(two, vs, v), +nu: Mcx.Nums(Ak.Limit(v), ne, start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en), +e34: {Ak.Reg(v, 34) == 0 : U32}) ->
  Fe.Fits(Mdu.Q(two, vs, v, S.Bytes(ne)), Mdu.Gq(two, vs, v, S.Bytes(ne)), 1n+i, Ss.At(Ak.Limit(v), tp, ne), en, Mcl.Np(two, vs, v)):
  ((_, (_, (_, +nen))), (_, (_, (+oe, _)))) = nu
  +sa = {Mcx.says(two, vs, v, Gr.U(1n+i), 0, ne, start, lim, Ne.Base(bb), hp, lr, tp, en, em, e34, r, yes) : Mcx.Says(two, vs, v, Gr.U(1n+i), 0, ne, start, lim, hp, lr, tp, en)}
  Sfi.helper(Ak.Limit(v), Mdu.Q(two, vs, v, S.Bytes(ne)), Mdu.Gq(two, vs, v, S.Bytes(ne)), Mdu.Tq(two, vs, v, S.Bytes(ne)), Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), i, Gr.U(1n+i), Ak.Link(two, v, G.At.need()), Ak.Link(two, v, G.At.short()), ne, lr, tp, en, start, lim, Mcl.Np(two, vs, v), Mdu.Nb(two, vs, v), Mcl.nursery(two, vs, v, so), nen, Mcx.far.me(i, lj), oe, Wa.fst(Mcx.Ans(two, vs, v, Gr.U(1n+i), 0, ne, lr, start, lim, tp, en), Mcx.Rm1(two, vs, v, Gr.U(1n+i), 0, S.Bytes(hp), S.Bytes(start), S.Bytes(lim), S.Bytes(tp), S.Bytes(en)), sa))

# LEMMA
def fits(l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +ne: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +lj: Gc.Le(1n+l, 64n), +em: {Mdu.M(vs) == Gr.U(l) : U32}, +r: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en), +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +so: Mcl.Some(two, vs, v), +nu: Mcx.Nums(Ak.Limit(v), ne, start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en), h: Mse.End(l, u, v, en)) ->
  Fe.Fits(Mdu.Q(two, vs, v, S.Bytes(ne)), Mdu.Gq(two, vs, v, S.Bytes(ne)), l, Ss.At(Ak.Limit(v), tp, ne), en, Mcl.Np(two, vs, v)):
  match l h:
    case 0n Tuple{+pu, Tuple{+pa, +h}}:
      fits.own(two, vs, v, u, ne, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, pu, pa, em, r, yes, so, nu, h)
    case 1n++i Tuple{_, +e34}:
      fits.other(i, two, vs, v, ne, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, lj, em, r, yes, so, nu, e34)

# The start of the call
# ---------------------

def there(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +hp: Nat, +tp: Nat, +start: Nat, +lim: Nat, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(u, q), +sz: So.Sized(two, u), +ln: {Nat.is_eq(List.length(&2, Rs.One, es), 8n) == True{} : Bool}, +h48: Gc.Le(Nat.add(48n, hp), Mn.T(13n, q))) -> St.There(Mvi.Hb(es, two, vs, v, hp, tp, start, lim), u):
  +p = Mdu.P(es, hp)
  Jo.there(es, Ak.Limit(v), Mdu.Q(two, vs, v, p), Mdu.Gq(two, vs, v, p), Mdu.Tq(two, vs, v, p), Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), Mdu.Nb(two, vs, v), Nil{}, u, q, fq, pg, Ak.places(two, u, sz), Msl.slots(es, two, u, hp, q, sz, ln, h48), Unit{})

# LEMMA
def ons(+l: Nat, +es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +w: Bs(), +hp: Nat, +tp: Nat, +start: Nat, +lim: Nat, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(u, q), +sz: So.Sized(two, u), +ln: {Nat.is_eq(List.length(&2, Rs.One, es), 8n) == True{} : Bool}, +h48: Gc.Le(Nat.add(48n, hp), Mn.T(13n, q)), +in: N.Calls.in(u, two), +se: Nc.Seen(l, two, u, w), +tw: St.There(Mvi.Hb(es, two, vs, v, hp, tp, start, lim), w)) ->
  Gc.And(N.Calls.in(St.After(Mvi.Hb(es, two, vs, v, hp, tp, start, lim), u), two), Gc.And(Nc.Seen(l, two, St.After(Mvi.Hb(es, two, vs, v, hp, tp, start, lim), u), St.After(Mvi.Hb(es, two, vs, v, hp, tp, start, lim), w)), Wa.Pages(St.After(Mvi.Hb(es, two, vs, v, hp, tp, start, lim), u), q))):
  +p = Mdu.P(es, hp)
  +h = {Mvi.Hb(es, two, vs, v, hp, tp, start, lim) : St.Stores()}
  +tu = {there(es, two, vs, v, u, hp, tp, start, lim, q, fq, pg, sz, ln, h48) : St.There(h, u)}
  (Sa.scan.in(es, Ak.Limit(v), Mdu.Q(two, vs, v, p), Mdu.Gq(two, vs, v, p), Mdu.Tq(two, vs, v, p), Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), two, hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), Mdu.Nb(two, vs, v), Nil{}, u, So.links.of(two, u, sz), Msh.most(es, ln), tu, Unit{}, in),
    (Sb.sees(l, two, h, u, w, tu, tw, se), Equal.trans(Mu(), W.Size(St.After(h, u), 1), W.Size(u, 1), Some{U32.mul(U32.from_nat(q), 16384)}, St.after.size(h, u, 1, tu), pg)))

# LEMMA
def call(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +c: Ssp.Call, +w: Nt.Wd, +x: S.Cpu, +m: H.Mem(), +shown: H.Spots(), +rs: Rs.Ones(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +q: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +lj: Gc.Le(1n+l, 64n), +em: {Mdu.M(vs) == Gr.U(l) : U32}, +b0: Mcx.Base.of(l, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), +nu: Mcx.Nums(Ak.Limit(v), Mcx.Dif(rs, hp), start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en), +r: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en), +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +h: N.Call.at(n, ms, top, l, c, w, x, u, S.Cells{m, shown, notes, ss}, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds)), +e: Mse.End(l, u, v, en)) ->
  Mcx.Shows(l, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes2, ss2, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, S.Bytes(tp), S.Bytes(start), S.Bytes(lim)):
  Mcx.either(l, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes, ss, notes2, ss2, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, lj, em, b0, nu, r, yes, h, e)
