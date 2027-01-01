# What the lane saves after Show
# ==============================
#
# At the end the lane saves its variables (Ws of ./lanes_more_passed.bend). LEMMA sames: the words of the control, the entry and the join are the old ones. LEMMA tops: Fc is the count k of entries that the lane had seen, Ripe is the count c with the new ones, Spec is 0, Ready loses only bits.

import Base
import ./lanes_shows_again.bend as Ag
import ./lanes_shows_asked.bend as Ak
import ./lanes_atop.bend as At
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_shows_late.bend as La
import ../../Machine/proofs/lets.bend as Lt
import ../../Machine/impl.bend as Ma
import ./lanes_more_behind.bend as Mbh
import ./lanes_more_due.bend as Mdu
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_more_late.bend as Mla
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_passed.bend as Mpa
import ./lanes_more_sets.bend as Mss
import ./lanes_more_vars.bend as Mv
import ./lanes_more_news.bend as Ne
import ./lanes_note_run.bend as Nrx
import ./lanes_start_saved.bend as Ns
import ./lanes_records.bend as Rs
import ./lanes_state.bend as S
import ./lanes_show_code.bend as Shc
import ./lanes_steps.bend as T
import ./lanes_top.bend as Tp
import ../../Machine/proofs/top_twice.bend as Tw

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Of(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +us: Lt.Sets()) -> Data:
  Mv.Of(Mv.All(us, Mpa.Uw(es, two, vs, v, hp, bb, c)))

def of(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +us: Lt.Sets(), h: Mpa.Tops(es, two, vs, v, hp, bb, c, us)) -> Of(es, two, vs, v, hp, bb, c, us):
  ((+ok, +o), _) = h
  +p = Mdu.P(es, hp)
  Mv.all.of(us, Mpa.Uw(es, two, vs, v, hp, bb, c), ok, o, Mv.shown(es, Ak.Limit(v), Mdu.Q(two, vs, v, p), Ne.Ba(bb), p, Mdu.Tp(v), Mdu.Nb(two, vs, v), Gr.U(c)))

# the variable i is as it was
def Same(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +ws: Vs(), +us: Lt.Sets(), +i: U32) -> Data:
  {T.D(Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us), i) == T.D(ws, i) : U32}

def same(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +ws: Vs(), +us: Lt.Sets(), +i: U32, +rw: Lt.Room(ws), +o: Lt.Yes(Lt.Ok(i)), +n: {Bt.Numbers.has(Mv.Js(), i) == False{} : Bool}, +m: {Bt.Numbers.has(La.Late.vars(), i) == False{} : Bool}, +a: Of(es, two, vs, v, hp, bb, c, us)) -> Same(es, two, vs, v, hp, bb, c, ws, us, i):
  Ns.known(Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us), i, T.D(ws, i), Mv.stays(vs, ws, us, Mpa.Uw(es, two, vs, v, hp, bb, c), i, T.D(ws, i), rw, n, m, a, Mla.held(ws, ws, i, rw, o, {==})))

def Sames(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +ws: Vs(), +us: Lt.Sets()) -> Data:
  Gc.And(Gc.And(Same(es, two, vs, v, hp, bb, c, ws, us, Ma.Pc()), Gc.And(Same(es, two, vs, v, hp, bb, c, ws, us, Ma.Fp()), Gc.And(Same(es, two, vs, v, hp, bb, c, ws, us, Ma.Alt()), Gc.And(Same(es, two, vs, v, hp, bb, c, ws, us, Ma.Sp()), Same(es, two, vs, v, hp, bb, c, ws, us, Ma.Acc()))))), Gc.And(Same(es, two, vs, v, hp, bb, c, ws, us, G.Ent()), Same(es, two, vs, v, hp, bb, c, ws, us, G.Join())))

# LEMMA
def sames(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +ws: Vs(), +us: Lt.Sets(), +rw: Lt.Room(ws), +a: Of(es, two, vs, v, hp, bb, c, us)) -> Sames(es, two, vs, v, hp, bb, c, ws, us):
  ((same(es, two, vs, v, hp, bb, c, ws, us, Ma.Pc(), rw, {==}, {==}, {==}, a), (same(es, two, vs, v, hp, bb, c, ws, us, Ma.Fp(), rw, {==}, {==}, {==}, a), (same(es, two, vs, v, hp, bb, c, ws, us, Ma.Alt(), rw, {==}, {==}, {==}, a), (same(es, two, vs, v, hp, bb, c, ws, us, Ma.Sp(), rw, {==}, {==}, {==}, a), same(es, two, vs, v, hp, bb, c, ws, us, Ma.Acc(), rw, {==}, {==}, {==}, a))))),
    (same(es, two, vs, v, hp, bb, c, ws, us, G.Ent(), rw, {==}, {==}, {==}, a), same(es, two, vs, v, hp, bb, c, ws, us, G.Join(), rw, {==}, {==}, {==}, a)))

def Xs(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat) -> Vs():
  Mbh.Xs(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c))

def old(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +i: U32, +n: Mss.Dif(G.T(), i), +n0: Mss.Dif(G.U0(), i), +n1: Mss.Dif(G.Again(), i), +n2: Mss.Dif(G.Ripe(), i), +n3: Mss.Dif(G.Goes(), i)) -> {T.D(Xs(es, two, vs, v, hp, bb, c), i) == T.D(vs, i) : U32}:
  Mbh.same(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c), i, n, n0, n1, n2, n3)

# Show sets Ripe to the count
def ripe.is(+es: Rs.Ones(), +b: Bool, +q: Bool, +ba: U32, +p: U32, +tp: U32, +nb: U32, +x: U32, +vs: Vs(), +r: Lt.Room(vs)) -> Tw.Is(Ag.none(Lt.Puts(Mss.Us(es, b, q, ba, p, tp, nb, x), vs)), G.Ripe(), x):
  +u3 = Shc.Shown.vars(b, q, p, tp, nb, Rs.All.vars(es, ba, 0, Nil{}))
  +v3 = {Lt.Puts(u3, vs) : Vs()}
  +r3 = {Mss.room(u3, vs, r) : Lt.Room(v3)}
  Equal.trans(Mu(), Me.At(U32, Ag.none(Lt.Puts(Mss.Us(es, b, q, ba, p, tp, nb, x), vs)), G.Ripe(), 0), Me.At(U32, Lt.Puts(Mss.Us(es, b, q, ba, p, tp, nb, x), vs), G.Ripe(), 0), Some{x}, Mla.none.at(Lt.Puts(Mss.Us(es, b, q, ba, p, tp, nb, x), vs), G.Ripe(), {==}, {==}),
    Equal.trans(Mu(), Me.At(U32, Lt.Puts(Mss.Us(es, b, q, ba, p, tp, nb, x), vs), G.Ripe(), 0), Me.At(U32, Me.With(U32, v3, G.Ripe(), 0, x), G.Ripe(), 0), Some{x}, Lt.with.other(Me.With(U32, v3, G.Ripe(), 0, x), G.Again(), G.Ripe(), 0, 1, {==}), Lt.with.same(v3, G.Ripe(), 0, x, Lt.there(v3, G.Ripe(), r3, {==}))))

def ripe(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +rv: Lt.Room(vs)) -> {T.D(Xs(es, two, vs, v, hp, bb, c), G.Ripe()) == Gr.U(c) : U32}:
  +p = Mdu.P(es, hp)
  Ns.known(Xs(es, two, vs, v, hp, bb, c), G.Ripe(), Gr.U(c), ripe.is(es, Ak.Limit(v), Mdu.Q(two, vs, v, p), Ne.Ba(bb), p, Mdu.Tp(v), Mdu.Nb(two, vs, v), Gr.U(c), vs, rv))

def least(+c: Nat, +k: Nat, +hc: Gc.Le(c, 24n), +kc: Gc.Le(k, c)) -> {Tp.Min(Gr.U(c), Gr.U(k)) == Gr.U(k) : U32}:
  At.min(c, k, k, hc, Inl{({==}, kc)})

# the count that the lane had seen does not change
def seen(+ws: Vs(), +c: Nat, +k: Nat, +fc: U32, +ri: U32, +rd: U32, +hc: Gc.Le(c, 24n), +kc: Gc.Le(k, c), +e: {T.D(ws, G.Fc()) == Gr.U(k) : U32}, h: Mla.Late(ws, c, fc, ri, rd)) -> {Tp.Min(Gr.U(c), fc) == Gr.U(k) : U32}:
  match h:
    case Inl{Tuple{+a, _}}:
      Equal.trans(U32, Tp.Min(Gr.U(c), fc), T.D(ws, G.Fc()), Gr.U(k), Equal.sym(U32, T.D(ws, G.Fc()), Tp.Min(Gr.U(c), fc), At.held.is(ws, G.Fc(), Tp.Min(Gr.U(c), fc), a)), e)
    case Inr{Tuple{+a, _}}:
      +f = {Equal.trans(U32, fc, T.D(ws, G.Fc()), Gr.U(k), Equal.sym(U32, T.D(ws, G.Fc()), fc, At.held.is(ws, G.Fc(), fc, a)), e) : {fc == Gr.U(k) : U32}}
      %Equal.sym(U32, fc, Gr.U(k), f) : {Tp.Min(Gr.U(c), _) == Gr.U(k) : U32}
      least(c, k, hc, kc)

def Topped(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +ws: Vs(), +us: Lt.Sets(), +k: Nat) -> Data:
  Gc.And(Gc.And({T.D(Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us), G.Fc()) == Gr.U(k) : U32}, {T.D(Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us), G.Ripe()) == Gr.U(c) : U32}), Gc.And({T.D(Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us), G.Spec()) == 0 : U32}, {T.D(Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us), G.Ready()) == U32.and(T.D(vs, G.Ready()), Nrx.Mask(Gr.U(c))) : U32}))

def put(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +ws: Vs(), +us: Lt.Sets(), +i: U32, +x: U32, +z: U32, +rv: Lt.Room(vs), +rw: Lt.Room(ws), +o: Lt.Yes(Lt.Ok(i)), +e: {Lt.Look(Mv.Olds(vs), ws, i) == Some{T.D(vs, i)} : Mu()}, +a: Of(es, two, vs, v, hp, bb, c, us), +h: S.Vars.has(Lt.Puts(us, Xs(es, two, vs, v, hp, bb, c)), i, x), +xz: {x == z : U32}) -> {T.D(Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us), i) == z : U32}:
  Equal.trans(U32, T.D(Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us), i), x, z, Ns.known(Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us), i, x, Mv.top(vs, ws, us, Mpa.Uw(es, two, vs, v, hp, bb, c), i, x, rv, rw, o, e, a, h)), xz)

# LEMMA
def tops(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +ws: Vs(), +us: Lt.Sets(), +k: Nat, +rv: Lt.Room(vs), +rw: Lt.Room(ws), +hc: Gc.Le(c, 24n), +kc: Gc.Le(k, c), +e: {T.D(ws, G.Fc()) == Gr.U(k) : U32}, +la: Mla.Late(ws, c, T.D(vs, G.Fc()), T.D(vs, G.Ripe()), T.D(vs, G.Ready())), +t: Mpa.Tops(es, two, vs, v, hp, bb, c, us)) -> Topped(es, two, vs, v, hp, bb, c, ws, us, k):
  (_, ((+f, +r), (+s, +d))) = t
  +a = of(es, two, vs, v, hp, bb, c, us, t)
  +x = Xs(es, two, vs, v, hp, bb, c)
  ((put(es, two, vs, v, hp, bb, c, ws, us, G.Fc(), Tp.Min(Gr.U(c), T.D(x, G.Fc())), Gr.U(k), rv, rw, {==}, {==}, a, f, (%Equal.sym(U32, T.D(x, G.Fc()), T.D(vs, G.Fc()), old(es, two, vs, v, hp, bb, c, G.Fc(), {==}, {==}, {==}, {==}, {==})) : {Tp.Min(Gr.U(c), _) == Gr.U(k) : U32}; seen(ws, c, k, T.D(vs, G.Fc()), T.D(vs, G.Ripe()), T.D(vs, G.Ready()), hc, kc, e, la))),
      put(es, two, vs, v, hp, bb, c, ws, us, G.Ripe(), Tp.Min(Gr.U(c), T.D(x, G.Ripe())), Gr.U(c), rv, rw, {==}, {==}, a, r, (%Equal.sym(U32, T.D(x, G.Ripe()), Gr.U(c), ripe(es, two, vs, v, hp, bb, c, rv)) : {Tp.Min(Gr.U(c), _) == Gr.U(c) : U32}; least(c, c, hc, K.le.refl(c))))),
    (put(es, two, vs, v, hp, bb, c, ws, us, G.Spec(), 0, 0, rv, rw, {==}, {==}, a, s, {==}),
      put(es, two, vs, v, hp, bb, c, ws, us, G.Ready(), U32.and(T.D(x, G.Ready()), Nrx.Mask(Gr.U(c))), U32.and(T.D(vs, G.Ready()), Nrx.Mask(Gr.U(c))), rv, rw, {==}, {==}, a, d, Equal.cong(U32, U32, z => U32.and(z, Nrx.Mask(Gr.U(c))), T.D(x, G.Ready()), T.D(vs, G.Ready()), old(es, two, vs, v, hp, bb, c, G.Ready(), {==}, {==}, {==}, {==}, {==})))))
