# Place.law, from a smaller Past.law
# ===================================
#
# Past.law of ./lanes_place_law.bend speaks of each lane, also of the first one in a stop, where no clause of the state names Join. Place.law asks it only of a lane that works for an offer: LAW place.law, from Lent.law. LEMMA smaller: Past.law gives Lent.law.

import Base
import ../../../../Shared/proofs/numop.bend as Nop
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/lets.bend as Le
import ./lanes_fail_writes.bend as Fw
import ./lanes_fails_law.bend as Fa
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_place_lane.bend as Pl
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_fails.bend as Tf
import ./lanes_place_law.bend as Pw

def Vs() -> Data:
  List<&2, U32>

# LAW, open: Past.law of ./lanes_place_law.bend for a lane that works for an offer
def Lent.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> M.Right(L.Here.t(h)) -> Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))) -> L.Works(h, x) -> @+m: Me.St -> Fa.Headed(h, x, m) -> Fa.Lent(C.St.vs(m)) -> @+j: U32 -> L.Var(x, G.Join(), j) -> {U32.is_eq(j, 0) == False{} : Bool} ->
    S.Vars.has(C.St.vs(m), Ma.Code(), Fw.Goto()) -> @+z: U32 -> S.Vars.has(C.St.vs(m), Ma.XHi(), z) -> {U32.is_eq(z, 1920) == False{} : Bool} -> Pw.Past(C.St.vs(m)) & (M.Right(L.Here.t(h)) & L.Works(h, x))

def joins(past: Lent.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, right: M.Right(L.Here.t(h)), +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), wk: L.Works(h, Me.St{vs, bs}), +xs: Vs(), +u: Mm.Buffers, +e: Pw.Run(L.Here.n(h), vs, bs, xs, u), +j: U32, +hj: S.Vars.has(vs, G.Join(), j), +nj: {U32.is_eq(j, 0) == False{} : Bool},
  +hc: S.Vars.has(xs, Ma.Code(), Fw.Goto()), +z: U32, +hz: S.Vars.has(xs, Ma.XHi(), z), +nz: {U32.is_eq(z, 1920) == False{} : Bool}, +fi: Fw.Grd.now(Fw.Grd.first{}, xs), hx: Hp.Ex(U32, x => S.Vars.has(xs, Ma.XL(), x)), hk: Hp.Ex(U32, x => S.Vars.has(xs, G.KL(), x)), +ld: Pl.Lends(xs), l2: Pl.Lends(xs)) -> Pw.Out(h, Me.St{vs, bs}, xs):
  match hx hk l2:
    case _ _ Inl{+f}:
      (Inr{(Inr{(fi, Inr{Inr{f}})}, Pw.lent.or(xs, ld))}, (right, wk))
    case Tuple{+x, +ax} Tuple{+k, +ak} Inr{Tuple{+mo, +lt}}:
      Pw.joins.past(h, vs, bs, xs, x, k, hc, ax, ak, fi, mo, ld, past(h)(Me.St{vs, bs})(right)(le)(wk)(Me.St{xs, u})(e)(lt)(j)(hj)(nj)(hc)(z)(hz)(nz))

def join.if(q: Bool, past: Lent.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, right: M.Right(L.Here.t(h)), +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), wk: L.Works(h, Me.St{vs, bs}), +xs: Vs(), +u: Mm.Buffers, +e: Pw.Run(L.Here.n(h), vs, bs, xs, u), +rm: Le.Room(xs), +j: U32, +hj: S.Vars.has(vs, G.Join(), j), +ej: {U32.is_eq(j, 0) == q : Bool},
  +hc: S.Vars.has(xs, Ma.Code(), Fw.Goto()), +z: U32, +hz: S.Vars.has(xs, Ma.XHi(), z), +nz: {U32.is_eq(z, 1920) == False{} : Bool}, +fi: Fw.Grd.now(Fw.Grd.first{}, xs), +ld: Pl.Lends(xs)) -> Pw.Out(h, Me.St{vs, bs}, xs):
  match q ej:
    case True{} +e1:
      (Inr{(Inr{(fi, Inl{Pw.over(G.Join(), 0, L.Here.n(h), vs, bs, xs, u, {==}, e, (%Nop.eq.of(j, 0, e1) : S.Vars.has(vs, G.Join(), _); hj))})}, Pw.lent.or(xs, ld))}, (right, wk))
    case False{} +e1:
      joins(past, h, vs, bs, right, le, wk, xs, u, e, j, hj, e1, hc, z, hz, nz, fi, Pw.val(xs, Ma.XL(), rm, {==}), Pw.val(xs, G.KL(), rm, {==}), ld, ld)

def first.if(q: Bool, past: Lent.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, right: M.Right(L.Here.t(h)), +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), wk: L.Works(h, Me.St{vs, bs}), +xs: Vs(), +u: Mm.Buffers, +e: Pw.Run(L.Here.n(h), vs, bs, xs, u), +rm: Le.Room(xs), hj: Hp.Ex(U32, j => S.Vars.has(vs, G.Join(), j)),
  +hc: S.Vars.has(xs, Ma.Code(), Fw.Goto()), +z: U32, +hz: S.Vars.has(xs, Ma.XHi(), z), +ez: {U32.is_eq(z, 1920) == q : Bool}, +ld: Pl.Lends(xs)) -> Pw.Out(h, Me.St{vs, bs}, xs):
  match q ez hj:
    case True{} +e1 _:
      (Inl{(Fw.Goto(), (z, (hc, (hz, e1))))}, (right, wk))
    case False{} +e1 Tuple{+j, +aj}:
      join.if(U32.is_eq(j, 0), past, h, vs, bs, right, le, wk, xs, u, e, rm, j, aj, {==}, hc, z, hz, e1, (Fw.Goto(), (z, (hc, (hz, Pw.and.false(U32.is_eq(Fw.Goto(), Fw.Goto()), U32.is_eq(z, 1920), e1))))), ld)

def goto.if(q: Bool, past: Lent.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, right: M.Right(L.Here.t(h)), +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), wk: L.Works(h, Me.St{vs, bs}), +xs: Vs(), +u: Mm.Buffers, +e: Pw.Run(L.Here.n(h), vs, bs, xs, u), +rm: Le.Room(xs), hj: Hp.Ex(U32, j => S.Vars.has(vs, G.Join(), j)),
  +c: U32, +hc: S.Vars.has(xs, Ma.Code(), c), +ec: {U32.is_eq(c, Fw.Goto()) == q : Bool}, hz: Hp.Ex(U32, z => S.Vars.has(xs, Ma.XHi(), z)), +ld: Pl.Lends(xs)) -> Pw.Out(h, Me.St{vs, bs}, xs):
  match q ec hz:
    case True{} +e1 Tuple{+z, +az}:
      first.if(U32.is_eq(z, 1920), past, h, vs, bs, right, le, wk, xs, u, e, rm, hj, (%Nop.eq.of(c, Fw.Goto(), e1) : S.Vars.has(xs, Ma.Code(), _); hc), z, az, {==}, ld)
    case False{} +e1 _:
      (Inr{(Inl{(c, (hc, e1))}, Pw.lent.or(xs, ld))}, (right, wk))

def code(past: Lent.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, right: M.Right(L.Here.t(h)), +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), +xs: Vs(), +u: Mm.Buffers, +e: Pw.Run(L.Here.n(h), vs, bs, xs, u), +r0: Le.Room(vs), +rm: Le.Room(xs), hc: Hp.Ex(U32, c => S.Vars.has(xs, Ma.Code(), c)),
  k: Pl.Lends(vs) & L.Works(h, Me.St{vs, bs})) -> Pw.Out(h, Me.St{vs, bs}, xs):
  match hc k:
    case Tuple{+c, +ac} Tuple{+ld, wk}:
      goto.if(U32.is_eq(c, Fw.Goto()), past, h, vs, bs, right, le, wk, xs, u, e, rm, Pw.val(vs, G.Join(), r0, {==}), c, ac, {==}, Pw.val(xs, Ma.XHi(), rm, {==}), Pw.lends(L.Here.n(h), vs, bs, xs, u, e, ld))

def place(past: Lent.law(), +h: L.Here, x: Me.St, right: M.Right(L.Here.t(h)), +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), wk: L.Works(h, x), m: Me.St, +e: Fa.Headed(h, x, m)) -> Pw.Out(h, x, C.St.vs(m)):
  match x wk m e:
    case Me.St{+vs, +bs} Tuple{Tuple{+a, Tuple{+b, Tuple{Tuple{+kn, +kr}, +w3}}}, sv} Me.St{+xs, +u} +e0:
      +ln = {Tf.room.known(h, Me.St{vs, bs}, kn) : {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}}
      +rm = {Tf.room.after(Fw.Head(), L.Here.n(h), vs, bs, xs, u, e0, ln) : Le.Room(xs)}
      code(past, h, vs, bs, right, le, xs, u, e0, T.room(vs, ln), rm, Pw.val(xs, Ma.Code(), rm, {==}), Pl.kind(h, Me.St{vs, bs}, le, ((a, (b, ((kn, kr), w3))), sv)))

# LAW, from Lent.law
def place.law(past: Lent.law()) -> Fa.Place.law():
  +h => +x => right => le => wk => +m => e => place(past, h, x, right, le, wk, m, e)

# LEMMA: it asks for no more than Past.law does
def smaller(past: Pw.Past.law()) -> Lent.law():
  +h => +x => right => +le => wk => +m => +e => _ => +j => +hj => +nj => +hc => +z => +hz => +nz => past(h)(x)(right)(le)(wk)(m)(e)(j)(hj)(nj)(hc)(z)(hz)(nz)
