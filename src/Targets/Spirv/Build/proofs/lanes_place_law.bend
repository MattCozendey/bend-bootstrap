# Place.law: where a lane that fails stands
# =========================================
#
# Place.law of ./lanes_fails_law.bend, from one fact that is open. Behind the head of the turn the instruction comes back from a collection, or it is no return to a frame, or the lane is not on the way to a call beside. In each other case the variables say enough
# (./lanes_place_lane.bend), but for one: a lane that enters the frame of its own work, and then a return comes before the call beside. Its value must not go to that same frame, else the turn would fail and say a result.
# PREMISE Past.law: a lane on the way to a call beside (Join) makes no return to the frame that it watches. For the kind skips it is the premise "no value goes to it" of ./lanes_skips.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Nop
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/names.bend as Na
import ./lanes_end_facts.bend as Ef
import ./lanes_end_run.bend as Ru
import ./lanes_fail_lent.bend as Fl
import ./lanes_fail_writes.bend as Fw
import ./lanes_fails_law.bend as Fa
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_place_lane.bend as Pl
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_fails.bend as Tf

def Vs() -> Data:
  List<&2, U32>

# the operand Y is not the frame that the lane watches
def Past(+xs: Vs()) -> Data:
  Hp.Ex(U32, y => Hp.Ex(U32, w => Gc.And(S.Vars.has(xs, Ma.YL(), y), Gc.And(S.Vars.has(xs, G.Watch(), w), {U32.is_eq(y, w) == False{} : Bool}))))

# LAW, open. m: behind the head of the turn. j: the lane is on the way to a call beside
def Past.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> M.Right(L.Here.t(h)) -> Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))) -> L.Works(h, x) -> @+m: Me.St -> Fa.Headed(h, x, m) -> @+j: U32 -> L.Var(x, G.Join(), j) -> {U32.is_eq(j, 0) == False{} : Bool} ->
    S.Vars.has(C.St.vs(m), Ma.Code(), Fw.Goto()) -> @+z: U32 -> S.Vars.has(C.St.vs(m), Ma.XHi(), z) -> {U32.is_eq(z, 1920) == False{} : Bool} -> Past(C.St.vs(m)) & (M.Right(L.Here.t(h)) & L.Works(h, x))

# Over the head
# -------------

def Run(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers) -> Data:
  {Me.Code.run(Fw.Head(), n, 0, 0, vs, bs) == Some{Me.St{xs, u}} : Maybe<&2, Me.St>}

def same(+k: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +nv: {Na.Never(Ks.Turn.head(), k) == True{} : Bool}, +e: Run(n, vs, bs, xs, u)) -> {Me.At(U32, xs, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}:
  Na.names(Ks.Turn.head(), k, nv)(n)(vs)(bs)(xs)(u)(e)

def over(+k: U32, +x: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +nv: {Na.Never(Ks.Turn.head(), k) == True{} : Bool}, +e: Run(n, vs, bs, xs, u), h: S.Vars.has(vs, k, x)) -> S.Vars.has(xs, k, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, xs, k, 0), Me.At(U32, vs, k, 0), Some{x}, same(k, n, vs, bs, xs, u, nv, e), h)

def phase(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +e: Run(n, vs, bs, xs, u), h: Fw.Grd.now(Fw.Grd.phase{}, vs)) -> Fw.Grd.now(Fw.Grd.phase{}, xs):
  match h:
    case (+p, (+a, +b)):
      (p, (over(G.Phase(), p, n, vs, bs, xs, u, {==}, e, a), b))

def mode(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +e: Run(n, vs, bs, xs, u), h: Fw.Grd.now(Fw.Grd.mode{}, vs)) -> Fw.Grd.now(Fw.Grd.mode{}, xs):
  match h:
    case (+p, (+a, +b)):
      (p, (over(G.Mode(), p, n, vs, bs, xs, u, {==}, e, a), b))

def lent(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +e: Run(n, vs, bs, xs, u), h: Fa.Lent(vs)) -> Fa.Lent(xs):
  match h:
    case (+p, (+q, (+a, (+b, +c)))):
      (p, (q, (over(G.Me(), p, n, vs, bs, xs, u, {==}, e, a), (over(G.Aside(), q, n, vs, bs, xs, u, {==}, e, b), c))))

def lends(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +e: Run(n, vs, bs, xs, u), h: Pl.Lends(vs)) -> Pl.Lends(xs):
  match h:
    case Inl{Tuple{a, Tuple{b, c}}}:
      Inl{(phase(n, vs, bs, xs, u, e, a), (over(G.Me(), 0, n, vs, bs, xs, u, {==}, e, b), over(G.Aside(), 0, n, vs, bs, xs, u, {==}, e, c)))}
    case Inr{Tuple{a, b}}:
      Inr{(mode(n, vs, bs, xs, u, e, a), lent(n, vs, bs, xs, u, e, b))}

# The cases
# ---------

def lent.or(+xs: Vs(), h: Pl.Lends(xs)) -> Gc.Alt(Fa.Lent(xs), Fl.Free(xs)):
  match h:
    case Inl{a}:
      Inr{a}
    case Inr{Tuple{_, a}}:
      Inl{a}

def Out(+h: L.Here, +x: Me.St, +xs: Vs()) -> Type:
  Gc.Alt(Fa.Collected(xs), Fa.Placed(xs)) & (M.Right(L.Here.t(h)) & L.Works(h, x))

# a return to another frame than the one that the lane watches
def there(+xs: Vs(), +i: U32, +k: U32, +h: S.Vars.has(xs, i, k)) -> Fw.There(xs, i):
  Equal.cong(Maybe<&2, U32>, Bool, z => Maybe.is_some(&2, U32, z), Me.At(U32, xs, i, 0), Some{k}, h)

def under(+xs: Vs(), +x: U32, +k: U32, +hc: S.Vars.has(xs, Ma.Code(), Fw.Goto()), +hx: S.Vars.has(xs, Ma.XL(), x), +hk: S.Vars.has(xs, G.KL(), k), p: Past(xs)) -> Fw.Grd.now(Fw.Grd.under{}, xs):
  match p:
    case (+y, (+w, (+a, (+b, +e)))):
      (Fw.Goto(), (x, (y, (w, ((hc, (hx, a)), (b, (e, there(xs, G.KL(), k, hk))))))))

def val(+xs: Vs(), +i: U32, +rm: Le.Room(xs), +o: Le.Yes(Le.Ok(i))) -> Hp.Ex(U32, x => S.Vars.has(xs, i, x)):
  Ru.val(xs, i, rm, o)

def joins.past(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +xs: Vs(), +x: U32, +k: U32, +hc: S.Vars.has(xs, Ma.Code(), Fw.Goto()), +ax: S.Vars.has(xs, Ma.XL(), x), +ak: S.Vars.has(xs, G.KL(), k), +fi: Fw.Grd.now(Fw.Grd.first{}, xs), +mo: Fw.Grd.now(Fw.Grd.mode{}, xs), +ld: Pl.Lends(xs),
  r: Past(xs) & (M.Right(L.Here.t(h)) & L.Works(h, Me.St{vs, bs}))) -> Out(h, Me.St{vs, bs}, xs):
  match r:
    case (+p, rest):
      (Inr{(Inr{(fi, Inr{Inl{(Inr{under(xs, x, k, hc, ax, ak, p)}, mo)}})}, lent.or(xs, ld))}, rest)

# on the way to a call beside
def joins(past: Past.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, right: M.Right(L.Here.t(h)), +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), wk: L.Works(h, Me.St{vs, bs}), +xs: Vs(), +u: Mm.Buffers, +e: Run(L.Here.n(h), vs, bs, xs, u), +j: U32, +hj: S.Vars.has(vs, G.Join(), j), +nj: {U32.is_eq(j, 0) == False{} : Bool},
  +hc: S.Vars.has(xs, Ma.Code(), Fw.Goto()), +z: U32, +hz: S.Vars.has(xs, Ma.XHi(), z), +nz: {U32.is_eq(z, 1920) == False{} : Bool}, +fi: Fw.Grd.now(Fw.Grd.first{}, xs), hx: Hp.Ex(U32, x => S.Vars.has(xs, Ma.XL(), x)), hk: Hp.Ex(U32, x => S.Vars.has(xs, G.KL(), x)), +ld: Pl.Lends(xs), l2: Pl.Lends(xs)) -> Out(h, Me.St{vs, bs}, xs):
  match hx hk l2:
    case _ _ Inl{+f}:
      (Inr{(Inr{(fi, Inr{Inr{f}})}, lent.or(xs, ld))}, (right, wk))
    case Tuple{+x, +ax} Tuple{+k, +ak} Inr{Tuple{+mo, _}}:
      joins.past(h, vs, bs, xs, x, k, hc, ax, ak, fi, mo, ld, past(h)(Me.St{vs, bs})(right)(le)(wk)(Me.St{xs, u})(e)(j)(hj)(nj)(hc)(z)(hz)(nz))

def join.if(q: Bool, past: Past.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, right: M.Right(L.Here.t(h)), +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), wk: L.Works(h, Me.St{vs, bs}), +xs: Vs(), +u: Mm.Buffers, +e: Run(L.Here.n(h), vs, bs, xs, u), +rm: Le.Room(xs), +j: U32, +hj: S.Vars.has(vs, G.Join(), j), +ej: {U32.is_eq(j, 0) == q : Bool},
  +hc: S.Vars.has(xs, Ma.Code(), Fw.Goto()), +z: U32, +hz: S.Vars.has(xs, Ma.XHi(), z), +nz: {U32.is_eq(z, 1920) == False{} : Bool}, +fi: Fw.Grd.now(Fw.Grd.first{}, xs), +ld: Pl.Lends(xs)) -> Out(h, Me.St{vs, bs}, xs):
  match q ej:
    case True{} +e1:
      (Inr{(Inr{(fi, Inl{over(G.Join(), 0, L.Here.n(h), vs, bs, xs, u, {==}, e, (%Nop.eq.of(j, 0, e1) : S.Vars.has(vs, G.Join(), _); hj))})}, lent.or(xs, ld))}, (right, wk))
    case False{} +e1:
      joins(past, h, vs, bs, right, le, wk, xs, u, e, j, hj, e1, hc, z, hz, nz, fi, val(xs, Ma.XL(), rm, {==}), val(xs, G.KL(), rm, {==}), ld, ld)

def and.false(a: Bool, b: Bool, e: {b == False{} : Bool}) -> {(a && b) == False{} : Bool}:
  match a e:
    case True{} e:
      e
    case False{} _:
      {==}

def first.if(q: Bool, past: Past.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, right: M.Right(L.Here.t(h)), +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), wk: L.Works(h, Me.St{vs, bs}), +xs: Vs(), +u: Mm.Buffers, +e: Run(L.Here.n(h), vs, bs, xs, u), +rm: Le.Room(xs), hj: Hp.Ex(U32, j => S.Vars.has(vs, G.Join(), j)),
  +hc: S.Vars.has(xs, Ma.Code(), Fw.Goto()), +z: U32, +hz: S.Vars.has(xs, Ma.XHi(), z), +ez: {U32.is_eq(z, 1920) == q : Bool}, +ld: Pl.Lends(xs)) -> Out(h, Me.St{vs, bs}, xs):
  match q ez hj:
    case True{} +e1 _:
      (Inl{(Fw.Goto(), (z, (hc, (hz, e1))))}, (right, wk))
    case False{} +e1 Tuple{+j, +aj}:
      join.if(U32.is_eq(j, 0), past, h, vs, bs, right, le, wk, xs, u, e, rm, j, aj, {==}, hc, z, hz, e1, (Fw.Goto(), (z, (hc, (hz, and.false(U32.is_eq(Fw.Goto(), Fw.Goto()), U32.is_eq(z, 1920), e1))))), ld)

def goto.if(q: Bool, past: Past.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, right: M.Right(L.Here.t(h)), +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), wk: L.Works(h, Me.St{vs, bs}), +xs: Vs(), +u: Mm.Buffers, +e: Run(L.Here.n(h), vs, bs, xs, u), +rm: Le.Room(xs), hj: Hp.Ex(U32, j => S.Vars.has(vs, G.Join(), j)),
  +c: U32, +hc: S.Vars.has(xs, Ma.Code(), c), +ec: {U32.is_eq(c, Fw.Goto()) == q : Bool}, hz: Hp.Ex(U32, z => S.Vars.has(xs, Ma.XHi(), z)), +ld: Pl.Lends(xs)) -> Out(h, Me.St{vs, bs}, xs):
  match q ec hz:
    case True{} +e1 Tuple{+z, +az}:
      first.if(U32.is_eq(z, 1920), past, h, vs, bs, right, le, wk, xs, u, e, rm, hj, (%Nop.eq.of(c, Fw.Goto(), e1) : S.Vars.has(xs, Ma.Code(), _); hc), z, az, {==}, ld)
    case False{} +e1 _:
      (Inr{(Inl{(c, (hc, e1))}, lent.or(xs, ld))}, (right, wk))

def code(past: Past.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, right: M.Right(L.Here.t(h)), +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), +xs: Vs(), +u: Mm.Buffers, +e: Run(L.Here.n(h), vs, bs, xs, u), +r0: Le.Room(vs), +rm: Le.Room(xs), hc: Hp.Ex(U32, c => S.Vars.has(xs, Ma.Code(), c)),
  k: Pl.Lends(vs) & L.Works(h, Me.St{vs, bs})) -> Out(h, Me.St{vs, bs}, xs):
  match hc k:
    case Tuple{+c, +ac} Tuple{+ld, wk}:
      goto.if(U32.is_eq(c, Fw.Goto()), past, h, vs, bs, right, le, wk, xs, u, e, rm, val(vs, G.Join(), r0, {==}), c, ac, {==}, val(xs, Ma.XHi(), rm, {==}), lends(L.Here.n(h), vs, bs, xs, u, e, ld))

def place(past: Past.law(), +h: L.Here, x: Me.St, right: M.Right(L.Here.t(h)), +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), wk: L.Works(h, x), m: Me.St, +e: Fa.Headed(h, x, m)) -> Out(h, x, C.St.vs(m)):
  match x wk m e:
    case Me.St{+vs, +bs} Tuple{Tuple{+a, Tuple{+b, Tuple{Tuple{+kn, +kr}, +w3}}}, sv} Me.St{+xs, +u} +e0:
      +ln = {Tf.room.known(h, Me.St{vs, bs}, kn) : {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}}
      +rm = {Tf.room.after(Fw.Head(), L.Here.n(h), vs, bs, xs, u, e0, ln) : Le.Room(xs)}
      code(past, h, vs, bs, right, le, xs, u, e0, T.room(vs, ln), rm, val(xs, Ma.Code(), rm, {==}), Pl.kind(h, Me.St{vs, bs}, le, ((a, (b, ((kn, kr), w3))), sv)))

# LAW, from Past.law
def place.law(past: Past.law()) -> Fa.Place.law():
  +h => +x => right => le => wk => +m => e => place(past, h, x, right, le, wk, m, e)
