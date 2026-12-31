# lanes: the end of a pass, as the lane sees it
# =============================================
#
# Quiet.code of ./lanes_lane_call.bend from its run on the slice alone. LAW quiet: v is what the lane sees behind the jump. Then it sees v after at most two words in the memory (./lanes_shows_late.bend), and after the values of the jump
# in its frames (./lanes_shows_tail.bend). And the last part, from Tested on, runs so on each view.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/pass_end.bend as Pe
import ../../Machine/proofs/group.bend as Sl
import ./lanes_state.bend as S
import ./lanes_watch.bend as Wa
import ./lanes_lane.bend as L
import ./lanes_on_view.bend as V
import ./lanes_saves_on.bend as So
import ./lanes_shows_base.bend as Sb
import ./lanes_shows_late.bend as La
import ./lanes_shows_tail.bend as Ta
import ./lanes_shows_swap.bend as Sw

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

# Variables that stay
# -------------------

def stays(+js: List<&2, U32>, +vs: Vs(), +ws: Vs(), +i: U32, +x: U32, +r: Le.Room(vs), +n: {Bt.Numbers.has(js, i) == False{} : Bool}, s: La.Sets(js, vs, ws), h: Tw.Is(vs, i, x)) -> Tw.Is(ws, i, x):
  match s:
    case (+us, (+e, (+o, +f))):
      %Equal.sym(Vs(), ws, Le.Puts(us, vs), e) : Tw.Is(_, i, x)
      Le.knows(us, vs, i, x, r, o, Equal.trans(Maybe<&2, U32>, Le.Look(us, vs, i), Me.At(U32, vs, i, 0), Some{x}, Le.look.but(us, js, vs, i, f, n), h))

def room(+js: List<&2, U32>, +vs: Vs(), +ws: Vs(), +r: Le.Room(vs), s: La.Sets(js, vs, ws)) -> Le.Room(ws):
  match s:
    case (+us, (+e, _)):
      %Equal.sym(Vs(), ws, Le.Puts(us, vs), e) : Le.Room(_)
      Le.room.puts(us, vs, r)

def aim(+vs: Vs(), +ws: Vs(), +j: U32, +i: Nat, +top: Nat, +r: Le.Room(vs), +s: La.Sets(La.Late.vars(), vs, ws), a: Ta.Aim(vs, j, i, top)) -> Ta.Aim(ws, j, i, top):
  match a:
    case (+a, (+b, ((+ha, +hb), (+e, Inl{(+hm, +l)})))):
      (a, (b, ((stays(La.Late.vars(), vs, ws, Ma.To(), a, r, {==}, s, ha), stays(La.Late.vars(), vs, ws, Ma.PD(), b, r, {==}, s, hb)), (e, Inl{(stays(La.Late.vars(), vs, ws, Ma.Many.var(), 1, r, {==}, s, hm), l)}))))
    case (+a, (+b, ((+ha, +hb), (+e, Inr{(+hm, +l)})))):
      (a, (b, ((stays(La.Late.vars(), vs, ws, Ma.To(), a, r, {==}, s, ha), stays(La.Late.vars(), vs, ws, Ma.PD(), b, r, {==}, s, hb)), (e, Inr{(stays(La.Late.vars(), vs, ws, Ma.Many.var(), 2, r, {==}, s, hm), l)}))))

# The view after writes to the memory
# -----------------------------------

def words(n: Nat, +size: Nat, +v: Bs(), +bs: Bs(), +u: Bs(), +ds: Bs(), +start: U32, +eu: {Mm.Buffers.at(u, 0) == Mm.Buffers.at(v, 0) : Maybe<&2, Mm.Buffer>}, +ed: {Mm.Buffers.at(ds, 0) == Mm.Buffers.at(bs, 0) : Maybe<&2, Mm.Buffer>}, h: Sc.Words.same(n, v, bs, start)) -> Sc.Words.same(n, u, ds, start):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, rest}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(ds, 0, U32.add(start, Gr.U(p))), Pe.buf.read(v, u, 0, Gr.U(p), eu),
        Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(p)), Me.Read(bs, 0, U32.add(start, Gr.U(p))), Me.Read(ds, 0, U32.add(start, Gr.U(p))), a, Equal.sym(Maybe<&2, U32>, Me.Read(ds, 0, U32.add(start, Gr.U(p))), Me.Read(bs, 0, U32.add(start, Gr.U(p))), Pe.buf.read(bs, ds, 0, U32.add(start, Gr.U(p)), ed)))),
        words(p, size, v, bs, u, ds, start, eu, ed, rest))

def there.one(+v: Bs(), +bs: Bs(), +b: U32, +i: U32, +e: Sc.Buffer.same(v, bs, b), h: W.In(bs, b, i)) -> W.In(v, b, i):
  W.in.move(bs, v, b, i, Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, z => W.Size.of(z), Mm.Buffers.at(v, b), Mm.Buffers.at(bs, b), e), h)

def there.both(p: La.Two, +t: U32, +v: Bs(), +bs: Bs(), +e: Sc.Buffer.same(v, bs, 1), h: St.There(La.Puts(p, t), bs)) -> St.There(La.Puts(p, t), v):
  match p h:
    case La.Two.none{} _:
      Unit{}
    case La.Two.both{+x, +y} Tuple{a, Tuple{b, _}}:
      (there.one(v, bs, 1, U32.sub(t, 2), e, a), (there.one(v, bs, 1, U32.sub(t, 1920), e, b), Unit{}))

def none(p: La.Two, +t: U32) -> S.Yes(Wa.None0(La.Puts(p, t))):
  match p:
    case La.Two.none{}:
      {==}
    case La.Two.both{+x, +y}:
      {==}

# LEMMA
def after(+cs: St.Stores(), +v: Bs(), +bs: Bs(), +start: U32, +size: Nat, +tv: St.There(cs, v), +tb: St.There(cs, bs), +n: S.Yes(Wa.None0(cs)), h: Sc.View(v, bs, start, size)) -> Sc.View(St.After(cs, v), St.After(cs, bs), start, size):
  match h:
    case (w, (z, (e1, (e2, e3)))):
      (words(size, size, v, bs, St.After(cs, v), St.After(cs, bs), start, Wa.same0(cs, v, tv, n), Wa.same0(cs, bs, tb, n), w), (Equal.trans(Maybe<&2, U32>, W.Size(St.After(cs, v), 0), W.Size(v, 0), Some{Gr.U(size)}, St.after.size(cs, v, 0, tv), z),
        (Sb.buffer(cs, v, bs, 1, e1, tv, tb), (Sb.buffer(cs, v, bs, 2, e2, tv, tb), Sb.buffer(cs, v, bs, 3, e3, tv, tb)))))

def one.of(+v: Bs(), +bs: Bs(), +start: U32, +size: Nat, h: Sc.View(v, bs, start, size)) -> Sc.Buffer.same(v, bs, 1):
  match h:
    case (_, (_, (e, _))):
      e

# The values are in the slice
# ---------------------------

def spot(+two: Nat, +v: Bs(), +i: Nat, +k: Nat, +s: So.Sized(two, v), +l: Gc.Le(1n+Nat.add(i, k), Sl.Slice.links(two))) -> W.In(v, 0, U32.add(Gr.U(i), Gr.U(k))):
  %Gr.nat(i, k) : W.In(v, 0, _)
  So.in.at(two, v, Nat.add(i, k), s, K.le.trans(1n+Nat.add(i, k), Sl.Slice.links(two), Sl.Slice.size(two), l, K.le.right(128n, Sl.Slice.links(two))))

def spot.first(+two: Nat, +v: Bs(), +i: Nat, +s: So.Sized(two, v), +l: Gc.Le(1n+i, Sl.Slice.links(two))) -> W.In(v, 0, Gr.U(i)):
  So.in.at(two, v, i, s, K.le.trans(1n+i, Sl.Slice.links(two), Sl.Slice.size(two), l, K.le.right(128n, Sl.Slice.links(two))))

def up(+i: Nat, +k: Nat, +n: Nat, +top: Nat, +a: Gc.Le(1n+k, n), +l: Gc.Le(Nat.add(n, i), top)) -> Gc.Le(1n+Nat.add(i, k), top):
  Li.le([i, k, n, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, Li.E.v{3n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{3n}, (a, (l, Unit{})), {==})

def values(g: Ta.Gave, +two: Nat, +v: Bs(), +i: Nat, +s: So.Sized(two, v), l: Ta.Within(g, i, Sl.Slice.links(two))) -> St.There(Ta.Gives(g, Gr.U(i)), v):
  match g l:
    case Ta.Gave.none{} _:
      Unit{}
    case Ta.Gave.one{_, _} +l:
      (spot(two, v, i, 1n, s, up(i, 1n, 2n, Sl.Slice.links(two), {==}, l)), (spot.first(two, v, i, s, K.le.trans(1n+i, 2n+i, Sl.Slice.links(two), K.le.right(1n, 1n+i), l)), Unit{}))
    case Ta.Gave.two{_, _, _, _} +l:
      (spot(two, v, i, 3n, s, up(i, 3n, 4n, Sl.Slice.links(two), {==}, l)), (spot(two, v, i, 2n, s, up(i, 2n, 4n, Sl.Slice.links(two), {==}, l)), (spot(two, v, i, 1n, s, up(i, 1n, 4n, Sl.Slice.links(two), {==}, l)), (spot.first(two, v, i, s, K.le.trans(1n+i, 4n+i, Sl.Slice.links(two), K.le.right(3n, 1n+i), l)), Unit{}))))

# The end
# -------

# what the lane sees after it. us: the variables before Tested
def Quiet(+two: Nat, +start: U32, +t: U32, +i: Nat, +vs: Vs(), +v: Bs(), +ws: Vs(), +cs: Bs()) -> Type:
  Sigma<&2, &1, La.Two, p => Sigma<&2, &1, Ta.Gave, g => Sigma<&2, &1, Vs(), us => Gc.And(Gc.And(St.There(La.Puts(p, t), v), Ta.Within(g, i, Sl.Slice.links(two))), Gc.And(La.Sets(La.Late.vars(), vs, us),
    Sc.View(St.After(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v)), cs, start, Sl.Slice.size(two)))) & Ta.Goes(Ta.End.code(), us, ws, g, Gr.U(i))>>>

def view.is(+c: Sh.Code, +n: U32, +us: Vs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), +u: Bs(), +start: U32, +size: Nat, +r: {L.Does(c, n, Me.St{us, ds}) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, h: V.Ended(c, n, us, ds, ws, u, start, size)) -> Sc.View(u, cs, start, size):
  match h:
    case (+es, (+e, (_, (_, w)))):
      %Equal.cong(Me.St, Bs(), x => C.St.bs(x), Me.St{ws, es}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{ws, es}, Me.St{ws, cs}, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{ws, es}}, L.Does(c, n, Me.St{us, ds}), Some{Me.St{ws, cs}}, Equal.sym(Maybe<&2, Me.St>, L.Does(c, n, Me.St{us, ds}), Some{Me.St{ws, es}}, e), r))) : Sc.View(u, _, start, size)
      w

def sized.after(+two: Nat, +cs: St.Stores(), +v: Bs(), +t: St.There(cs, v), s: So.Sized(two, v)) -> So.Sized(two, St.After(cs, v)):
  match s:
    case (f, e):
      (f, Equal.trans(Maybe<&2, U32>, W.Size(St.After(cs, v), 0), W.Size(v, 0), Some{Gr.U(Sl.Slice.size(two))}, St.after.size(cs, v, 0, t), e))

def join.view(+n: U32, +two: Nat, +start: U32, +t: U32, +i: Nat, +vs: Vs(), +v: Bs(), +us: Vs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), +p: La.Two, +g: Ta.Gave, +f32: {Nm.fits(Nu.n32(), Sl.Slice.size(two)) == True{} : Bool}, +b: Sc.Based(us, start), +tv: St.There(La.Puts(p, t), v), +l: Ta.Within(g, i, Sl.Slice.links(two)),
  +w: Sc.View(St.After(La.Puts(p, t), v), ds, start, Sl.Slice.size(two)), +s: La.Sets(La.Late.vars(), vs, us), +r: Lv.Ran(Pe.Behind(), n, us, ds, ws, cs), +tg: St.There(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v)), f: Ta.Goes(Ta.End.code(), us, ws, g, Gr.U(i)), run: Lv.Ran(Ta.End.code(), 0, us, St.After(La.Puts(p, t), v), ws, St.After(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v)))) -> Quiet(two, start, t, i, vs, v, ws, cs):
  +v1 = St.After(La.Puts(p, t), v)
  (p, (g, (us, (((tv, l), (s, view.is(Ta.End.code(), n, us, ds, ws, cs, St.After(Ta.Gives(g, Gr.U(i)), v1), start, Sl.Slice.size(two), r, V.does(Ta.End.code(), n, us, v1, ds, ws, St.After(Ta.Gives(g, Gr.U(i)), v1), start, Sl.Slice.size(two), {==}, (f32, (b, w)), run)))), f))))

def join(+n: U32, +two: Nat, +start: U32, +t: U32, +i: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), +p: La.Two, +f32: {Nm.fits(Nu.n32(), Sl.Slice.size(two)) == True{} : Bool}, +b: Sc.Based(us, start), +sz: So.Sized(two, v), +tv: St.There(La.Puts(p, t), v), +w: Sc.View(St.After(La.Puts(p, t), v), ds, start, Sl.Slice.size(two)), +s: La.Sets(La.Late.vars(), vs, us),
  +r: Lv.Ran(Pe.Behind(), n, us, ds, ws, cs), h: Ta.Ends(Ta.End.code(), us, ws, Gr.U(i), i, Sl.Slice.links(two))) -> Quiet(two, start, t, i, vs, v, ws, cs):
  match h:
    case (+g, (+l, (f1, f2))):
      +v1 = St.After(La.Puts(p, t), v)
      +tg = {values(g, two, v1, i, sized.after(two, La.Puts(p, t), v, tv, sz), l) : St.There(Ta.Gives(g, Gr.U(i)), v1)}
      join.view(n, two, start, t, i, vs, v, us, ds, ws, cs, p, g, f32, b, tv, l, w, s, r, tg, f1, f2(v1)(tg))

def quiet.late(+n: U32, +two: Nat, +start: U32, +t: U32, +i: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), +rm: Le.Room(vs), +sz: So.Sized(two, v), +a: Ta.Aim(vs, Gr.U(i), i, Sl.Slice.links(two)), se: V.Sees(vs, v, bs, start, Sl.Slice.size(two)), +r2: Lv.Ran(Pe.Behind(), n, us, ds, ws, cs), l: La.Late(t, vs, bs, us, ds)) -> Quiet(two, start, t, i, vs, v, ws, cs):
  match se l:
    case Tuple{+f32, Tuple{+b, +w}} Tuple{Tuple{+p, Tuple{+tb, +e}}, +s}:
      +tv = {there.both(p, t, v, bs, one.of(v, bs, start, Sl.Slice.size(two), w), tb) : St.There(La.Puts(p, t), v)}
      +w1 = {(%Equal.sym(Bs(), ds, St.After(La.Puts(p, t), bs), e) : Sc.View(St.After(La.Puts(p, t), v), _, start, Sl.Slice.size(two)); after(La.Puts(p, t), v, bs, start, Sl.Slice.size(two), tv, tb, none(p, t), w)) : Sc.View(St.After(La.Puts(p, t), v), ds, start, Sl.Slice.size(two))}
      join(n, two, start, t, i, vs, v, bs, us, ds, ws, cs, p, f32, stays(La.Late.vars(), vs, us, G.Base(), start, rm, {==}, s, b), sz, tv, w1, s, r2, Ta.tail(n, us, ds, ws, cs, Gr.U(i), i, Sl.Slice.links(two), room(La.Late.vars(), vs, us, rm, s), aim(vs, us, Gr.U(i), i, Sl.Slice.links(two), rm, s, a), r2))

def quiet.of(+n: U32, +two: Nat, +start: U32, +t: U32, +i: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +rm: Le.Room(vs), +sz: So.Sized(two, v), +se: V.Sees(vs, v, bs, start, Sl.Slice.size(two)), +a: Ta.Aim(vs, Gr.U(i), i, Sl.Slice.links(two)), +h: {Lv.Eval(Tw.First(), n, vs, bs) == Some{t} : Maybe<&2, U32>}, p: Pe.Parts(n, vs, bs, ws, cs)) -> Quiet(two, start, t, i, vs, v, ws, cs):
  match p:
    case (+us, (+ds, (r1, +r2))):
      quiet.late(n, two, start, t, i, vs, v, bs, us, ds, ws, cs, rm, sz, a, se, r2, La.late(t, n, vs, bs, us, ds, h, r1))

# LAW. t: the first word of the memory of the lane; i: the first word of the values
def quiet(+n: U32, +two: Nat, +start: U32, +t: U32, +i: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +rm: Le.Room(vs), +sz: So.Sized(two, v), +se: V.Sees(vs, v, bs, start, Sl.Slice.size(two)), +a: Ta.Aim(vs, Gr.U(i), i, Sl.Slice.links(two)), +h: {Lv.Eval(Tw.First(), n, vs, bs) == Some{t} : Maybe<&2, U32>}, r: Lv.Ran(Pe.End(), n, vs, bs, ws, cs)) -> Quiet(two, start, t, i, vs, v, ws, cs):
  quiet.of(n, two, start, t, i, vs, v, bs, ws, cs, rm, sz, se, a, h, Pe.parts(n, vs, bs, ws, cs, r))
