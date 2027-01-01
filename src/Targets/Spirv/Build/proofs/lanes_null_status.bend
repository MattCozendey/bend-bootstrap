# The word 0 is 0 when the first lane has saved its words
# =======================================================
#
# The program of a lane that works asks nothing (Sound of ./lanes_lane.bend). Wrong does nothing then, and what comes after it in L.Save.code writes other words.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/keeps.bend as Ke
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_still.bend as Q
import ./lanes_end_facts.bend as Ef
import ./lanes_end_first.bend as Fw
import ./lanes_end_move.bend as Em
import ./lanes_end_vars.bend as Va
import ./lanes_end_words.bend as Ew
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/wrong_text.bend as Wt
import ./lanes_miscount.bend as Mc
import ./lanes_first_knows.bend as Fk
import ./lanes_end_there.bend as Et
import ./lanes_end_rests.bend as Rs
import ./lanes_end_stay.bend as Ed
import ./lanes_end_run.bend as Ru
import ../../Machine/proofs/lets.bend as L
import ../../Machine/impl.bend as Ma
import ./lanes_lane.bend as Lane
import ./lanes_end_from.bend as Fm
import ./lanes_still_state.bend as As
import ../../Machine/proofs/areas_eval.bend as V
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# What comes after Wrong
# ----------------------

def Rest() -> Sh.Code:
  G.Seq(Lane.Fail.code(), G.Seq(Ma.Machine.save(), G.Seq(G.Skip(), Lane.Kept.code())))

def Written() -> Ke.Spots():
  [Ke.Spot{False{}, 6}, Ke.Spot{False{}, 7}, Ke.Spot{False{}, 8}, Ke.Spot{False{}, 9}, Ke.Spot{False{}, 10}, Ke.Spot{True{}, 17}, Ke.Spot{True{}, G.At.echo()}, Ke.Spot{True{}, U32.add(G.At.echo(), 1)}, Ke.Spot{True{}, 45}, Ke.Spot{True{}, 20}, Ke.Spot{True{}, 21}, Ke.Spot{True{}, 22}, Ke.Spot{True{}, 44}, Ke.Spot{True{}, G.At.ready()}]

def written() -> {Ke.Fine(Rest(), Written()) == True{} : Bool}:
  {==}

def Later(x: Ke.Spot) -> Bool:
  match x:
    case Ke.Spot{True{}, _}:
      True{}
    case Ke.Spot{False{}, k}:
      Nat.is_lt(0n, U32.to_nat(k))

def All.later(xs: Ke.Spots()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, rest}:
      Ed.Small(x) && (Later(x) && All.later(rest))

def not.zero(x: Ke.Spot, +two: Nat, h: {Later(x) == True{} : Bool}, e: {Ed.Pos(x, two) == 0n : Nat}) -> Empty:
  match x h:
    case Ke.Spot{True{}, +k} _:
      K.zero.succ(Empty, Nat.add(Nat.sub(Sl.Slice.links(two), 1n), U32.to_nat(k)), Equal.sym(Nat, Nat.add(Sl.Slice.links(two), U32.to_nat(k)), 0n, e))
    case Ke.Spot{False{}, +k} h:
      K.ff(Empty, (%e : {Nat.is_lt(0n, _) == True{} : Bool}; h))

def no.place(+x: Ke.Spot, +two: Nat, +b: {Later(x) == True{} : Bool}, h: Ew.Placed(0n, 0n, Ed.Pos(x, two), 0n)) -> Empty:
  match h:
    case (_, e):
      not.zero(x, two, b, e)

def miss(xs: Ke.Spots(), +two: Nat, +f: Ew.All.fits(two), +h: {All.later(xs) == True{} : Bool}) -> Ke.Miss(xs, Ln.Start(0n, two), Gr.U(Sl.Slice.links(two)), Em.At.word(0n, two, 0n)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      +a = {K.and.l(Ed.Small(x), Later(x) && All.later(rest), h) : {Ed.Small(x) == True{} : Bool}}
      +t = {K.and.r(Ed.Small(x), Later(x) && All.later(rest), h) : {Later(x) && All.later(rest) == True{} : Bool}}
      (Ed.not.at(x, 0n, 0n, two, 0n, e => no.place(x, two, K.and.l(Later(x), All.later(rest), t), Ed.one.place(0n, 0n, two, Ed.Pos(x, two), 0n, {==}, {==}, Ed.pos.in(x, two, a), K.le.trans(1n, 128n, Sl.Slice.size(two), {==}, {==}), f, e))), miss(rest, two, f, K.and.r(Later(x), All.later(rest), t)))

def rest(+two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +f: Ef.Fix(0n, two, b, w, vs), +al: Ew.All.fits(two), +e: {T.Code(Rest(), 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {Me.Read(cs, 0, 0) == Me.Read(bs, 0, 0) : Mu()}:
  K.p2.fst({Me.Read(cs, 0, 0) == Me.Read(bs, 0, 0) : Mu()}, Ke.Both(ws, Ln.Start(0n, two), Gr.U(Sl.Slice.links(two))), Ke.keeps(Rest(), Written(), Ln.Start(0n, two), Gr.U(Sl.Slice.links(two)), 0, miss(Written(), two, al, {==}), written())(0)(vs)(bs)(ws)(cs)(Ed.both(0n, two, b, w, vs, f))(e))

# Wrong
# -----

def no.wrong(+as: U32, +e: U32, +z: {e == 0 : U32}) -> {Wt.Is.wrong(0, as, e) == False{} : Bool}:
  %Equal.sym(U32, e, 0, z) : {Wt.Is.wrong(0, as, _) == False{} : Bool}
  K.and.f(U32.is_ne(U32.or(0, as), 0))

def facts(+two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +as: U32, h: Ef.Fix(0n, two, b, w, vs), a: Ef.Has(vs, G.Aside(), as)) -> L.Has.all(V.Un(Wt.Facts(Ln.Start(0n, two), 0, as), Wt.Areas()), vs):
  match h:
    case (me, (ba, _)):
      (ba, (me, (a, Unit{})))

def wrong(+two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +as: U32, +sm: Sw.Small(two), +rm: L.Room(vs), +f: Ef.Fix(0n, two, b, w, vs), +a: Ef.Has(vs, G.Aside(), as), +h: S.Control.is(bs, 0, 0), v: Sigma<&2, &2, Mm.Buffers, u => S.View.of(bs, 0n, two, u)>) -> {T.Code(G.Wrong(), 0, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}:
  match v:
    case (+u, +vw):
      Mc.right()(vs)(bs)(two)(0n)(0)(0)(as)(0)(u)(no.wrong(as, 0, {==}))(sm)(rm)(facts(two, b, w, vs, as, f, a))(vw)(Equal.trans(Mu(), Me.Read(u, 0, 0), Me.Read(bs, 0, 0), Some{0}, As.view.word(bs, 0n, two, u, 0n, sm, As.view.lt(two, 0n, sm, {==}), vw), h))

def after(+vs: Vs(), +bs: Mm.Buffers, +y: Me.St, +e: {T.Code(G.Wrong(), 0, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}, h: {T.Code(Lane.Save.code(), 0, vs, bs) == Some{y} : Maybe<&2, Me.St>}) -> {T.Code(Rest(), 0, vs, bs) == Some{y} : Maybe<&2, Me.St>}:
  %e : {T.Goes(_, Rest(), 0) == Some{y} : Maybe<&2, Me.St>}
  h

def status.aside(+two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: L.Room(vs), +g: Et.Longs(two, bs), +f: Ef.Fix(0n, two, b, w, vs), +h: S.Control.is(bs, 0, 0), +e: {T.Code(Lane.Save.code(), 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, a: Fm.Aside(two, vs, bs)) -> S.Control.is(cs, 0, 0):
  match a:
    case (+as, (+ha, _)):
      +sm = {Et.small(two, bs, g) : Sw.Small(two)}
      Equal.trans(Mu(), Me.Read(cs, 0, 0), Me.Read(bs, 0, 0), Some{0}, rest(two, b, w, vs, bs, ws, cs, f, Et.all.fits(two, bs, g), after(vs, bs, Me.St{ws, cs}, wrong(two, b, w, vs, bs, as, sm, rm, f, ha, h, Rs.view(0n, two, bs, {==}, g)), e)), h)

# Sound
# -----

def word(+y: U32, +ws: Vs(), +es: Mm.Buffers, +hb: Ef.Has(ws, G.Base(), 0), +hs: S.Control.is(es, 0, y)) -> {V.Num(Sh.Exp.at{0, G.K(0)}, 0, ws, es) == Some{y} : Mu()}:
  %Equal.sym(Mu(), Me.At(U32, ws, G.Base(), 0), Some{0}, hb) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Some{0}, b => Me.Bin.eval(Sh.Bin.add{}, a, b))), i => Me.Read(es, 0, i)) == Some{y} : Mu()}
  hs

def zero.if(z: Bool, +y: U32, +e: {U32.is_eq(y, 0) == z : Bool}, h: {U32.is_ne(y, 0) == False{} : Bool}) -> {y == 0 : U32}:
  match z:
    case True{}:
      No.eq.of(y, 0, e)
    case False{}:
      K.ft({y == 0 : U32}, (%e : {Bool.not(_) == False{} : Bool}; h))

def sound.at(+ws: Vs(), +es: Mm.Buffers, +r: L.Room(ws), +hb: Ef.Has(ws, G.Base(), 0), h: Lane.Sound(0, Me.St{ws, es}), t: Et.There(0n, 0n, es, 0n)) -> S.Control.is(es, 0, 0):
  match t:
    case (+y, +a):
      %zero.if(U32.is_eq(y, 0), y, {==}, (%Fk.ask(ws, es, Sh.Exp.at{0, G.K(0)}, 0, y, r, word(y, ws, es, hb, a)) : {U32.is_ne(_, 0) == False{} : Bool}; h)) : S.Control.is(es, 0, _)
      a

def base(+two: Nat, +b: Bool, +w: Nat, +vs: Vs(), h: Ef.Fix(0n, two, b, w, vs)) -> Ef.Has(vs, G.Base(), 0):
  match h:
    case (_, (a, _)):
      a

# LEMMA
def status(+two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: L.Room(vs), +g: Et.Longs(two, bs), +f: Ef.Fix(0n, two, b, w, vs), h: Lane.Sound(0, Me.St{vs, bs}), +e: {T.Code(Lane.Save.code(), 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, +a: Fm.Aside(two, vs, bs)) -> S.Control.is(cs, 0, 0):
  status.aside(two, b, w, vs, bs, ws, cs, rm, g, f, sound.at(vs, bs, rm, base(two, b, w, vs, f), h, Et.there(0n, two, bs, 0n, {==}, K.le.trans(1n, 128n, Sl.Slice.size(two), {==}, {==}), g)), e, a)
