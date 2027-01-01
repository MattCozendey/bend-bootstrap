# A jump leaves the memory
# ========================
#
# A turn by a sure jump stores in control alone (./lanes_jump_calm.bend). LEMMA jump: so the buffers 1, 2 and 3 are as before the turn, and control has its size.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as Sr
import ../../Machine/proofs/like_same.bend as Ls
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_step.bend as Ts
import ../../Machine/proofs/stores_both.bend as Bo
import ./lanes_state.bend as S
import ./lanes_sprung.bend as Sp
import ./lanes_jump_calm.bend as Jc
import ./lanes_behind_sure.bend as Su
import ./lanes_track.bend as Tr
import ./lanes_over_run.bend as Ov

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Mu() -> Data:
  Maybe<&2, U32>

def Ms() -> Data:
  Maybe<&2, Mm.Buffers>

def Vs() -> Data:
  List<&2, U32>

def Same(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32) -> Data:
  {Mm.Buffers.at(w, b) == Mm.Buffers.at(v, b) : Mb()}

# the memory, the arrays and the code are as they were
def Still(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Same(v, w, 1), Gc.And(Same(v, w, 2), Same(v, w, 3))), {W.Size(w, 0) == W.Size(v, 0) : Mu()})

def then(+u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, a: Still(u, v), b: Still(v, w)) -> Still(u, w):
  match a b:
    case Tuple{Tuple{+a1, Tuple{+a2, +a3}}, +a0} Tuple{Tuple{+b1, Tuple{+b2, +b3}}, +b0}:
      ((Equal.trans(Mb(), Mm.Buffers.at(w, 1), Mm.Buffers.at(v, 1), Mm.Buffers.at(u, 1), b1, a1), (Equal.trans(Mb(), Mm.Buffers.at(w, 2), Mm.Buffers.at(v, 2), Mm.Buffers.at(u, 2), b2, a2), Equal.trans(Mb(), Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(u, 3), b3, a3))),
        Equal.trans(Mu(), W.Size(w, 0), W.Size(v, 0), W.Size(u, 0), b0, a0))

# The stores
# ----------

def and.fst(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a b h:
    case True{} _ _:
      {==}
    case False{} True{} h:
      h
    case False{} False{} h:
      h

def and.snd(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a b h:
    case True{} _ h:
      h
    case False{} True{} _:
      {==}
    case False{} False{} h:
      h

def calm.at(ts: T.Touches(), +t: T.Touch, h: Jc.Yes(Jc.All.calm(ts)), g: Ts.In(t, ts)) -> Jc.Yes(Jc.Touch.calm(t)):
  match ts g:
    case Nil{} g:
      Empty.absurd(Jc.Yes(Jc.Touch.calm(t)), g)
    case Con{+y, +rest} Inl{e}:
      %Equal.sym(T.Touch, t, y, e) : Jc.Yes(Jc.Touch.calm(_))
      and.fst(Jc.Touch.calm(y), Jc.All.calm(rest), h)
    case Con{+y, +rest} Inr{g}:
      calm.at(rest, t, and.snd(Jc.Touch.calm(y), Jc.All.calm(rest), h), g)

def other(+b: U32, +c: U32, +n: {U32.is_eq(b, 0) == False{} : Bool}, h: {U32.is_eq(c, 0) == True{} : Bool}) -> {U32.is_eq(b, c) == False{} : Bool}:
  %Equal.sym(U32, c, 0, Q.eq.of(c, 0, h)) : {U32.is_eq(b, _) == False{} : Bool}
  n

def after(cs: Sr.Stores(), +ts: T.Touches(), +v: Mm.Buffers, +b: U32, +n: {U32.is_eq(b, 0) == False{} : Bool}, +h: Jc.Yes(Jc.All.calm(ts)), m: Bo.Made(cs, ts), t: Sr.There(cs, v)) -> Same(v, Sr.After(cs, v), b):
  match cs m t:
    case Nil{} _ _:
      {==}
    case Con{Sr.Store{+c, +j, +x}, +rest} Tuple{+g, +m} Tuple{+a, +t}:
      Equal.trans(Mb(), Mm.Buffers.at(Sr.After(Con{Sr.Store{c, j, x}, rest}, v), b), Mm.Buffers.at(Sr.After(rest, v), b), Mm.Buffers.at(v, b),
        Ls.at.stays(Sr.After(rest, v), c, j, x, Sr.After(Con{Sr.Store{c, j, x}, rest}, v), b, Sr.write(rest, v, c, j, x, t, a), other(b, c, n, calm.at(ts, T.Touch{True{}, c, j}, h, g))), after(rest, ts, v, b, n, h, m, t))

def self(ts: T.Touches(), +v: Mm.Buffers) -> Bo.All(ts, v, v):
  match ts:
    case Nil{}:
      Unit{}
    case Con{T.Touch{False{}, +b, +i}, +rest}:
      ({==}, self(rest, v))
    case Con{T.Touch{True{}, +b, +i}, +rest}:
      (Inl{{==}}, self(rest, v))

def still(+v: Mm.Buffers, +v2: Mm.Buffers, +w: Mm.Buffers, +ts: T.Touches(), +h: Jc.Yes(Jc.All.calm(ts)), d: Sigma<&2, &2, Sr.Stores(), cs => Bo.Done(v, v, ts, v2, w, cs)>) -> Still(v, v2):
  (+cs, ((+e, _), ((+a, _), +m))) = d
  %Equal.sym(Mm.Buffers, v2, Sr.After(cs, v), e) : Still(v, _)
  ((after(cs, ts, v, 1, {==}, h, m, a), (after(cs, ts, v, 2, {==}, h, m, a), after(cs, ts, v, 3, {==}, h, m, a))), Sr.after.size(cs, v, 0, a))

# The turn
# --------

def calm(d: S.Cpu, +two: Nat, +v: Mm.Buffers, +vm: Vs(), fm: Tr.From(two, vm, d), h: Sp.Sprung(d, v)) -> Jc.Yes(Jc.All.calm(Bo.Touches(Ma.Turn(), 0, vm, v))):
  match d fm h:
    case S.Cpu{+pc, _, _, _, _} Tuple{+f, Tuple{Tuple{+hp, _}, _}} Tuple{+k, Tuple{+r, +s}}:
      Jc.turn(vm, v, pc, k, Ov.fits.full(vm, f), hp, r, s)

def ran(+v: Mm.Buffers, +vm: Vs(), +ws: Vs(), +v2: Mm.Buffers, +h: Jc.Yes(Jc.All.calm(Bo.Touches(Ma.Turn(), 0, vm, v))), e: Bo.Ends(Ma.Turn(), 0, vm, v, v, ws, v2)) -> Still(v, v2):
  (+u, (_, d)) = e
  still(v, v2, u, Bo.Touches(Ma.Turn(), 0, vm, v), h, d)

# LEMMA
def jump(+d: S.Cpu, +two: Nat, +v: Mm.Buffers, +vm: Vs(), +ws: Vs(), +v2: Mm.Buffers, +fm: Tr.From(two, vm, d), +run: {Me.Code.run(Ma.Turn(), 0, 0, 0, vm, v) == Some{Me.St{ws, v2}} : Maybe<&2, Me.St>}, +lp: Su.Leaps(ws, v2)) -> Still(v, v2):
  ran(v, vm, ws, v2, calm(d, two, v, vm, fm, Su.sprung.on(d, two, v, vm, ws, v2, fm, run, lp)), Bo.run(Ma.Turn(), 0, vm, v, v, ws, v2, run, self(Bo.Touches(Ma.Turn(), 0, vm, v), v)))
