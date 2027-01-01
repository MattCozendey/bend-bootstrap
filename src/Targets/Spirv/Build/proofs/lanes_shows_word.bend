# lanes: one more link before the end of a pass is one more link in what the lane saves
# =====================================================================================
#
# Without room the lane writes the link full or short, and then it ends the pass and saves. LEMMA out: what it saves then is what it would save without this write, with this link.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_known_on.bend as Ko
import ./lanes_steps_known.bend as Kn
import ./lanes_records_links.bend as Rl
import ./lanes_save_plain.bend as Sp
import ./lanes_save_sees.bend as Sv
import ./lanes_saves_on.bend as So
import ./lanes_steps.bend as T
import ./lanes_shows_late.bend as La
import ./lanes_shows_tail.bend as Ta
import ./lanes_shows_ends.bend as Ed
import ./lanes_shows_swap.bend as Sy
import ./lanes_shows_quiet.bend as Qu

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

# the link is full or short of ../../Machine/group.bend
def Tells(+j: Nat) -> Data:
  Gc.Alt({j == 87n : Nat}, {j == 89n : Nat})

def Spot(+two: Nat, +j: Nat) -> U32:
  U32.add(Gr.U(Ed.Lk(two)), Gr.U(j))

# v with this link
def Told(+two: Nat, +j: Nat, +x: U32, +v: Bs()) -> Bs():
  St.Do(v, 0, Spot(two, j), x)

def low(+j: Nat, h: Tells(j)) -> Gc.Le(1n+j, 128n):
  match h:
    case Inl{e}:
      %Equal.sym(Nat, j, 87n, e) : Gc.Le(1n+_, 128n)
      {==}
    case Inr{e}:
      %Equal.sym(Nat, j, 89n, e) : Gc.Le(1n+_, 128n)
      {==}

def other(+j: Nat, h: Tells(j)) -> Sv.Other(Gr.U(j)):
  match h:
    case Inl{e}:
      %Equal.sym(Nat, j, 87n, e) : Sv.Other(Gr.U(_))
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
    case Inr{e}:
      %Equal.sym(Nat, j, 89n, e) : Sv.Other(Gr.U(_))
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))

# The word is none of those that the end writes
# ---------------------------------------------

def over.not(as: St.Stores(), +cs: St.Stores(), +b: U32, +i: U32, h: {St.Not(as, b, i) == True{} : Bool}, +g: {St.Not(cs, b, i) == True{} : Bool}) -> {St.Not(Kn.Over(as, cs), b, i) == True{} : Bool}:
  match as h:
    case Nil{} _:
      g
    case Con{St.Store{+c, +k, _}, +rest} +h:
      K.and.i(Bool.not(St.Same(c, k, b, i)), St.Not(Kn.Over(rest, cs), b, i), K.and.l(Bool.not(St.Same(c, k, b, i)), St.Not(rest, b, i), h), over.not(rest, cs, b, i, K.and.r(Bool.not(St.Same(c, k, b, i)), St.Not(rest, b, i), h), g))

def save.not.of(+two: Nat, +ws: Vs(), +m: Bs(), +j: Nat, +t: Tells(j), +rl: Rl.Links(Ed.Lk(two)), +lo: Gc.Le(64n, Ed.Lk(two))) -> {St.Not(So.Puts(two, ws, m), 0, Spot(two, j)) == True{} : Bool}:
  +i = Nat.add(Ed.Lk(two), j)
  over.not(Sp.Up(Gr.U(Ed.Lk(two)), T.D(ws, G.Ripe()), T.D(ws, G.Ent()), T.D(ws, G.Join()), T.D(ws, G.Spec()), So.Fc.on(two, ws, m), T.D(ws, G.Ready())), Kn.Over(Sp.Low(T.D(ws, Ma.Pc()), T.D(ws, Ma.Fp()), T.D(ws, Ma.Alt()), T.D(ws, Ma.Sp()), T.D(ws, Ma.Acc())), Nil{}), 0, Spot(two, j),
    Sv.up.not(Gr.U(Ed.Lk(two)), T.D(ws, G.Ripe()), T.D(ws, G.Ent()), T.D(ws, G.Join()), T.D(ws, G.Spec()), So.Fc.on(two, ws, m), T.D(ws, G.Ready()), Spot(two, j), Sv.six.other(Gr.U(Ed.Lk(two)), Gr.U(j), other(j, t))),
    over.not(Sp.Low(T.D(ws, Ma.Pc()), T.D(ws, Ma.Fp()), T.D(ws, Ma.Alt()), T.D(ws, Ma.Sp()), T.D(ws, Ma.Acc())), Nil{}, 0, Spot(two, j), (%Gr.nat(Ed.Lk(two), j) : {St.Not(Sp.Low(T.D(ws, Ma.Pc()), T.D(ws, Ma.Fp()), T.D(ws, Ma.Alt()), T.D(ws, Ma.Sp()), T.D(ws, Ma.Acc())), 0, _) == True{} : Bool};
      Sv.low.not(T.D(ws, Ma.Pc()), T.D(ws, Ma.Fp()), T.D(ws, Ma.Alt()), T.D(ws, Ma.Sp()), T.D(ws, Ma.Acc()), i, K.le.trans(16n, 64n, i, {==}, K.le.trans(64n, Ed.Lk(two), i, lo, K.le.add(Ed.Lk(two), j))), Rl.fits(Ed.Lk(two), j, rl, low(j, t)))), {==}))

def links.low(+lk: Nat, h: Rl.Links(lk)) -> Gc.Le(64n, lk):
  (_, l) = h
  l

def save.not(+two: Nat, +ws: Vs(), +m: Bs(), +j: Nat, +s: So.Sized(two, m), +t: Tells(j)) -> {St.Not(So.Puts(two, ws, m), 0, Spot(two, j)) == True{} : Bool}:
  save.not.of(two, ws, m, j, t, So.links.of(two, m, s), links.low(Ed.Lk(two), So.links.of(two, m, s)))

# What the save asks of the record of the first call that was not offered
# -----------------------------------------------------------------------

# the two links are odd, and a word of a record is even
def odd(f: Nat, +j: Nat, lf: Gc.Le(f, 8n), h: Tells(j)) -> {U32.is_eq(Gr.U(j), U32.add(64, O.Left(Gr.U(f), 1n))) == False{} : Bool}:
  match f lf h:
    case 0n _ Inl{e}:
      %Equal.sym(Nat, j, 87n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(0n), 1n))) == False{} : Bool}
      {==}
    case 0n _ Inr{e}:
      %Equal.sym(Nat, j, 89n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(0n), 1n))) == False{} : Bool}
      {==}
    case 1n _ Inl{e}:
      %Equal.sym(Nat, j, 87n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(1n), 1n))) == False{} : Bool}
      {==}
    case 1n _ Inr{e}:
      %Equal.sym(Nat, j, 89n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(1n), 1n))) == False{} : Bool}
      {==}
    case 2n _ Inl{e}:
      %Equal.sym(Nat, j, 87n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(2n), 1n))) == False{} : Bool}
      {==}
    case 2n _ Inr{e}:
      %Equal.sym(Nat, j, 89n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(2n), 1n))) == False{} : Bool}
      {==}
    case 3n _ Inl{e}:
      %Equal.sym(Nat, j, 87n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(3n), 1n))) == False{} : Bool}
      {==}
    case 3n _ Inr{e}:
      %Equal.sym(Nat, j, 89n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(3n), 1n))) == False{} : Bool}
      {==}
    case 4n _ Inl{e}:
      %Equal.sym(Nat, j, 87n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(4n), 1n))) == False{} : Bool}
      {==}
    case 4n _ Inr{e}:
      %Equal.sym(Nat, j, 89n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(4n), 1n))) == False{} : Bool}
      {==}
    case 5n _ Inl{e}:
      %Equal.sym(Nat, j, 87n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(5n), 1n))) == False{} : Bool}
      {==}
    case 5n _ Inr{e}:
      %Equal.sym(Nat, j, 89n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(5n), 1n))) == False{} : Bool}
      {==}
    case 6n _ Inl{e}:
      %Equal.sym(Nat, j, 87n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(6n), 1n))) == False{} : Bool}
      {==}
    case 6n _ Inr{e}:
      %Equal.sym(Nat, j, 89n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(6n), 1n))) == False{} : Bool}
      {==}
    case 7n _ Inl{e}:
      %Equal.sym(Nat, j, 87n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(7n), 1n))) == False{} : Bool}
      {==}
    case 7n _ Inr{e}:
      %Equal.sym(Nat, j, 89n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(7n), 1n))) == False{} : Bool}
      {==}
    case 8n _ Inl{e}:
      %Equal.sym(Nat, j, 87n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(8n), 1n))) == False{} : Bool}
      {==}
    case 8n _ Inr{e}:
      %Equal.sym(Nat, j, 89n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(8n), 1n))) == False{} : Bool}
      {==}
    case 9n+_ lf _:
      K.ff({U32.is_eq(Gr.U(j), U32.add(64, O.Left(Gr.U(f), 1n))) == False{} : Bool}, lf)

def rec.place(+two: Nat, +f: Nat) -> U32:
  U32.add(Gr.U(Ed.Lk(two)), U32.add(64, O.Left(Gr.U(f), 1n)))

def rec.same(+two: Nat, +ws: Vs(), +m: Bs(), +j: Nat, +x: U32, +f: Nat, +hf: {T.D(ws, G.Fc()) == Gr.U(f) : U32}, +lf: Gc.Le(f, 8n), +i: W.In(m, 0, Spot(two, j)), +t: Tells(j)) -> {So.Rec(two, ws, Told(two, j, x, m)) == So.Rec(two, ws, m) : U32}:
  %Equal.sym(U32, T.D(ws, G.Fc()), Gr.U(f), hf) : {Pw.Val(Me.Read(Told(two, j, x, m), 0, So.At.rec(two, _))) == Pw.Val(Me.Read(m, 0, So.At.rec(two, _))) : U32}
  Equal.cong(Maybe<&2, U32>, U32, z => Pw.Val(z), Me.Read(Told(two, j, x, m), 0, rec.place(two, f)), Me.Read(m, 0, rec.place(two, f)), Pp.stays(m, 0, Spot(two, j), x, 0, rec.place(two, f), i, T.far(Gr.U(Ed.Lk(two)), Gr.U(j), U32.add(64, O.Left(Gr.U(f), 1n)), odd(f, j, lf, t))))

def puts.same(+two: Nat, +ws: Vs(), +m: Bs(), +n: Bs(), e: {So.Rec(two, ws, n) == So.Rec(two, ws, m) : U32}) -> {So.Puts(two, ws, n) == So.Puts(two, ws, m) : St.Stores()}:
  Equal.cong(U32, St.Stores(), r => Sv.Writes(Ed.Lk(two), T.D(ws, Ma.Pc()), T.D(ws, Ma.Fp()), T.D(ws, Ma.Alt()), T.D(ws, Ma.Sp()), T.D(ws, Ma.Acc()), T.D(ws, G.Ripe()), T.D(ws, G.Ent()), T.D(ws, G.Join()), T.D(ws, G.Spec()), Sp.Fc.now(Bool.and(So.Asks(ws), U32.is_eq(r, 0)), T.D(ws, G.Fc())), T.D(ws, G.Ready()), Nil{}), So.Rec(two, ws, n), So.Rec(two, ws, m), e)

# The end, and the save
# ---------------------

def at.link(+two: Nat, +m: Bs(), +j: Nat, +s: So.Sized(two, m), +t: Tells(j)) -> W.In(m, 0, Spot(two, j)):
  So.link.at(two, m, j, s, low(j, t))

def last(+two: Nat, +p: La.Two, +g: Ta.Gave, +t: U32, +i: Nat, +v: Bs(), +j: Nat, +x: U32, +f30: {Nu.fits(Nm.n30(), Ko.Size(two)) == True{} : Bool}, +s: So.Sized(two, v), +h: Tells(j), +lo: Gc.Le(64n, i), +li: Ta.Within(g, i, Ed.Lk(two)), +tp: St.There(La.Puts(p, t), v), +tg: St.There(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v))) ->
  {Ed.Last(p, g, t, i, Told(two, j, x, v)) == Told(two, j, x, Ed.Last(p, g, t, i, v)) : Bs()}:
  +q = Spot(two, j)
  +v1 = {St.After(La.Puts(p, t), v) : Bs()}
  +gs = {Ta.Gives(g, Gr.U(i)) : St.Stores()}
  +n = {(%Gr.nat(Ed.Lk(two), j) : {St.Not(Ta.Gives(g, Gr.U(i)), 0, _) == True{} : Bool}; Ed.no.frame(g, Nat.add(Ed.Lk(two), j), i, Ed.Lk(two), lo, Rl.fits(Ed.Lk(two), j, So.links.of(two, v, s), low(j, h)), Ed.fits.links(two, f30), Inr{K.le.add(Ed.Lk(two), j)}, li)) : {St.Not(Ta.Gives(g, Gr.U(i)), 0, Spot(two, j)) == True{} : Bool}}
  Equal.trans(Bs(), St.After(gs, St.After(La.Puts(p, t), Told(two, j, x, v))), St.After(gs, St.Do(v1, 0, q, x)), St.Do(St.After(gs, v1), 0, q, x),
    Equal.cong(Bs(), Bs(), z => St.After(Ta.Gives(g, Gr.U(i)), z), St.After(La.Puts(p, t), Told(two, j, x, v)), St.Do(v1, 0, q, x), Equal.sym(Bs(), St.Do(v1, 0, q, x), St.After(La.Puts(p, t), Told(two, j, x, v)), Sy.below(La.Puts(p, t), v, 0, q, x, at.link(two, v, j, s, h), tp, Ed.no.memory(p, t, q)))),
    Equal.sym(Bs(), St.Do(St.After(gs, v1), 0, q, x), St.After(gs, St.Do(v1, 0, q, x)), Sy.below(gs, v1, 0, q, x, at.link(two, v1, j, Qu.sized.after(two, La.Puts(p, t), v, tp, s), h), tg, n)))

def saved(+two: Nat, +ws: Vs(), +m: Bs(), +j: Nat, +x: U32, +f: Nat, +hf: {T.D(ws, G.Fc()) == Gr.U(f) : U32}, +lf: Gc.Le(f, 8n), +s: So.Sized(two, m), +h: Tells(j)) -> {So.Out(two, ws, Told(two, j, x, m)) == Told(two, j, x, So.Out(two, ws, m)) : Bs()}:
  +q = Spot(two, j)
  +i = {at.link(two, m, j, s, h) : W.In(m, 0, Spot(two, j))}
  Equal.trans(Bs(), St.After(So.Puts(two, ws, Told(two, j, x, m)), Told(two, j, x, m)), St.After(So.Puts(two, ws, m), Told(two, j, x, m)), St.Do(So.Out(two, ws, m), 0, q, x),
    Equal.cong(St.Stores(), Bs(), z => St.After(z, Told(two, j, x, m)), So.Puts(two, ws, Told(two, j, x, m)), So.Puts(two, ws, m), puts.same(two, ws, m, Told(two, j, x, m), rec.same(two, ws, m, j, x, f, hf, lf, i, h))),
    Equal.sym(Bs(), St.Do(So.Out(two, ws, m), 0, q, x), St.After(So.Puts(two, ws, m), St.Do(m, 0, q, x)), Sy.below(So.Puts(two, ws, m), m, 0, q, x, i, So.there(two, ws, m, s), save.not(two, ws, m, j, s, h))))

# LEMMA. f: where the offers end
def out(+two: Nat, +ws: Vs(), +p: La.Two, +g: Ta.Gave, +t: U32, +i: Nat, +v: Bs(), +j: Nat, +x: U32, +f: Nat, +hf: {T.D(ws, G.Fc()) == Gr.U(f) : U32}, +lf: Gc.Le(f, 8n), +f30: {Nu.fits(Nm.n30(), Ko.Size(two)) == True{} : Bool}, +s: So.Sized(two, v), +h: Tells(j), +lo: Gc.Le(64n, i), +li: Ta.Within(g, i, Ed.Lk(two)), +tp: St.There(La.Puts(p, t), v), +tg: St.There(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v))) ->
  {So.Out(two, ws, Ed.Last(p, g, t, i, Told(two, j, x, v))) == Told(two, j, x, So.Out(two, ws, Ed.Last(p, g, t, i, v))) : Bs()}:
  +sl = {Qu.sized.after(two, Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v), tg, Qu.sized.after(two, La.Puts(p, t), v, tp, s)) : So.Sized(two, Ed.Last(p, g, t, i, v))}
  Equal.trans(Bs(), So.Out(two, ws, Ed.Last(p, g, t, i, Told(two, j, x, v))), So.Out(two, ws, Told(two, j, x, Ed.Last(p, g, t, i, v))), Told(two, j, x, So.Out(two, ws, Ed.Last(p, g, t, i, v))),
    Equal.cong(Bs(), Bs(), z => So.Out(two, ws, z), Ed.Last(p, g, t, i, Told(two, j, x, v)), Told(two, j, x, Ed.Last(p, g, t, i, v)), last(two, p, g, t, i, v, j, x, f30, s, h, lo, li, tp, tg)),
    saved(two, ws, Ed.Last(p, g, t, i, v), j, x, f, hf, lf, sl, h))
