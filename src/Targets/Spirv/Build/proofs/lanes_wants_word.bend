# lanes: the link base or many before the end of a pass is this link in what the lane saves
# =========================================================================================
#
# As ./lanes_shows_word.bend, for the links that Pieces.want of ../../Machine/group.bend writes. LEMMA out: what the lane saves then is what it would save without this write, with this link.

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
import ./lanes_shows_word.bend as Wd
import ./lanes_links_sims.bend as Ls

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def other(+j: Nat, h: Ls.Tells(j)) -> Sv.Other(Gr.U(j)):
  match h:
    case Inl{e}:
      %Equal.sym(Nat, j, 54n, e) : Sv.Other(Gr.U(_))
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
    case Inr{e}:
      %Equal.sym(Nat, j, 55n, e) : Sv.Other(Gr.U(_))
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))

# The word is none of those that the end writes
# ---------------------------------------------

def save.not.of(+two: Nat, +ws: Vs(), +m: Bs(), +j: Nat, +t: Ls.Tells(j), +rl: Rl.Links(Ed.Lk(two)), +lo: Gc.Le(64n, Ed.Lk(two))) -> {St.Not(So.Puts(two, ws, m), 0, Wd.Spot(two, j)) == True{} : Bool}:
  +i = Nat.add(Ed.Lk(two), j)
  Wd.over.not(Sp.Up(Gr.U(Ed.Lk(two)), T.D(ws, G.Ripe()), T.D(ws, G.Ent()), T.D(ws, G.Join()), T.D(ws, G.Spec()), So.Fc.on(two, ws, m), T.D(ws, G.Ready())), Kn.Over(Sp.Low(T.D(ws, Ma.Pc()), T.D(ws, Ma.Fp()), T.D(ws, Ma.Alt()), T.D(ws, Ma.Sp()), T.D(ws, Ma.Acc())), Nil{}), 0, Wd.Spot(two, j),
    Sv.up.not(Gr.U(Ed.Lk(two)), T.D(ws, G.Ripe()), T.D(ws, G.Ent()), T.D(ws, G.Join()), T.D(ws, G.Spec()), So.Fc.on(two, ws, m), T.D(ws, G.Ready()), Wd.Spot(two, j), Sv.six.other(Gr.U(Ed.Lk(two)), Gr.U(j), other(j, t))),
    Wd.over.not(Sp.Low(T.D(ws, Ma.Pc()), T.D(ws, Ma.Fp()), T.D(ws, Ma.Alt()), T.D(ws, Ma.Sp()), T.D(ws, Ma.Acc())), Nil{}, 0, Wd.Spot(two, j), (%Gr.nat(Ed.Lk(two), j) : {St.Not(Sp.Low(T.D(ws, Ma.Pc()), T.D(ws, Ma.Fp()), T.D(ws, Ma.Alt()), T.D(ws, Ma.Sp()), T.D(ws, Ma.Acc())), 0, _) == True{} : Bool};
      Sv.low.not(T.D(ws, Ma.Pc()), T.D(ws, Ma.Fp()), T.D(ws, Ma.Alt()), T.D(ws, Ma.Sp()), T.D(ws, Ma.Acc()), i, K.le.trans(16n, 64n, i, {==}, K.le.trans(64n, Ed.Lk(two), i, lo, K.le.add(Ed.Lk(two), j))), Rl.fits(Ed.Lk(two), j, rl, Ls.low(j, t)))), {==}))

def save.not(+two: Nat, +ws: Vs(), +m: Bs(), +j: Nat, +s: So.Sized(two, m), +t: Ls.Tells(j)) -> {St.Not(So.Puts(two, ws, m), 0, Wd.Spot(two, j)) == True{} : Bool}:
  save.not.of(two, ws, m, j, t, So.links.of(two, m, s), Wd.links.low(Ed.Lk(two), So.links.of(two, m, s)))

# What the save asks of the record of the first call that was not offered
# -----------------------------------------------------------------------

# the links are before the records
def odd(f: Nat, +j: Nat, lf: Gc.Le(f, 8n), h: Ls.Tells(j)) -> {U32.is_eq(Gr.U(j), U32.add(64, O.Left(Gr.U(f), 1n))) == False{} : Bool}:
  match f lf h:
    case 0n _ Inl{e}:
      %Equal.sym(Nat, j, 54n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(0n), 1n))) == False{} : Bool}
      {==}
    case 0n _ Inr{e}:
      %Equal.sym(Nat, j, 55n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(0n), 1n))) == False{} : Bool}
      {==}
    case 1n _ Inl{e}:
      %Equal.sym(Nat, j, 54n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(1n), 1n))) == False{} : Bool}
      {==}
    case 1n _ Inr{e}:
      %Equal.sym(Nat, j, 55n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(1n), 1n))) == False{} : Bool}
      {==}
    case 2n _ Inl{e}:
      %Equal.sym(Nat, j, 54n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(2n), 1n))) == False{} : Bool}
      {==}
    case 2n _ Inr{e}:
      %Equal.sym(Nat, j, 55n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(2n), 1n))) == False{} : Bool}
      {==}
    case 3n _ Inl{e}:
      %Equal.sym(Nat, j, 54n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(3n), 1n))) == False{} : Bool}
      {==}
    case 3n _ Inr{e}:
      %Equal.sym(Nat, j, 55n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(3n), 1n))) == False{} : Bool}
      {==}
    case 4n _ Inl{e}:
      %Equal.sym(Nat, j, 54n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(4n), 1n))) == False{} : Bool}
      {==}
    case 4n _ Inr{e}:
      %Equal.sym(Nat, j, 55n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(4n), 1n))) == False{} : Bool}
      {==}
    case 5n _ Inl{e}:
      %Equal.sym(Nat, j, 54n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(5n), 1n))) == False{} : Bool}
      {==}
    case 5n _ Inr{e}:
      %Equal.sym(Nat, j, 55n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(5n), 1n))) == False{} : Bool}
      {==}
    case 6n _ Inl{e}:
      %Equal.sym(Nat, j, 54n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(6n), 1n))) == False{} : Bool}
      {==}
    case 6n _ Inr{e}:
      %Equal.sym(Nat, j, 55n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(6n), 1n))) == False{} : Bool}
      {==}
    case 7n _ Inl{e}:
      %Equal.sym(Nat, j, 54n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(7n), 1n))) == False{} : Bool}
      {==}
    case 7n _ Inr{e}:
      %Equal.sym(Nat, j, 55n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(7n), 1n))) == False{} : Bool}
      {==}
    case 8n _ Inl{e}:
      %Equal.sym(Nat, j, 54n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(8n), 1n))) == False{} : Bool}
      {==}
    case 8n _ Inr{e}:
      %Equal.sym(Nat, j, 55n, e) : {U32.is_eq(Gr.U(_), U32.add(64, O.Left(Gr.U(8n), 1n))) == False{} : Bool}
      {==}
    case 9n+_ lf _:
      K.ff({U32.is_eq(Gr.U(j), U32.add(64, O.Left(Gr.U(f), 1n))) == False{} : Bool}, lf)

def rec.same(+two: Nat, +ws: Vs(), +m: Bs(), +j: Nat, +x: U32, +f: Nat, +hf: {T.D(ws, G.Fc()) == Gr.U(f) : U32}, +lf: Gc.Le(f, 8n), +i: W.In(m, 0, Wd.Spot(two, j)), +t: Ls.Tells(j)) -> {So.Rec(two, ws, Wd.Told(two, j, x, m)) == So.Rec(two, ws, m) : U32}:
  %Equal.sym(U32, T.D(ws, G.Fc()), Gr.U(f), hf) : {Pw.Val(Me.Read(Wd.Told(two, j, x, m), 0, So.At.rec(two, _))) == Pw.Val(Me.Read(m, 0, So.At.rec(two, _))) : U32}
  Equal.cong(Maybe<&2, U32>, U32, z => Pw.Val(z), Me.Read(Wd.Told(two, j, x, m), 0, Wd.rec.place(two, f)), Me.Read(m, 0, Wd.rec.place(two, f)), Pp.stays(m, 0, Wd.Spot(two, j), x, 0, Wd.rec.place(two, f), i, T.far(Gr.U(Ed.Lk(two)), Gr.U(j), U32.add(64, O.Left(Gr.U(f), 1n)), odd(f, j, lf, t))))

# The end, and the save
# ---------------------

def at.link(+two: Nat, +m: Bs(), +j: Nat, +s: So.Sized(two, m), +t: Ls.Tells(j)) -> W.In(m, 0, Wd.Spot(two, j)):
  So.link.at(two, m, j, s, Ls.low(j, t))

def last(+two: Nat, +p: La.Two, +g: Ta.Gave, +t: U32, +i: Nat, +v: Bs(), +j: Nat, +x: U32, +f30: {Nu.fits(Nm.n30(), Ko.Size(two)) == True{} : Bool}, +s: So.Sized(two, v), +h: Ls.Tells(j), +lo: Gc.Le(64n, i), +li: Ta.Within(g, i, Ed.Lk(two)), +tp: St.There(La.Puts(p, t), v), +tg: St.There(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v))) ->
  {Ed.Last(p, g, t, i, Wd.Told(two, j, x, v)) == Wd.Told(two, j, x, Ed.Last(p, g, t, i, v)) : Bs()}:
  +q = Wd.Spot(two, j)
  +v1 = {St.After(La.Puts(p, t), v) : Bs()}
  +gs = {Ta.Gives(g, Gr.U(i)) : St.Stores()}
  +n = {(%Gr.nat(Ed.Lk(two), j) : {St.Not(Ta.Gives(g, Gr.U(i)), 0, _) == True{} : Bool}; Ed.no.frame(g, Nat.add(Ed.Lk(two), j), i, Ed.Lk(two), lo, Rl.fits(Ed.Lk(two), j, So.links.of(two, v, s), Ls.low(j, h)), Ed.fits.links(two, f30), Inr{K.le.add(Ed.Lk(two), j)}, li)) : {St.Not(Ta.Gives(g, Gr.U(i)), 0, Wd.Spot(two, j)) == True{} : Bool}}
  Equal.trans(Bs(), St.After(gs, St.After(La.Puts(p, t), Wd.Told(two, j, x, v))), St.After(gs, St.Do(v1, 0, q, x)), St.Do(St.After(gs, v1), 0, q, x),
    Equal.cong(Bs(), Bs(), z => St.After(Ta.Gives(g, Gr.U(i)), z), St.After(La.Puts(p, t), Wd.Told(two, j, x, v)), St.Do(v1, 0, q, x), Equal.sym(Bs(), St.Do(v1, 0, q, x), St.After(La.Puts(p, t), Wd.Told(two, j, x, v)), Sy.below(La.Puts(p, t), v, 0, q, x, at.link(two, v, j, s, h), tp, Ed.no.memory(p, t, q)))),
    Equal.sym(Bs(), St.Do(St.After(gs, v1), 0, q, x), St.After(gs, St.Do(v1, 0, q, x)), Sy.below(gs, v1, 0, q, x, at.link(two, v1, j, Qu.sized.after(two, La.Puts(p, t), v, tp, s), h), tg, n)))

def saved(+two: Nat, +ws: Vs(), +m: Bs(), +j: Nat, +x: U32, +f: Nat, +hf: {T.D(ws, G.Fc()) == Gr.U(f) : U32}, +lf: Gc.Le(f, 8n), +s: So.Sized(two, m), +h: Ls.Tells(j)) -> {So.Out(two, ws, Wd.Told(two, j, x, m)) == Wd.Told(two, j, x, So.Out(two, ws, m)) : Bs()}:
  +q = Wd.Spot(two, j)
  +i = {at.link(two, m, j, s, h) : W.In(m, 0, Wd.Spot(two, j))}
  Equal.trans(Bs(), St.After(So.Puts(two, ws, Wd.Told(two, j, x, m)), Wd.Told(two, j, x, m)), St.After(So.Puts(two, ws, m), Wd.Told(two, j, x, m)), St.Do(So.Out(two, ws, m), 0, q, x),
    Equal.cong(St.Stores(), Bs(), z => St.After(z, Wd.Told(two, j, x, m)), So.Puts(two, ws, Wd.Told(two, j, x, m)), So.Puts(two, ws, m), Wd.puts.same(two, ws, m, Wd.Told(two, j, x, m), rec.same(two, ws, m, j, x, f, hf, lf, i, h))),
    Equal.sym(Bs(), St.Do(So.Out(two, ws, m), 0, q, x), St.After(So.Puts(two, ws, m), St.Do(m, 0, q, x)), Sy.below(So.Puts(two, ws, m), m, 0, q, x, i, So.there(two, ws, m, s), save.not(two, ws, m, j, s, h))))

# LEMMA. f: where the offers end
def out(+two: Nat, +ws: Vs(), +p: La.Two, +g: Ta.Gave, +t: U32, +i: Nat, +v: Bs(), +j: Nat, +x: U32, +f: Nat, +hf: {T.D(ws, G.Fc()) == Gr.U(f) : U32}, +lf: Gc.Le(f, 8n), +f30: {Nu.fits(Nm.n30(), Ko.Size(two)) == True{} : Bool}, +s: So.Sized(two, v), +h: Ls.Tells(j), +lo: Gc.Le(64n, i), +li: Ta.Within(g, i, Ed.Lk(two)), +tp: St.There(La.Puts(p, t), v), +tg: St.There(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v))) ->
  {So.Out(two, ws, Ed.Last(p, g, t, i, Wd.Told(two, j, x, v))) == Wd.Told(two, j, x, So.Out(two, ws, Ed.Last(p, g, t, i, v))) : Bs()}:
  +sl = {Qu.sized.after(two, Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v), tg, Qu.sized.after(two, La.Puts(p, t), v, tp, s)) : So.Sized(two, Ed.Last(p, g, t, i, v))}
  Equal.trans(Bs(), So.Out(two, ws, Ed.Last(p, g, t, i, Wd.Told(two, j, x, v))), So.Out(two, ws, Wd.Told(two, j, x, Ed.Last(p, g, t, i, v))), Wd.Told(two, j, x, So.Out(two, ws, Ed.Last(p, g, t, i, v))),
    Equal.cong(Bs(), Bs(), z => So.Out(two, ws, z), Ed.Last(p, g, t, i, Wd.Told(two, j, x, v)), Wd.Told(two, j, x, Ed.Last(p, g, t, i, v)), last(two, p, g, t, i, v, j, x, f30, s, h, lo, li, tp, tg)),
    saved(two, ws, Ed.Last(p, g, t, i, v), j, x, f, hf, lf, sl, h))
