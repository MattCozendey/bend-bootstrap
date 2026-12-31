# lanes: what stays when the lane shows
# =====================================
#
# A turn that shows writes registers, links and records. The words between them, from 64 up to the links, stay: there are the frames of the machine, with the words of the call.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/rows.bend as Ro
import ./lanes_clean_code.bend as Cc
import ./lanes_steps_known.bend as Kn
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/slice_view.bend as Vw
import ../../Machine/proofs/spots_far.bend as Sf
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_record_code.bend as Rc
import ./lanes_records.bend as Rs
import ./lanes_records_links.bend as Rl
import ./lanes_show_code.bend as Sc
import ./lanes_shows_run.bend as Sr

# One word
# --------

# the word i is one of the machine behind its registers, and before the links
def Slot(+lk: Nat, +i: Nat) -> Data:
  Gc.And(Gc.Le(64n, i), Gc.Le(1n+i, lk))

def slot.fits(+lk: Nat, +i: Nat, +k: Rl.Links(lk), s: Slot(lk, i)) -> Pc.Fits(i):
  (+f, _) = k
  (_, +l) = s
  N.fits.le(Nu.n32(), i, Nat.add(lk, 128n), K.le.trans(i, lk, Nat.add(lk, 128n), Li.le([i, lk], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (l, Unit{}), {==}), K.le.add(lk, 128n)), f)

def slot.high(+lk: Nat, +i: Nat, +k: Rl.Links(lk), +s: Slot(lk, i)) -> {U32.is_le(64, Gr.U(i)) == True{} : Bool}:
  (+l, _) = s
  Sf.le(64n, i, {==}, slot.fits(lk, i, k, s), l)

# no link is one of them
def clear(+lk: Nat, +q: Nat, +i: Nat, +k: Rl.Links(lk), +l: Gc.Le(1n+q, 128n), +s: Slot(lk, i)) -> {U32.is_eq(Rl.Link(lk, q), Gr.U(i)) == False{} : Bool}:
  (_, +h) = s
  +j = Nat.add(lk, q)
  Q.eq.sym(Gr.U(i), Gr.U(j), False{}, Vw.u.ne.if(U32.is_eq(Gr.U(i), Gr.U(j)), i, j, slot.fits(lk, i, k, s), Rl.fits(lk, q, k, l), K.le.lt(i, j, K.le.trans(1n+i, lk, j, h, K.le.add(lk, q))), {==}))

# Records
# -------

def rec.clear(+lk: Nat, +n: Nat, +i: Nat, +k: Rl.Links(lk), +l: Gc.Le(1n+n, 8n), +s: Slot(lk, i)) -> {Bool.not(U32.is_eq(Rc.Rec.at(Gr.U(lk), Gr.U(n)), Gr.U(i))) == True{} : Bool}:
  %Equal.sym(U32, Rc.Rec.at(Gr.U(lk), Gr.U(n)), Rl.Link(lk, Rl.Rec(n)), Rl.rec.is(lk, n)) : {Bool.not(U32.is_eq(_, Gr.U(i))) == True{} : Bool}
  Rl.no(U32.is_eq(Rl.Link(lk, Rl.Rec(n)), Gr.U(i)), clear(lk, Rl.Rec(n), i, k, K.le.trans(1n+Rl.Rec(n), 1n+Rl.Phase(n), 128n, Li.le([Nat.double(n)], [], Li.E.a{Li.E.k{65n}, Li.E.v{0n}}, Li.E.a{Li.E.k{66n}, Li.E.v{0n}}, Unit{}, {==}), Rl.few(n, l)), s))

def phase.clear(+lk: Nat, +n: Nat, +i: Nat, +k: Rl.Links(lk), +l: Gc.Le(1n+n, 8n), +s: Slot(lk, i)) -> {Bool.not(U32.is_eq(Rc.Phase.at(Gr.U(lk), Gr.U(n)), Gr.U(i))) == True{} : Bool}:
  %Equal.sym(U32, Rc.Phase.at(Gr.U(lk), Gr.U(n)), Rl.Link(lk, Rl.Phase(n)), Rl.phase.is(lk, n)) : {Bool.not(U32.is_eq(_, Gr.U(i))) == True{} : Bool}
  Rl.no(U32.is_eq(Rl.Link(lk, Rl.Phase(n)), Gr.U(i)), clear(lk, Rl.Phase(n), i, k, Rl.few(n, l), s))

def low.not(+i: U32, +h: {U32.is_le(64, i) == True{} : Bool}) -> {Bool.not(U32.is_eq(16, i)) == True{} : Bool}:
  Rl.no(U32.is_eq(16, i), Q.eq.sym(i, 16, False{}, Cc.far(i, 16, h, {==})))

def one.clear(e: Rs.One, +lk: Nat, +n: Nat, +a: Nat, +i: Nat, +k: Rl.Links(lk), +l: Gc.Le(1n+n, 8n), +s: Slot(lk, i)) -> {St.Not(Rs.One.recs(e, Gr.U(lk), Gr.U(n), a), 0, Gr.U(i)) == True{} : Bool}:
  match e:
    case Rs.One{False{}, _, _, _, _, _, _}:
      {==}
    case Rs.One{True{}, False{}, _, _, _, _, _}:
      +x = Bool.not(U32.is_eq(Rc.Phase.at(Gr.U(lk), Gr.U(n)), Gr.U(i)))
      +y = Bool.not(U32.is_eq(Rc.Rec.at(Gr.U(lk), Gr.U(n)), Gr.U(i)))
      K.and.i(x, Bool.and(y, True{}), phase.clear(lk, n, i, k, l, s), K.and.i(y, True{}, rec.clear(lk, n, i, k, l, s), {==}))
    case Rs.One{True{}, True{}, _, _, _, _, _}:
      +x = Bool.not(U32.is_eq(Rc.Phase.at(Gr.U(lk), Gr.U(n)), Gr.U(i)))
      +y = Bool.not(U32.is_eq(Rc.Rec.at(Gr.U(lk), Gr.U(n)), Gr.U(i)))
      +px = phase.clear(lk, n, i, k, l, s)
      +py = rec.clear(lk, n, i, k, l, s)
      +w = {Bool.and(y, Bool.and(x, Bool.and(y, True{}))) : Bool}
      K.and.i(Bool.not(U32.is_eq(16, Gr.U(i))), Bool.and(x, w), low.not(Gr.U(i), slot.high(lk, i, k, s)), K.and.i(x, w, px, K.and.i(y, Bool.and(x, Bool.and(y, True{})), py, K.and.i(x, Bool.and(y, True{}), px, K.and.i(y, True{}, py, {==})))))

# LEMMA: the records leave it
def records(es: Rs.Ones(), +lk: Nat, +n: Nat, +a: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +i: Nat, +k: Rl.Links(lk), +l: Gc.Le(Nat.add(n, Rl.Count(es)), 8n), +s: Slot(lk, i)) -> {St.Get(Rs.All(es, Gr.U(lk), Gr.U(n), a, cs), bs, 0, Gr.U(i)) == St.Get(cs, bs, 0, Gr.U(i)) : Maybe<&2, U32>}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      +l1 = Rl.head(n, Rl.Count(rest), l)
      +ps = Rs.One.recs(e, Gr.U(lk), Gr.U(n), a)
      Equal.trans(Maybe<&2, U32>, St.Get(Rs.All(rest, Gr.U(lk), U32.inc(Gr.U(n)), Rs.Next(e, a), Kn.Over(ps, cs)), bs, 0, Gr.U(i)), St.Get(Kn.Over(ps, cs), bs, 0, Gr.U(i)), St.Get(cs, bs, 0, Gr.U(i)),
        (%Equal.sym(U32, U32.inc(Gr.U(n)), Gr.U(1n+n), Rl.inc.is(n, l1)) : {St.Get(Rs.All(rest, Gr.U(lk), _, Rs.Next(e, a), Kn.Over(ps, cs)), bs, 0, Gr.U(i)) == St.Get(Kn.Over(ps, cs), bs, 0, Gr.U(i)) : Maybe<&2, U32>};
          records(rest, lk, 1n+n, Rs.Next(e, a), Kn.Over(ps, cs), bs, i, k, Rl.tail(n, Rl.Count(rest), l), s)), Kn.not.over(ps, cs, bs, 0, Gr.U(i), one.clear(e, lk, n, a, i, k, l1, s)))

# Show
# ----

def link.clear(+lk: Nat, +q: Nat, +i: Nat, +k: Rl.Links(lk), +l: Gc.Le(1n+q, 128n), +s: Slot(lk, i)) -> {Bool.and(Bool.not(U32.is_eq(U32.add(Gr.U(lk), Gr.U(q)), Gr.U(i))), True{}) == True{} : Bool}:
  %Gr.nat(lk, q) : {Bool.and(Bool.not(U32.is_eq(_, Gr.U(i))), True{}) == True{} : Bool}
  K.and.i(Bool.not(U32.is_eq(Rl.Link(lk, q), Gr.U(i))), True{}, Rl.no(U32.is_eq(Rl.Link(lk, q), Gr.U(i)), clear(lk, q, i, k, l, s)), {==})

def shorts.clear(t: Bool, m: Bool, b3: Bool, b0: Bool, +lk: Nat, +i: Nat, +k: Rl.Links(lk), +s: Slot(lk, i)) -> {St.Not(Sc.Shorts(t, m, b3, b0, Gr.U(lk)), 0, Gr.U(i)) == True{} : Bool}:
  match t m b3 b0:
    case False{} _ _ _:
      {==}
    case True{} True{} _ _:
      link.clear(lk, 87n, i, k, {==}, s)
    case True{} False{} True{} _:
      link.clear(lk, 87n, i, k, {==}, s)
    case True{} False{} False{} True{}:
      link.clear(lk, 89n, i, k, {==}, s)
    case True{} False{} False{} False{}:
      {==}

def nexts.low(q: Bool, g: Bool, +o: U32, +u: U32) -> {Kn.Lows(Sc.Nexts(q, g, o, u)) == True{} : Bool}:
  match q g:
    case False{} _:
      {==}
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}

def moves.low(b: Bool, +hp: U32, +st: U32, +lm: U32) -> {Kn.Lows(Sc.Moves(b, hp, st, lm)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def shown(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +lk: Nat, +hp: U32, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +i: Nat, +k: Rl.Links(lk), +s: Slot(lk, i)) ->
  {St.Get(Sc.Shown(b, q, g, t, m, b3, b0, Gr.U(lk), hp, tp, st, lm, nb, cs), bs, 0, Gr.U(i)) == St.Get(cs, bs, 0, Gr.U(i)) : Maybe<&2, U32>}:
  +p = Sc.Free(b, hp, st)
  +o = Sc.Free(b, tp, hp)
  +u = U32.add(o, nb)
  +c1 = Kn.Over(Sc.Moves(b, hp, st, lm), cs)
  +c2 = Kn.Over(Sc.Froze(p, o), c1)
  +c3 = Kn.Over(Sc.Nexts(q, g, o, u), c2)
  +w = St.Get(cs, bs, 0, Gr.U(i))
  +h = slot.high(lk, i, k, s)
  Equal.trans(Maybe<&2, U32>, St.Get(Kn.Over(Sc.Shorts(t, m, b3, b0, Gr.U(lk)), c3), bs, 0, Gr.U(i)), St.Get(c3, bs, 0, Gr.U(i)), w, Kn.not.over(Sc.Shorts(t, m, b3, b0, Gr.U(lk)), c3, bs, 0, Gr.U(i), shorts.clear(t, m, b3, b0, lk, i, k, s)),
    Equal.trans(Maybe<&2, U32>, St.Get(c3, bs, 0, Gr.U(i)), St.Get(c2, bs, 0, Gr.U(i)), w, Kn.far(Sc.Nexts(q, g, o, u), c2, bs, 0, Gr.U(i), h, nexts.low(q, g, o, u)),
      Equal.trans(Maybe<&2, U32>, St.Get(c2, bs, 0, Gr.U(i)), St.Get(c1, bs, 0, Gr.U(i)), w, Kn.far(Sc.Froze(p, o), c1, bs, 0, Gr.U(i), h, {==}), Kn.far(Sc.Moves(b, hp, st, lm), cs, bs, 0, Gr.U(i), h, moves.low(b, hp, st, lm)))))

# LEMMA: the whole turn leaves it
def slot(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +lk: Nat, +a: Nat, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +i: Nat, +k: Rl.Links(lk), +l: Gc.Le(Rl.Count(es), 8n), +s: Slot(lk, i)) ->
  {St.Get(Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(lk), a, tp, st, lm, nb, cs), bs, 0, Gr.U(i)) == St.Get(cs, bs, 0, Gr.U(i)) : Maybe<&2, U32>}:
  +c1 = Rs.All(es, Gr.U(lk), 0, a, cs)
  Equal.trans(Maybe<&2, U32>, St.Get(Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(lk), a, tp, st, lm, nb, cs), bs, 0, Gr.U(i)), St.Get(c1, bs, 0, Gr.U(i)), St.Get(cs, bs, 0, Gr.U(i)),
    shown(b, q, g, t, m, b3, b0, lk, S.Bytes(Rs.All.end(es, a)), tp, st, lm, nb, c1, bs, i, k, s), records(es, lk, 0n, a, cs, bs, i, k, l, s))
