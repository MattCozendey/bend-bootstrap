# lanes: what the lane has after it showed
# ========================================
#
# The words of ./lanes_shows_run.bend as the state of ./lanes_now.bend says them: the memory, the words of the call, and what the call holds. rel: where the links are; all that is said here is of the slice of the lane.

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
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/slice_view.bend as Vw
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_control.bend as Ct
import ./lanes_make_places.bend as Mp
import ./lanes_show_code.bend as Sc
import ./lanes_show_space.bend as Ss
import ./lanes_record_code.bend as Rc
import ./lanes_records.bend as Rs
import ./lanes_records_links.bend as Rl
import ./lanes_records_memory.bend as Rm
import ./lanes_records_all.bend as Ra
import ./lanes_records_kept.bend as Rk
import ./lanes_shows_run.bend as Sr

# The memory
# ----------

def after.over(ps: St.Stores(), +cs: St.Stores(), +bs: Mm.Buffers) -> {St.After(Kn.Over(ps, cs), bs) == St.After(ps, St.After(cs, bs)) : Mm.Buffers}:
  match ps:
    case Nil{}:
      {==}
    case Con{St.Store{+b, +i, +x}, +rest}:
      Equal.cong(Mm.Buffers, Mm.Buffers, v => St.Do(v, b, i, x), St.After(Kn.Over(rest, cs), bs), St.After(rest, St.After(cs, bs)), after.over(rest, cs, bs))

def none.two(as: St.Stores(), +cs: St.Stores(), +a: {Ct.None1(as) == True{} : Bool}, +b: {Ct.None1(cs) == True{} : Bool}) -> {Ct.None1(Kn.Over(as, cs)) == True{} : Bool}:
  match as:
    case Nil{}:
      b
    case Con{St.Store{+c, +i, +x}, +rest}:
      +k = Bool.not(U32.is_eq(1, c))
      K.and.i(k, Ct.None1(Kn.Over(rest, cs)), K.and.l(k, Ct.None1(rest), a), none.two(rest, cs, K.and.r(k, Ct.None1(rest), a), b))

def shorts.none(t: Bool, m: Bool, b3: Bool, b0: Bool, +rel: U32) -> {Ct.None1(Sc.Shorts(t, m, b3, b0, rel)) == True{} : Bool}:
  match t m b3 b0:
    case False{} _ _ _:
      {==}
    case True{} True{} _ _:
      {==}
    case True{} False{} True{} _:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}

def nexts.none(q: Bool, g: Bool, +o: U32, +u: U32) -> {Ct.None1(Sc.Nexts(q, g, o, u)) == True{} : Bool}:
  match q g:
    case False{} _:
      {==}
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}

def moves.none(b: Bool, +hp: U32, +st: U32, +lm: U32) -> {Ct.None1(Sc.Moves(b, hp, st, lm)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def moved(ps: St.Stores(), +cs: St.Stores(), +bs: Mm.Buffers, +t: St.There(cs, bs), p: St.There(ps, bs)) -> St.There(ps, St.After(cs, bs)):
  match ps p:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+b, +i, _}, rest} Tuple{a, r}:
      (St.after.in(cs, bs, b, i, t, a), moved(rest, cs, bs, t, r))

# writes to control on top of others leave the words of the memory
def control(+ps: St.Stores(), +cs: St.Stores(), +bs: Mm.Buffers, +m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +p: St.There(ps, bs), +t: St.There(cs, bs), +e: S.Yes(Ct.None1(ps)), h: Lw.Words(m, n, ms, St.After(cs, bs), 1, 0n)) -> Lw.Words(m, n, ms, St.After(Kn.Over(ps, cs), bs), 1, 0n):
  %Equal.sym(Mm.Buffers, St.After(Kn.Over(ps, cs), bs), St.After(ps, St.After(cs, bs)), after.over(ps, cs, bs)) : Lw.Words(m, n, ms, _, 1, 0n)
  Ra.control(ps, St.After(cs, bs), m, n, ms, moved(ps, cs, bs, t, p), e, h)

# LEMMA: Show leaves the words of the memory
def show.words(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +hp: U32, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +mm: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +pl: Sc.Places(bs, rel), +th: St.There(cs, bs), h: Lw.Words(mm, n, ms, St.After(cs, bs), 1, 0n)) ->
  Lw.Words(mm, n, ms, St.After(Sc.Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs), bs), 1, 0n):
  +p = Sc.Free(b, hp, st)
  +o = Sc.Free(b, tp, hp)
  +u = U32.add(o, nb)
  +c1 = Kn.Over(Sc.Moves(b, hp, st, lm), cs)
  +c2 = Kn.Over(Sc.Froze(p, o), c1)
  +c3 = Kn.Over(Sc.Nexts(q, g, o, u), c2)
  +p1 = Sc.moves.places(b, bs, rel, hp, st, lm, pl)
  +p2 = Sc.froze.places(bs, rel, p, o, pl)
  +p3 = Sc.nexts.places(q, g, bs, rel, o, u, pl)
  +t1 = Sc.there.over(Sc.Moves(b, hp, st, lm), cs, bs, p1, th)
  +t2 = Sc.there.over(Sc.Froze(p, o), c1, bs, p2, t1)
  +t3 = Sc.there.over(Sc.Nexts(q, g, o, u), c2, bs, p3, t2)
  control(Sc.Shorts(t, m, b3, b0, rel), c3, bs, mm, n, ms, Sc.shorts.places(t, m, b3, b0, bs, rel, pl), t3, shorts.none(t, m, b3, b0, rel),
    control(Sc.Nexts(q, g, o, u), c2, bs, mm, n, ms, p3, t2, nexts.none(q, g, o, u), control(Sc.Froze(p, o), c1, bs, mm, n, ms, p2, t1, {==}, control(Sc.Moves(b, hp, st, lm), cs, bs, mm, n, ms, p1, th, moves.none(b, hp, st, lm), h))))

def big.fits(+bs: Mm.Buffers, +sz: Nat, h: Rs.Big(bs, sz)) -> {N.fits(Nu.n30(), sz) == True{} : Bool}:
  (_, f) = h
  f

# LAW: after a turn that shows the buffer holds the memory with the records
def words(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +a: Nat, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +mm: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +qq: Nat, +ba: Nat, +pl: Sc.Places(bs, rel), +th: St.There(cs, bs), +fq: Wa.Fits16(qq), +pg: Wa.Pages(bs, qq),
  +sl: Rs.Slots(es, 0, rel, bs, a, Ra.Halves(qq)), ps: Ra.Pointers(es, n, ms, ba, mm), h: Lw.Words(mm, n, ms, St.After(cs, bs), 1, 0n)) -> Lw.Words(Ra.All.mem(es, a, ba, mm, mm), n, ms, St.After(Sr.Words(es, b, q, g, t, m, b3, b0, rel, a, tp, st, lm, nb, cs), bs), 1, 0n):
  +i16 = Sr.place16(bs, rel, pl)
  +bg = Ra.big(bs, qq, fq, pg)
  show.words(b, q, g, t, m, b3, b0, rel, S.Bytes(Rs.All.end(es, a)), tp, st, lm, nb, Rs.All(es, rel, 0, a, cs), bs, Ra.All.mem(es, a, ba, mm, mm), n, ms, pl, Sr.there(es, rel, 0, a, cs, bs, Ra.Halves(qq), bg, big.fits(bs, Ra.Halves(qq), bg), i16, sl, th),
    Ra.all(es, cs, bs, mm, mm, n, ms, qq, rel, 0, a, ba, th, fq, pg, i16, sl, ps, h))

