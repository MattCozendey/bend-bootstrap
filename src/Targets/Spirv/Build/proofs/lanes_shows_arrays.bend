# lanes: the arrays and the pages when the lane shows
# ===================================================
#
# A turn that shows writes to the slice and to the memory: the buffer of the arrays stays. The first lane may take more of the pages that the host gave, and it counts them.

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
import ./lanes_shows_words.bend as Sw

# The buffer of the arrays
# ------------------------

def None2(cs: St.Stores()) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{St.Store{b, _, _}, rest}:
      Bool.and(Bool.not(U32.is_eq(2, b)), None2(rest))

def Same2(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  {Mm.Buffers.at(u, 2) == Mm.Buffers.at(v, 2) : Maybe<&2, Mm.Buffer>}

def one(+v: Mm.Buffers, +b: U32, +i: U32, +x: U32, +u: Mm.Buffers, ne: {U32.is_eq(2, b) == False{} : Bool}, h: W.Changed(v, b, i, x, u)) -> Same2(v, u):
  (+d, (_, (_, +e))) = h
  %e : {Mm.Buffers.at(_, 2) == Mm.Buffers.at(v, 2) : Maybe<&2, Mm.Buffer>}
  W.with.other(v, b, Mm.Buffer.with_word(d, i, Me.Word.of(x)), 2, ne)

def over(ps: St.Stores(), +cs: St.Stores(), +bs: Mm.Buffers, t: St.There(Kn.Over(ps, cs), bs), +h: {None2(ps) == True{} : Bool}, g: Same2(bs, St.After(cs, bs))) -> Same2(bs, St.After(Kn.Over(ps, cs), bs)):
  match ps t:
    case Nil{} _:
      g
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{+p, +more}:
      +u = St.After(Kn.Over(rest, cs), bs)
      +w = St.After(Con{St.Store{b, i, x}, Kn.Over(rest, cs)}, bs)
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 2), Mm.Buffers.at(u, 2), Mm.Buffers.at(bs, 2),
        one(u, b, i, x, w, St.not.false(U32.is_eq(2, b), K.and.l(Bool.not(U32.is_eq(2, b)), None2(rest), h)), W.changed(u, b, i, x, w, St.write(Kn.Over(rest, cs), bs, b, i, x, more, p))),
        over(rest, cs, bs, more, K.and.r(Bool.not(U32.is_eq(2, b)), None2(rest), h), g))

def rest(ps: St.Stores(), +cs: St.Stores(), +bs: Mm.Buffers, t: St.There(Kn.Over(ps, cs), bs)) -> St.There(cs, bs):
  match ps t:
    case Nil{} g:
      g
    case Con{St.Store{_, _, _}, more} Tuple{_, r}:
      rest(more, cs, bs, r)

def one.none(e: Rs.One, +rel: U32, +i: U32, +a: Nat) -> {None2(Rs.One.recs(e, rel, i, a)) == True{} : Bool}:
  match e:
    case Rs.One{False{}, _, _, _, _, _, _}:
      {==}
    case Rs.One{True{}, False{}, _, _, _, _, _}:
      {==}
    case Rs.One{True{}, True{}, _, _, _, _, _}:
      {==}

# the writes of the records, under others
def all.there(es: Rs.Ones(), +rel: U32, +i: U32, +a: Nat, +cs: St.Stores(), +bs: Mm.Buffers, t: St.There(Rs.All(es, rel, i, a, cs), bs)) -> St.There(cs, bs):
  match es:
    case Nil{}:
      t
    case Con{+e, +rs}:
      rest(Rs.One.recs(e, rel, i, a), cs, bs, all.there(rs, rel, U32.inc(i), Rs.Next(e, a), Kn.Over(Rs.One.recs(e, rel, i, a), cs), bs, t))

def all(es: Rs.Ones(), +rel: U32, +i: U32, +a: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +t: St.There(Rs.All(es, rel, i, a, cs), bs), +g: Same2(bs, St.After(cs, bs))) -> Same2(bs, St.After(Rs.All(es, rel, i, a, cs), bs)):
  match es:
    case Nil{}:
      g
    case Con{+e, +rs}:
      +ps = Rs.One.recs(e, rel, i, a)
      all(rs, rel, U32.inc(i), Rs.Next(e, a), Kn.Over(ps, cs), bs, t, over(ps, cs, bs, all.there(rs, rel, U32.inc(i), Rs.Next(e, a), Kn.Over(ps, cs), bs, t), one.none(e, rel, i, a), g))

def shorts.none(t: Bool, m: Bool, b3: Bool, b0: Bool, +rel: U32) -> {None2(Sc.Shorts(t, m, b3, b0, rel)) == True{} : Bool}:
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

def nexts.none(q: Bool, g: Bool, +o: U32, +u: U32) -> {None2(Sc.Nexts(q, g, o, u)) == True{} : Bool}:
  match q g:
    case False{} _:
      {==}
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}

def moves.none(b: Bool, +hp: U32, +st: U32, +lm: U32) -> {None2(Sc.Moves(b, hp, st, lm)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def shown(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +hp: U32, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +th: St.There(Sc.Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs), bs), +h: Same2(bs, St.After(cs, bs))) ->
  Same2(bs, St.After(Sc.Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs), bs)):
  +p = Sc.Free(b, hp, st)
  +o = Sc.Free(b, tp, hp)
  +u = U32.add(o, nb)
  +c1 = Kn.Over(Sc.Moves(b, hp, st, lm), cs)
  +c2 = Kn.Over(Sc.Froze(p, o), c1)
  +c3 = Kn.Over(Sc.Nexts(q, g, o, u), c2)
  +t3 = rest(Sc.Shorts(t, m, b3, b0, rel), c3, bs, th)
  +t2 = rest(Sc.Nexts(q, g, o, u), c2, bs, t3)
  +t1 = rest(Sc.Froze(p, o), c1, bs, t2)
  over(Sc.Shorts(t, m, b3, b0, rel), c3, bs, th, shorts.none(t, m, b3, b0, rel), over(Sc.Nexts(q, g, o, u), c2, bs, t3, nexts.none(q, g, o, u), over(Sc.Froze(p, o), c1, bs, t2, {==}, over(Sc.Moves(b, hp, st, lm), cs, bs, t1, moves.none(b, hp, st, lm), h))))

def shown.under(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +hp: U32, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, th: St.There(Sc.Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs), bs)) -> St.There(cs, bs):
  +p = Sc.Free(b, hp, st)
  +o = Sc.Free(b, tp, hp)
  +u = U32.add(o, nb)
  +c1 = Kn.Over(Sc.Moves(b, hp, st, lm), cs)
  +c2 = Kn.Over(Sc.Froze(p, o), c1)
  +c3 = Kn.Over(Sc.Nexts(q, g, o, u), c2)
  rest(Sc.Moves(b, hp, st, lm), cs, bs, rest(Sc.Froze(p, o), c1, bs, rest(Sc.Nexts(q, g, o, u), c2, bs, rest(Sc.Shorts(t, m, b3, b0, rel), c3, bs, th))))

# LEMMA: the turn leaves the buffer of the arrays
def stays(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +a: Nat, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +th: St.There(Sr.Words(es, b, q, g, t, m, b3, b0, rel, a, tp, st, lm, nb, cs), bs), +h: Same2(bs, St.After(cs, bs))) ->
  Same2(St.After(cs, bs), St.After(Sr.Words(es, b, q, g, t, m, b3, b0, rel, a, tp, st, lm, nb, cs), bs)):
  +c1 = Rs.All(es, rel, 0, a, cs)
  +ds = Sr.Words(es, b, q, g, t, m, b3, b0, rel, a, tp, st, lm, nb, cs)
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(St.After(ds, bs), 2), Mm.Buffers.at(bs, 2), Mm.Buffers.at(St.After(cs, bs), 2),
    shown(b, q, g, t, m, b3, b0, rel, S.Bytes(Rs.All.end(es, a)), tp, st, lm, nb, c1, bs, th, all(es, rel, 0, a, cs, bs, shown.under(b, q, g, t, m, b3, b0, rel, S.Bytes(Rs.All.end(es, a)), tp, st, lm, nb, c1, bs, th), h)),
    Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(St.After(cs, bs), 2), Mm.Buffers.at(bs, 2), h))
