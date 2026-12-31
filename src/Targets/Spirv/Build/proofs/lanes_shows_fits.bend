# lanes: a new nursery is in the memory of the lane
# =================================================
#
# Fits of ./lanes_shows_free.bend from the answers that the code gives: for the first lane its memory reaches as far as the new nursery, longer or not; a helper takes one only when it is in the memory that it has.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_state.bend as S
import ./lanes_make_numbers.bend as Mn
import ./lanes_show_code.bend as Sc
import ./lanes_show_space.bend as Ss
import ./lanes_show_room.bend as Rm
import ./lanes_shows_after.bend as Af
import ./lanes_shows_lane.bend as La
import ./lanes_shows_free.bend as Fe

def first.of(q: Bool, +g: Bool, +o: Nat, +en: Nat, +np: Nat, far: Ss.Need(q, Ss.Far(np, o)), +he: Mn.Near(en), +lg: {U32.is_lt(S.Bytes(en), S.Bytes(Ss.Far(np, o))) == g : Bool}) -> Fe.Fits(q, g, 0n, o, en, np):
  match q far:
    case False{} _:
      Unit{}
    case True{} +u:
      Rm.ends(g, o, np, en, u, he, lg)

# LAW
def first(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +mb: Bool, +b3: Bool, +b0: Bool, +nd: U32, +sh: U32, +e: Nat, +lr: Nat, +tp: Nat, +en: Nat, +pa: Nat, +st: Nat, +lm: Nat, +np: Nat, +nb: U32, +nu: Rm.Nursery(nb, np), +nt: Mn.Near(tp), +nr: Mn.Near(e), +nn: Mn.Near(en), +hpa: Gc.Le(pa, U32.to_nat(65535)),
  +an: Af.Answers(b, q, g, t, mb, b3, b0, 0, nd, sh, e, lr, tp, en, Gr.U(pa), st, lm, nb)) -> Fe.Fits(q, g, 0n, Ss.At(b, tp, e), en, np):
  +o = Ss.At(b, tp, e)
  +hq = K.p2.snd({U32.is_eq(S.Bytes(lr), S.Bytes(lm)) == b : Bool}, {Sc.Takes(0, Sc.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), S.Bytes(o), S.Bytes(en), nd, Gr.U(pa), nb) == q : Bool}, Af.in.room(b, q, g, t, mb, b3, b0, 0, nd, sh, e, lr, tp, en, Gr.U(pa), st, lm, nb, an))
  first.of(q, g, o, en, np, La.far.first(q, 0, Sc.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), o, S.Bytes(en), nd, pa, nb, np, nu, La.near.at(b, tp, e, nt, nr), hpa, {==}, hq), nn, La.longer(b, q, g, t, mb, b3, b0, 0, nd, sh, e, lr, tp, en, Gr.U(pa), st, lm, nb, np, nu, an))

def helper.of(q: Bool, +g: Bool, +i: Nat, +me: U32, +p: U32, +lm: U32, +o: Nat, +en: Nat, +nd: U32, +nb: U32, +np: Nat, +nu: Rm.Nursery(nb, np), +hf: Mn.Near(Ss.Far(Nat.double(np), o)), +he: Mn.Near(en), +m: {U32.is_ne(me, 0) == True{} : Bool}, h: {Sc.Takes(me, p, lm, S.Bytes(o), S.Bytes(en), nd, 0, nb) == q : Bool},
  sy: {Bool.and(q, g) == False{} : Bool}) -> Fe.Fits(q, g, 1n+i, o, en, np):
  match q:
    case False{}:
      Unit{}
    case True{}:
      (sy, Rm.other(me, p, lm, o, en, nd, 0, nb, np, nu, hf, he, h, m))

# LAW
def helper(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +mb: Bool, +b3: Bool, +b0: Bool, +i: Nat, +me: U32, +nd: U32, +sh: U32, +e: Nat, +lr: Nat, +tp: Nat, +en: Nat, +st: Nat, +lm: Nat, +np: Nat, +nb: U32, +nu: Rm.Nursery(nb, np), +nn: Mn.Near(en), +mm: {U32.is_ne(me, 0) == True{} : Bool}, +hf: Mn.Near(Ss.Far(Nat.double(np), Ss.At(b, tp, e))),
  +an: Af.Answers(b, q, g, t, mb, b3, b0, me, nd, sh, e, lr, tp, en, 0, st, lm, nb)) -> Fe.Fits(q, g, 1n+i, Ss.At(b, tp, e), en, np):
  +o = Ss.At(b, tp, e)
  +p = Sc.Free(b, S.Bytes(e), S.Bytes(st))
  +hq = K.p2.snd({U32.is_eq(S.Bytes(lr), S.Bytes(lm)) == b : Bool}, {Sc.Takes(me, p, S.Bytes(lm), S.Bytes(o), S.Bytes(en), nd, 0, nb) == q : Bool}, Af.in.room(b, q, g, t, mb, b3, b0, me, nd, sh, e, lr, tp, en, 0, st, lm, nb, an))
  helper.of(q, g, i, me, p, S.Bytes(lm), o, en, nd, nb, np, nu, hf, nn, mm, hq, La.stays(q, g, me, p, S.Bytes(lm), o, en, nd, 0, nb, np, nu, hf, nn, mm, hq, La.longer(b, q, g, t, mb, b3, b0, me, nd, sh, e, lr, tp, en, 0, st, lm, nb, np, nu, an)))
