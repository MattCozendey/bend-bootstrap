# lanes: the space of a lane that showed
# ======================================
#
# S.Space.at after a turn that shows, from the registers before it (./lanes_shows_regs.bend): all new places are in 4 GB when the old ones are and the new nursery is.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Code/impl.bend as Cd
import ../../Machine/group.bend as G
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/floats/numbers.bend as Lt
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Link/proofs/boot.bend as Bo
import ../../Link/proofs/exp.bend as Ex
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/slide_word.bend as Sj
import ./lanes_state.bend as S
import ./lanes_make_places.bend as Mp
import ./lanes_make_numbers.bend as Mn
import ./lanes_show_code.bend as Sc
import ./lanes_show_space.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ./lanes_show_room.bend as Rm
import ../../Link/proofs/state.bend as Ls
import ./lanes_clean_code.bend as Cc
import ./lanes_records.bend as Rs
import ./lanes_shows_run.bend as Sr
import ./lanes_shows_regs.bend as Re

def near.sub(+u: Nat, +h: Mn.Near(u)) -> Mn.Near(Nat.sub(u, 64n)):
  K.le.trans(Nat.sub(u, 64n), u, Mn.T(13n, U32.to_nat(65535)), K.sub.le(u, 64n), h)

# the whole pages of an address in 4 GB are in 4 GB
def near.pages(+u: Nat, +h: Mn.Near(u)) -> Mn.Near(Mn.W(Mn.Pages(u))):
  +c = U32.to_nat(65535)
  +p = Rm.pages.in(u, c, (%Equal.sym(Nat, Mn.W(c), Mn.T(13n, c), Fm.mul.times2(13n, c)) : Gc.Le(u, _); h))
  %Equal.sym(Nat, Mn.W(Mn.Pages(u)), Mn.T(13n, Mn.Pages(u)), Fm.mul.times2(13n, Mn.Pages(u))) : Gc.Le(_, Mn.T(13n, c))
  Dou.times2.le(13n, Mn.Pages(u), c, p)

def near.start(b: Bool, q: Bool, +e: Nat, +st: Nat, +tp: Nat, ne: Mn.Near(e), ns: Mn.Near(st), nt: Mn.Near(tp)) -> Mn.Near(Ss.Start(b, q, e, st, tp)):
  match b q:
    case True{} True{}:
      nt
    case True{} False{}:
      ne
    case False{} True{}:
      ne
    case False{} False{}:
      ns

def near.lim(q: Bool, +b: Bool, +e: Nat, +tp: Nat, +lm: Nat, +np: Nat, n: Ss.Need(q, Ss.Far(np, Ss.At(b, tp, e))), nl: Mn.Near(lm)) -> Mn.Near(Ss.Lim(b, q, e, tp, lm, np)):
  match q:
    case True{}:
      near.sub(Ss.Far(np, Ss.At(b, tp, e)), n)
    case False{}:
      nl

def near.top(b: Bool, q: Bool, +e: Nat, +tp: Nat, +np: Nat, n: Ss.Need(q, Ss.Far(np, Ss.At(b, tp, e))), ne: Mn.Near(e), nt: Mn.Near(tp)) -> Mn.Near(Ss.Top(b, q, e, tp, np)):
  match b q:
    case True{} True{}:
      n
    case True{} False{}:
      nt
    case False{} True{}:
      n
    case False{} False{}:
      ne

def near.end(q: Bool, g: Bool, +b: Bool, +e: Nat, +tp: Nat, +en: Nat, +np: Nat, n: Ss.Need(q, Ss.Far(np, Ss.At(b, tp, e))), nn: Mn.Near(en)) -> Mn.Near(Ss.End(b, q, g, e, tp, en, np)):
  match q g:
    case True{} True{}:
      near.pages(Ss.Far(np, Ss.At(b, tp, e)), n)
    case True{} False{}:
      nn
    case False{} _:
      nn

# the place where the registers to and full point
def Tn(+b: Bool, +q: Bool, +e: Nat, +tp: Nat, +np: Nat) -> Nat:
  Ss.Slacked(Ss.Top(b, q, e, tp, np))

def far.big(+np: Nat, +o: Nat, +n: Gc.Le(1n, np)) -> Gc.Le(64n, Ss.Far(np, o)):
  +w = {(%Equal.sym(Nat, Mn.W(np), Mn.T(13n, np), Fm.mul.times2(13n, np)) : Gc.Le(64n, _); K.le.trans(64n, Mn.T(13n, 1n), Mn.T(13n, np), {==}, Dou.times2.le(13n, 1n, np, n))) : Gc.Le(64n, Mn.W(np))}
  K.le.trans(64n, Mn.W(np), Ss.Far(np, o), w, K.le.add(Mn.W(np), o))

# LAW: hp: the free memory before the records. hr, re: the registers before them, and what stays, after them
def space(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +mb: Bool, +b3: Bool, +b0: Bool, +rel: U32, +cs: St.Stores(), +bs: Mm.Buffers, +sz: Nat, +n: Lr.Nums, +hp: Nat, +l: Nat, +tp: Nat, +en: Nat, +pu: Nat, +al: U32, +st: Nat, +lm: Nat, +base: Nat, +np: Nat, +nb: U32, +next: Nt.Wd, +nu: Rm.Nursery(nb, np),
  +eb: {U32.is_eq(S.Bytes(l), S.Bytes(lm)) == b : Bool}, +by: Sc.Beyond(rel), +pl: Sc.Places(bs, rel), +sl: Rs.Slots(es, 0, rel, bs, hp, sz), +t1: St.There(Rs.All(es, rel, 0, hp, cs), bs), +far: Ss.Need(q, Ss.Far(np, Ss.At(b, tp, Rs.All.end(es, hp)))),
  +ne: Mn.Near(Rs.All.end(es, hp)), +ns: Mn.Near(st), +nl: Mn.Near(lm), +nt: Mn.Near(tp), +nn: Mn.Near(en), +nb0: Mn.Near(base),
  hr: Sc.Regs(cs, bs, S.Bytes(hp), S.Bytes(l), S.Bytes(tp), S.Bytes(en), Gr.U(pu), al, S.Bytes(st), S.Bytes(lm)), re: Ss.Rest(n, Rs.All(es, rel, 0, hp, cs), bs, base, next)) ->
  S.Space.at(n, St.After(Sr.Words(es, b, q, g, t, mb, b3, b0, rel, hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs), bs), Ss.Showed(b, q, g, Tn(b, q, Rs.All.end(es, hp), tp, np), Rs.All.end(es, hp), st, lm, tp, en, base, np, next)):
  (+enb, (_, (_, (+n1, _)))) = nu
  +e = Rs.All.end(es, hp)
  +o = Ss.At(b, tp, e)
  Ss.show.at(b, q, g, t, mb, b3, b0, n, Tn(b, q, e, tp, np), rel, Rs.All(es, rel, 0, hp, cs), bs, e, S.Bytes(l), tp, en, pu, al, st, lm, base, np, nb, next, enb, eb, by, pl, t1, far, far.big(np, o, n1),
    Sr.regs(es, rel, 0, hp, cs, bs, sz, S.Bytes(l), S.Bytes(tp), S.Bytes(en), Gr.U(pu), al, S.Bytes(st), S.Bytes(lm), sl, hr), re, {==},
    (near.start(b, q, e, st, tp, ne, ns, nt), (near.lim(q, b, e, tp, lm, np, far, nl), (nb0, (near.top(b, q, e, tp, np, far, ne, nt), near.end(q, g, b, e, tp, en, np, far, nn))))))

def used.of(+cs: St.Stores(), +bs: Mm.Buffers, +hp: U32, +x: U32, +tp: U32, +en: U32, +us: U32, +al: U32, +st: U32, +lm: U32, h: Sc.Regs(cs, bs, hp, x, tp, en, us, al, st, lm)) -> Sc.Now(cs, bs, 32, us):
  (_, ((a, _), _)) = h
  a

# LEMMA: the count of the pages after the turn
def count(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +mb: Bool, +b3: Bool, +b0: Bool, +rel: U32, +cs: St.Stores(), +bs: Mm.Buffers, +sz: Nat, +hp: Nat, +l: Nat, +tp: Nat, +en: Nat, +pu: Nat, +al: U32, +st: Nat, +lm: Nat, +np: Nat, +nb: U32, +nu: Rm.Nursery(nb, np),
  +eb: {U32.is_eq(S.Bytes(l), S.Bytes(lm)) == b : Bool}, +by: Sc.Beyond(rel), +sl: Rs.Slots(es, 0, rel, bs, hp, sz), +tu: St.There(Sr.Words(es, b, q, g, t, mb, b3, b0, rel, hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs), bs), +far: Ss.Need(q, Ss.Far(np, Ss.At(b, tp, Rs.All.end(es, hp)))),
  hr: Sc.Regs(cs, bs, S.Bytes(hp), S.Bytes(l), S.Bytes(tp), S.Bytes(en), Gr.U(pu), al, S.Bytes(st), S.Bytes(lm))) ->
  S.Control.is(St.After(Sr.Words(es, b, q, g, t, mb, b3, b0, rel, hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs), bs), 32, Gr.U(Ss.Used(b, q, g, Rs.All.end(es, hp), tp, pu, np))):
  (+enb, (_, (_, (+n1, _)))) = nu
  +e = Rs.All.end(es, hp)
  +o = Ss.At(b, tp, e)
  +ds = Sr.Words(es, b, q, g, t, mb, b3, b0, rel, hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs)
  +y = Gr.U(Ss.Used(b, q, g, e, tp, pu, np))
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(ds, bs), 0, 32), St.Get(ds, bs, 0, 32), Some{y}, St.get(ds, bs, 0, 32, tu),
    used.of(ds, bs, S.Bytes(Ss.Start(b, q, e, st, tp)), S.Bytes(Ss.Lim(b, q, e, tp, lm, np)), S.Bytes(Ss.Top(b, q, e, tp, np)), S.Bytes(Ss.End(b, q, g, e, tp, en, np)), y, al, S.Bytes(Ss.Start(b, q, e, st, tp)), S.Bytes(Ss.Lim(b, q, e, tp, lm, np)),
      Ss.regs(b, q, g, t, mb, b3, b0, rel, Rs.All(es, rel, 0, hp, cs), bs, e, S.Bytes(l), tp, en, pu, al, st, lm, np, nb, enb, eb, by, far, far.big(np, o, n1),
        Sr.regs(es, rel, 0, hp, cs, bs, sz, S.Bytes(l), S.Bytes(tp), S.Bytes(en), Gr.U(pu), al, S.Bytes(st), S.Bytes(lm), sl, hr))))

# LAW: the slide of the lane starts where its old space does now. z57: the high half of its register, which nothing writes
def slide(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +mb: Bool, +b3: Bool, +b0: Bool, +rel: U32, +cs: St.Stores(), +bs: Mm.Buffers, +n: Lr.Nums, +hp: Nat, +tp: Nat, +st: U32, +lm: U32, +np: Nat, +nb: U32, nu: Rm.Nursery(nb, np), +by: Sc.Beyond(rel), +tu: St.There(Sr.Words(es, b, q, g, t, mb, b3, b0, rel, hp, S.Bytes(tp), st, lm, nb, cs), bs),
  +far: Ss.Need(q, Ss.Far(np, Ss.At(b, tp, Rs.All.end(es, hp)))), +ne: Mn.Near(Rs.All.end(es, hp)), +nt: Mn.Near(tp), z57: S.Control.is(St.After(Sr.Words(es, b, q, g, t, mb, b3, b0, rel, hp, S.Bytes(tp), st, lm, nb, cs), bs), 57, 0)) ->
  Ls.Has(n, Nt.Wd.adr{Ss.Top(b, q, Rs.All.end(es, hp), tp, np)}, St.After(Sr.Words(es, b, q, g, t, mb, b3, b0, rel, hp, S.Bytes(tp), st, lm, nb, cs), bs), 0, 28n):
  (+enb, _) = nu
  +e = Rs.All.end(es, hp)
  +ds = Sr.Words(es, b, q, g, t, mb, b3, b0, rel, hp, S.Bytes(tp), st, lm, nb, cs)
  +a = Ss.Top(b, q, e, tp, np)
  Mp.has(n, a, St.After(ds, bs), 28n, near.top(b, q, e, tp, np, far, ne, nt), Cc.now(ds, bs, 56, S.Bytes(a), tu, Ss.slid(b, q, g, t, mb, b3, b0, rel, Rs.All(es, rel, 0, hp, cs), bs, e, tp, st, lm, np, nb, enb, by)), z57)
