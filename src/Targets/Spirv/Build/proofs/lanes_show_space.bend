# lanes: the memory of a lane after Show
# ======================================
#
# ./lanes_show_code.bend in the words of ./lanes_show.bend and ./lanes_fresh.bend: after Show the registers of the lane are those of a memory with no cell (Space.empty). It starts behind the shown cells, or it is the new
# nursery at the end of the old space. The numbers: all addresses are words of the memory.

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
import ./lanes_show_code.bend as Sc
import ./lanes_state.bend as S
import ./lanes_show.bend as Shw
import ./lanes_make_places.bend as Mp
import ./lanes_make_numbers.bend as Mn
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Code/impl.bend as Cd
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr

# Words that Show does not write
# ------------------------------

# the register i is none of those that Show writes. The numbers in the writes do not count
def Free(+i: U32) -> Data:
  K.P2(K.P2({St.Not(Sc.Nexts(True{}, True{}, 0, 0), 0, i) == True{} : Bool}, {St.Not(Sc.Froze(0, 0), 0, i) == True{} : Bool}), K.P2({St.Not(Sc.Moves(False{}, 0, 0, 0), 0, i) == True{} : Bool}, {U32.is_le(64, i) == False{} : Bool}))

def and.three(a: Bool, +b: Bool, +c: Bool) -> {Bool.and(a, Bool.and(b, c)) == Bool.and(Bool.and(a, b), c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def not.two(as: St.Stores(), +cs: St.Stores(), +i: U32) -> {St.Not(Kn.Over(as, cs), 0, i) == Bool.and(St.Not(as, 0, i), St.Not(cs, 0, i)) : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{St.Store{+c, +j, _}, +rest}:
      %Equal.sym(Bool, St.Not(Kn.Over(rest, cs), 0, i), Bool.and(St.Not(rest, 0, i), St.Not(cs, 0, i)), not.two(rest, cs, i)) : {Bool.and(Bool.not(St.Same(c, j, 0, i)), _) == Bool.and(Bool.and(Bool.not(St.Same(c, j, 0, i)), St.Not(rest, 0, i)), St.Not(cs, 0, i)) : Bool}
      and.three(Bool.not(St.Same(c, j, 0, i)), St.Not(rest, 0, i), St.Not(cs, 0, i))

def one.not(+a: U32, +i: U32, h: {U32.is_le(64, a) == True{} : Bool}, l: {U32.is_le(64, i) == False{} : Bool}) -> {St.Not([St.Store{0, a, 1}], 0, i) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(a, i), False{}, Cc.far(a, i, h, l)) : {Bool.and(Bool.not(_), True{}) == True{} : Bool}
  {==}

# without the two writes of a memory that gets longer
def no.grow(+o: U32, +u: U32, +i: U32, +h: {St.Not(Sc.Nexts(True{}, True{}, 0, 0), 0, i) == True{} : Bool}) -> {St.Not(Sc.Nexts(True{}, False{}, o, u), 0, i) == True{} : Bool}:
  +f = Cc.Frozen(0, Nil{})
  +g = Sc.Grows(True{}, 0)
  +w = Sc.New(0, 0)
  +a = K.and.l(St.Not(f, 0, i), St.Not(Kn.Over(g, w), 0, i), (%not.two(f, Kn.Over(g, w), i) : {_ == True{} : Bool}; h))
  +r = K.and.r(St.Not(g, 0, i), St.Not(w, 0, i), (%not.two(g, w, i) : {_ == True{} : Bool}; K.and.r(St.Not(f, 0, i), St.Not(Kn.Over(g, w), 0, i), (%not.two(f, Kn.Over(g, w), i) : {_ == True{} : Bool}; h))))
  %Equal.sym(Bool, St.Not(Kn.Over(f, w), 0, i), Bool.and(St.Not(f, 0, i), St.Not(w, 0, i)), not.two(f, w, i)) : {_ == True{} : Bool}
  K.and.i(St.Not(f, 0, i), St.Not(w, 0, i), a, r)

def nexts.not(q: Bool, g: Bool, +o: U32, +u: U32, +i: U32, h: {St.Not(Sc.Nexts(True{}, True{}, 0, 0), 0, i) == True{} : Bool}) -> {St.Not(Sc.Nexts(q, g, o, u), 0, i) == True{} : Bool}:
  match q g:
    case False{} _:
      {==}
    case True{} True{}:
      h
    case True{} False{}:
      no.grow(o, u, i, h)

def moves.not(b: Bool, +hp: U32, +st: U32, +lm: U32, +i: U32, h: {St.Not(Sc.Moves(False{}, 0, 0, 0), 0, i) == True{} : Bool}) -> {St.Not(Sc.Moves(b, hp, st, lm), 0, i) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def shorts.not(t: Bool, m: Bool, b3: Bool, b0: Bool, +rel: U32, +i: U32, f: Sc.Beyond(rel), +l: {U32.is_le(64, i) == False{} : Bool}) -> {St.Not(Sc.Shorts(t, m, b3, b0, rel), 0, i) == True{} : Bool}:
  match t m b3 b0 f:
    case False{} _ _ _ _:
      {==}
    case True{} True{} _ _ Tuple{a, _}:
      one.not(U32.add(rel, G.At.full()), i, a, l)
    case True{} False{} True{} _ Tuple{a, _}:
      one.not(U32.add(rel, G.At.full()), i, a, l)
    case True{} False{} False{} True{} Tuple{_, a}:
      one.not(U32.add(rel, G.At.short()), i, a, l)
    case True{} False{} False{} False{} _:
      {==}

def shown.keeps(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +hp: U32, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +i: U32, +fr: Free(i), +f: Sc.Beyond(rel)) ->
  {St.Get(Sc.Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs), bs, 0, i) == St.Get(cs, bs, 0, i) : Maybe<&2, U32>}:
  ((+n1, +n2), (+n3, +l)) = fr
  +p = Sc.Free(b, hp, st)
  +o = Sc.Free(b, tp, hp)
  +u = U32.add(o, nb)
  +c1 = Kn.Over(Sc.Moves(b, hp, st, lm), cs)
  +c2 = Kn.Over(Sc.Froze(p, o), c1)
  +c3 = Kn.Over(Sc.Nexts(q, g, o, u), c2)
  +w = St.Get(cs, bs, 0, i)
  Equal.trans(Maybe<&2, U32>, St.Get(Kn.Over(Sc.Shorts(t, m, b3, b0, rel), c3), bs, 0, i), St.Get(c3, bs, 0, i), w, Kn.not.over(Sc.Shorts(t, m, b3, b0, rel), c3, bs, 0, i, shorts.not(t, m, b3, b0, rel, i, f, l)),
    Equal.trans(Maybe<&2, U32>, St.Get(c3, bs, 0, i), St.Get(c2, bs, 0, i), w, Kn.not.over(Sc.Nexts(q, g, o, u), c2, bs, 0, i, nexts.not(q, g, o, u, i, n1)),
      Equal.trans(Maybe<&2, U32>, St.Get(c2, bs, 0, i), St.Get(c1, bs, 0, i), w, Kn.not.over(Sc.Froze(p, o), c1, bs, 0, i, n2), Kn.not.over(Sc.Moves(b, hp, st, lm), cs, bs, 0, i, moves.not(b, hp, st, lm, i, n3)))))

# all of it is there
def shown.there(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +hp: U32, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +pl: Sc.Places(bs, rel), h: St.There(cs, bs)) -> St.There(Sc.Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs), bs):
  +p = Sc.Free(b, hp, st)
  +o = Sc.Free(b, tp, hp)
  +u = U32.add(o, nb)
  +c1 = Kn.Over(Sc.Moves(b, hp, st, lm), cs)
  +c2 = Kn.Over(Sc.Froze(p, o), c1)
  Sc.there.over(Sc.Shorts(t, m, b3, b0, rel), Kn.Over(Sc.Nexts(q, g, o, u), c2), bs, Sc.shorts.places(t, m, b3, b0, bs, rel, pl), Sc.there.over(Sc.Nexts(q, g, o, u), c2, bs, Sc.nexts.places(q, g, bs, rel, o, u, pl),
    Sc.there.over(Sc.Froze(p, o), c1, bs, Sc.froze.places(bs, rel, p, o, pl), Sc.there.over(Sc.Moves(b, hp, st, lm), cs, bs, Sc.moves.places(b, bs, rel, hp, st, lm, pl), h))))

# The old space after it
# ----------------------

# the four registers of an old space that starts at o
def Old(+cs: St.Stores(), +bs: Mm.Buffers, +o: U32) -> Data:
  K.P2(K.P2(Sc.Now(cs, bs, 20, o), Sc.Now(cs, bs, 42, o)), K.P2(Sc.Now(cs, bs, 22, U32.add(o, Cc.Slack8())), Sc.Now(cs, bs, 26, U32.add(o, Cc.Slack8()))))

def nexts.old(q: Bool, g: Bool, +cs: St.Stores(), +bs: Mm.Buffers, +o: U32, +u: U32, h: Old(cs, bs, o)) -> Old(Kn.Over(Sc.Nexts(q, g, o, u), cs), bs, Bool.pick(U32, q, u, o)):
  match q g:
    case False{} _:
      h
    case True{} True{}:
      (({==}, {==}), ({==}, {==}))
    case True{} False{}:
      (({==}, {==}), ({==}, {==}))

def old.under(+t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +cs: St.Stores(), +bs: Mm.Buffers, +o: U32, +f: Sc.Beyond(rel), h: Old(cs, bs, o)) -> Old(Kn.Over(Sc.Shorts(t, m, b3, b0, rel), cs), bs, o):
  ((a, b), (c, d)) = h
  +y = U32.add(o, Cc.Slack8())
  ((Sc.shorts.under(t, m, b3, b0, rel, cs, bs, 20, o, f, {==}, a), Sc.shorts.under(t, m, b3, b0, rel, cs, bs, 42, o, f, {==}, b)), (Sc.shorts.under(t, m, b3, b0, rel, cs, bs, 22, y, f, {==}, c), Sc.shorts.under(t, m, b3, b0, rel, cs, bs, 26, y, f, {==}, d)))

def shown.old(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +hp: U32, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +f: Sc.Beyond(rel)) ->
  Old(Sc.Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs), bs, Bool.pick(U32, q, U32.add(Sc.Free(b, tp, hp), nb), Sc.Free(b, tp, hp))):
  +p = Sc.Free(b, hp, st)
  +o = Sc.Free(b, tp, hp)
  +u = U32.add(o, nb)
  +c2 = Kn.Over(Sc.Froze(p, o), Kn.Over(Sc.Moves(b, hp, st, lm), cs))
  old.under(t, m, b3, b0, rel, Kn.Over(Sc.Nexts(q, g, o, u), c2), bs, Bool.pick(U32, q, u, o), f, nexts.old(q, g, c2, bs, o, u, (({==}, {==}), ({==}, {==}))))

# The numbers
# -----------

def At(b: Bool, x: Nat, y: Nat) -> Nat:
  Bool.pick(Nat, b, x, y)

def bytes.at(b: Bool, +x: Nat, +y: Nat) -> {Bool.pick(U32, b, S.Bytes(x), S.Bytes(y)) == S.Bytes(At(b, x, y)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the end of a new nursery of np pages behind o
def Far(+np: Nat, +o: Nat) -> Nat:
  Nat.add(Mn.W(np), o)

def lim.at(q: Bool, +u: Nat, +lm: Nat, +h: Gc.Le(64n, u)) -> {Bool.pick(U32, q, U32.sub(S.Bytes(u), 512), S.Bytes(lm)) == S.Bytes(At(q, Nat.sub(u, 64n), lm)) : U32}:
  match q:
    case True{}:
      Mn.room(u, h)
    case False{}:
      {==}

# a new nursery ends at u, which must be in 4 GB only when the lane takes it
def Need(q: Bool, +u: Nat) -> Data:
  match q:
    case True{}:
      Mn.Near(u)
    case False{}:
      Unit

def need.and(q: Bool, g: Bool, +u: Nat, h: Need(q, u)) -> Need(Bool.and(q, g), u):
  match q g:
    case True{} True{}:
      h
    case True{} False{}:
      Unit{}
    case False{} _:
      Unit{}

def end.at(g: Bool, +u: Nat, +en: Nat, +h: Need(g, u)) -> {Bool.pick(U32, g, O.Left(Sc.Up(S.Bytes(u)), 16n), S.Bytes(en)) == S.Bytes(At(g, Mn.W(Mn.Pages(u)), en)) : U32}:
  match g:
    case True{}:
      %Equal.sym(U32, Sc.Up(S.Bytes(u)), Gr.U(Mn.Pages(u)), Mn.up(u, h)) : {O.Left(_, 16n) == S.Bytes(Mn.W(Mn.Pages(u))) : U32}
      Equal.sym(U32, S.Bytes(Mn.W(Mn.Pages(u))), O.Left(Gr.U(Mn.Pages(u)), 16n), Mn.page(Mn.Pages(u)))
    case False{}:
      {==}

def used.at(g: Bool, +u: Nat, +pu: Nat, +h: Need(g, u)) -> {Bool.pick(U32, g, Sc.Up(S.Bytes(u)), Gr.U(pu)) == Gr.U(At(g, Mn.Pages(u), pu)) : U32}:
  match g:
    case True{}:
      Mn.up(u, h)
    case False{}:
      {==}

# THE MEMORY AFTER SHOW. b: whether the lane is in its nursery, from st to lm; hp: its free memory; tp: the end of its old space; en: that of its memory; np: the pages of a nursery. q: whether it takes another nursery, and
# g: whether its memory gets longer for that
def Start(b: Bool, +q: Bool, +hp: Nat, +st: Nat, +tp: Nat) -> Nat:
  match b:
    case True{}:
      At(q, tp, hp)
    case False{}:
      At(q, hp, st)

def Lim(+b: Bool, +q: Bool, +hp: Nat, +tp: Nat, +lm: Nat, +np: Nat) -> Nat:
  At(q, Nat.sub(Far(np, At(b, tp, hp)), 64n), lm)

def Top(+b: Bool, +q: Bool, +hp: Nat, +tp: Nat, +np: Nat) -> Nat:
  At(q, Far(np, At(b, tp, hp)), At(b, tp, hp))

def End(+b: Bool, +q: Bool, +g: Bool, +hp: Nat, +tp: Nat, +en: Nat, +np: Nat) -> Nat:
  At(Bool.and(q, g), Mn.W(Mn.Pages(Far(np, At(b, tp, hp)))), en)

def Used(+b: Bool, +q: Bool, +g: Bool, +hp: Nat, +tp: Nat, +pu: Nat, +np: Nat) -> Nat:
  At(Bool.and(q, g), Mn.Pages(Far(np, At(b, tp, hp))), pu)

def Showed(+b: Bool, +q: Bool, +g: Bool, +t: Nat, +hp: Nat, +st: Nat, +lm: Nat, +tp: Nat, +en: Nat, +base: Nat, +np: Nat, +next: Nt.Wd) -> S.Space:
  Shw.Space.slack(t, Start(b, q, hp, st, tp), Lim(b, q, hp, tp, lm, np), base, Top(b, q, hp, tp, np), End(b, q, g, hp, tp, en, np), next)

def start.at(b: Bool, q: Bool, +hp: Nat, +st: Nat, +tp: Nat) -> {Bool.pick(U32, q, S.Bytes(At(b, tp, hp)), Sc.Free(b, S.Bytes(hp), S.Bytes(st))) == S.Bytes(Start(b, q, hp, st, tp)) : U32}:
  match b q:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# LAW: its registers, in words of the memory
def regs(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +cs: St.Stores(), +bs: Mm.Buffers, +hp: Nat, +x: U32, +tp: Nat, +en: Nat, +pu: Nat, +al: U32, +st: Nat, +lm: Nat, +np: Nat, +nb: U32, +enb: {nb == S.Bytes(Mn.W(np)) : U32}, +e: {U32.is_eq(x, S.Bytes(lm)) == b : Bool}, +f: Sc.Beyond(rel),
  +near: Need(q, Far(np, At(b, tp, hp))), +big: Gc.Le(64n, Far(np, At(b, tp, hp))), h: Sc.Regs(cs, bs, S.Bytes(hp), x, S.Bytes(tp), S.Bytes(en), Gr.U(pu), al, S.Bytes(st), S.Bytes(lm))) ->
  Sc.Regs(Sc.Shown(b, q, g, t, m, b3, b0, rel, S.Bytes(hp), S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs), bs, S.Bytes(Start(b, q, hp, st, tp)), S.Bytes(Lim(b, q, hp, tp, lm, np)), S.Bytes(Top(b, q, hp, tp, np)), S.Bytes(End(b, q, g, hp, tp, en, np)), Gr.U(Used(b, q, g, hp, tp, pu, np)), al,
    S.Bytes(Start(b, q, hp, st, tp)), S.Bytes(Lim(b, q, hp, tp, lm, np))):
  +o = At(b, tp, hp)
  +u = Far(np, o)
  +ds = Sc.Shown(b, q, g, t, m, b3, b0, rel, S.Bytes(hp), S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs)
  +eu = {(%Equal.sym(U32, nb, S.Bytes(Mn.W(np)), enb) : {U32.add(S.Bytes(o), _) == S.Bytes(u) : U32}; Mn.bytes.add(o, Mn.W(np))) : {U32.add(S.Bytes(o), nb) == S.Bytes(u) : U32}}
  %start.at(b, q, hp, st, tp) : Sc.Regs(ds, bs, _, S.Bytes(Lim(b, q, hp, tp, lm, np)), S.Bytes(Top(b, q, hp, tp, np)), S.Bytes(End(b, q, g, hp, tp, en, np)), Gr.U(Used(b, q, g, hp, tp, pu, np)), al, _, S.Bytes(Lim(b, q, hp, tp, lm, np)))
  %lim.at(q, u, lm, big) : Sc.Regs(ds, bs, Bool.pick(U32, q, S.Bytes(o), Sc.Free(b, S.Bytes(hp), S.Bytes(st))), _, S.Bytes(Top(b, q, hp, tp, np)), S.Bytes(End(b, q, g, hp, tp, en, np)), Gr.U(Used(b, q, g, hp, tp, pu, np)), al, Bool.pick(U32, q, S.Bytes(o), Sc.Free(b, S.Bytes(hp), S.Bytes(st))), _)
  %bytes.at(q, u, o) : Sc.Regs(ds, bs, Bool.pick(U32, q, S.Bytes(o), Sc.Free(b, S.Bytes(hp), S.Bytes(st))), Bool.pick(U32, q, U32.sub(S.Bytes(u), 512), S.Bytes(lm)), _, S.Bytes(End(b, q, g, hp, tp, en, np)), Gr.U(Used(b, q, g, hp, tp, pu, np)), al, Bool.pick(U32, q, S.Bytes(o), Sc.Free(b, S.Bytes(hp), S.Bytes(st))), Bool.pick(U32, q, U32.sub(S.Bytes(u), 512), S.Bytes(lm)))
  %end.at(Bool.and(q, g), u, en, need.and(q, g, u, near)) : Sc.Regs(ds, bs, Bool.pick(U32, q, S.Bytes(o), Sc.Free(b, S.Bytes(hp), S.Bytes(st))), Bool.pick(U32, q, U32.sub(S.Bytes(u), 512), S.Bytes(lm)), Bool.pick(U32, q, S.Bytes(u), S.Bytes(o)), _, Gr.U(Used(b, q, g, hp, tp, pu, np)), al, Bool.pick(U32, q, S.Bytes(o), Sc.Free(b, S.Bytes(hp), S.Bytes(st))), Bool.pick(U32, q, U32.sub(S.Bytes(u), 512), S.Bytes(lm)))
  %used.at(Bool.and(q, g), u, pu, need.and(q, g, u, near)) : Sc.Regs(ds, bs, Bool.pick(U32, q, S.Bytes(o), Sc.Free(b, S.Bytes(hp), S.Bytes(st))), Bool.pick(U32, q, U32.sub(S.Bytes(u), 512), S.Bytes(lm)), Bool.pick(U32, q, S.Bytes(u), S.Bytes(o)), Bool.pick(U32, Bool.and(q, g), O.Left(Sc.Up(S.Bytes(u)), 16n), S.Bytes(en)), _, al, Bool.pick(U32, q, S.Bytes(o), Sc.Free(b, S.Bytes(hp), S.Bytes(st))), Bool.pick(U32, q, U32.sub(S.Bytes(u), 512), S.Bytes(lm)))
  Sc.show.regs(b, q, g, t, m, b3, b0, rel, cs, bs, S.Bytes(hp), x, S.Bytes(tp), S.Bytes(en), Gr.U(pu), al, S.Bytes(st), S.Bytes(lm), nb, S.Bytes(o), S.Bytes(u), bytes.at(b, tp, hp), eu, e, f, h)

# What the buffers say
# --------------------

def Highs(+cs: St.Stores(), +bs: Mm.Buffers) -> Data:
  K.P2(K.P2(Sc.Now(cs, bs, 17, 0), K.P2(Sc.Now(cs, bs, 19, 0), K.P2(Sc.Now(cs, bs, 21, 0), K.P2(Sc.Now(cs, bs, 23, 0), K.P2(Sc.Now(cs, bs, 25, 0), Sc.Now(cs, bs, 27, 0)))))),
    K.P2(Sc.Now(cs, bs, 29, 0), K.P2(Sc.Now(cs, bs, 41, 0), K.P2(Sc.Now(cs, bs, 43, 0), K.P2(Sc.Now(cs, bs, 51, 0), Sc.Now(cs, bs, 55, 0))))))

# the high halves of the registers, the place of the watched frames, and the two words that Show leaves as they are
def Rest(+n: Lr.Nums, +cs: St.Stores(), +bs: Mm.Buffers, +base: Nat, +next: Nt.Wd) -> Data:
  K.P2(K.P2(Highs(cs, bs), Sc.Now(cs, bs, 54, S.Bytes(base))), K.P2(Ls.Has(n, next, St.After(cs, bs), 0, 15n), Ls.Has(n, Nt.Wd.num{0n}, St.After(cs, bs), 0, 22n)))

# all addresses have 32 bits as bytes
def Nears(+t: Nat, +a: Nat, +l: Nat, +base: Nat, +o: Nat, +e: Nat) -> Data:
  K.P2(Mn.Near(a), K.P2(Mn.Near(l), K.P2(Mn.Near(base), K.P2(Mn.Near(o), K.P2(Mn.Near(e), Mn.Fits(Mn.T(3n, t)))))))

# the place t of the registers to and full, as Freeze writes it: the slack behind o, or a smaller one when the sum has more than 32 bits (./lanes_slack.bend)
def Slack(+t: Nat, +o: Nat) -> Data:
  {U32.add(S.Bytes(o), Cc.Slack8()) == S.Bytes(t) : U32}

def slack(+o: Nat) -> Slack(Nat.add(U32.to_nat(G.Slack()), o), o):
  Mn.grows(o)

# the number of the word n in 4 GB
def Around(+n: Nat) -> Nat:
  N.to(Nu.n29(), N.from(Nu.n29(), n))

def three(+n: Nat) -> {N.from(Nu.n32(), Mn.T(3n, n)) == WCon{False{}, WCon{False{}, WCon{False{}, N.from(Nu.n29(), n)}}} : Word(Nu.n32())}:
  +a = {Nat.double(n) : Nat}
  +b = {Nat.double(a) : Nat}
  %Equal.sym(Word(Nu.n32()), N.from(Nu.n32(), Nat.double(b)), WCon{False{}, N.from(Nu.n31(), b)}, No.from.double(b, Nu.n31())) : {_ == WCon{False{}, WCon{False{}, WCon{False{}, N.from(Nu.n29(), n)}}} : Word(Nu.n32())}
  %Equal.sym(Word(Nu.n31()), N.from(Nu.n31(), b), WCon{False{}, N.from(Nu.n30(), a)}, No.from.double(a, Nu.n30())) : {WCon{False{}, _} == WCon{False{}, WCon{False{}, WCon{False{}, N.from(Nu.n29(), n)}}} : Word(Nu.n32())}
  %Equal.sym(Word(Nu.n30()), N.from(Nu.n30(), a), WCon{False{}, N.from(Nu.n29(), n)}, No.from.double(n, Nu.n29())) : {WCon{False{}, WCon{False{}, _}} == WCon{False{}, WCon{False{}, WCon{False{}, N.from(Nu.n29(), n)}}} : Word(Nu.n32())}
  {==}

def around(+n: Nat) -> {S.Bytes(Around(n)) == S.Bytes(n) : U32}:
  +c = {N.from(Nu.n29(), n) : Word(Nu.n29())}
  Equal.trans(U32, S.Bytes(Around(n)), Gr.U(Mn.T(3n, Around(n))), S.Bytes(n), Mn.bytes(Around(n)), Equal.trans(U32, Gr.U(Mn.T(3n, Around(n))), Gr.U(Mn.T(3n, n)), S.Bytes(n),
    Equal.cong(Word(Nu.n32()), U32, w => U32{w}, N.from(Nu.n32(), Mn.T(3n, Around(n))), N.from(Nu.n32(), Mn.T(3n, n)), Equal.trans(Word(Nu.n32()), N.from(Nu.n32(), Mn.T(3n, Around(n))), WCon{False{}, WCon{False{}, WCon{False{}, N.from(Nu.n29(), Around(n))}}}, N.from(Nu.n32(), Mn.T(3n, n)), three(Around(n)),
      (%Equal.sym(Word(Nu.n29()), N.from(Nu.n29(), Around(n)), c, No.inc.to(Nu.n29(), c)) : {WCon{False{}, WCon{False{}, WCon{False{}, _}}} == N.from(Nu.n32(), Mn.T(3n, n)) : Word(Nu.n32())}; Equal.sym(Word(Nu.n32()), N.from(Nu.n32(), Mn.T(3n, n)), WCon{False{}, WCon{False{}, WCon{False{}, c}}}, three(n))))),
    Equal.sym(U32, S.Bytes(n), Gr.U(Mn.T(3n, n)), Mn.bytes(n))))

# LEMMA: there always is such a place, and its address in bytes has 32 bits
def Slacked(+o: Nat) -> Nat:
  Around(Nat.add(U32.to_nat(G.Slack()), o))

def slacked(+o: Nat) -> Slack(Slacked(o), o):
  Equal.trans(U32, U32.add(S.Bytes(o), Cc.Slack8()), S.Bytes(Nat.add(U32.to_nat(G.Slack()), o)), S.Bytes(Slacked(o)), slack(o), Equal.sym(U32, S.Bytes(Slacked(o)), S.Bytes(Nat.add(U32.to_nat(G.Slack()), o)), around(Nat.add(U32.to_nat(G.Slack()), o))))

def slacked.fits(+o: Nat) -> Mn.Fits(Mn.T(3n, Slacked(o))):
  +n = Nat.add(U32.to_nat(G.Slack()), o)
  +f = N.eq.fits(Nu.n29(), Around(n), Equal.cong(Word(Nu.n29()), Nat, w => N.to(Nu.n29(), w), N.from(Nu.n29(), Around(n)), N.from(Nu.n29(), n), No.inc.to(Nu.n29(), N.from(Nu.n29(), n))))
  No.fits.double(Nat.double(Nat.double(Around(n))), Nu.n31(), No.fits.double(Nat.double(Around(n)), Nu.n30(), No.fits.double(Around(n), Nu.n29(), f)))

# as has of ./lanes_make_places.bend, for each address with 32 bits
def has(+n: Lr.Nums, +a: Nat, +cs: Mm.Buffers, +i: Nat, +f: Mn.Fits(Mn.T(3n, a)), x: {Me.Read(cs, 0, Ls.At(i)) == Some{S.Bytes(a)} : Maybe<&2, U32>}, y: {Me.Read(cs, 0, U32.add(Ls.At(i), 1)) == Some{0} : Maybe<&2, U32>}) -> Ls.Has(n, Nt.Wd.adr{a}, cs, 0, i):
  (Cd.Low8(a), (0, (Ce.adr.is.zero.hi(n, a, f), ((%Equal.sym(U32, Cd.Low8(a), S.Bytes(a), Mp.low8(a)) : {Me.Read(cs, 0, Ls.At(i)) == Some{_} : Maybe<&2, U32>}; x), y))))

# the words of a memory with no cell are those of its registers
def space(+n: Lr.Nums, +t9: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +a: Nat, +l: Nat, +base: Nat, +o: Nat, +e: Nat, +ud: U32, +al: U32, +next: Nt.Wd, +t: St.There(cs, bs), +sk: Slack(t9, o), ne: Nears(t9, a, l, base, o, e), hr: Sc.Regs(cs, bs, S.Bytes(a), S.Bytes(l), S.Bytes(o), S.Bytes(e), ud, al, S.Bytes(a), S.Bytes(l)),
  ho: Old(cs, bs, S.Bytes(o)), re: Rest(n, cs, bs, base, next)) -> S.Space.at(n, St.After(cs, bs), Shw.Space.slack(t9, a, l, base, o, e, next)):
  (+n1, (+n2, (+n3, (+n4, (+n5, +n6))))) = ne
  ((r16, (r18, (r24, r28))), (_, (r40, r50))) = hr
  ((r20, r42), (r22, r26)) = ho
  ((((h17, (h19, (h21, (h23, (h25, h27))))), (h29, (h41, (h43, (h51, h55))))), r54), (nx, ze)) = re
  +ds = St.After(cs, bs)
  +y = S.Bytes(t9)
  ((Mp.has(n, a, ds, 8n, n1, Cc.now(cs, bs, 16, S.Bytes(a), t, r16), Cc.now(cs, bs, 17, 0, t, h17)),
    (Mp.has(n, l, ds, 9n, n2, Cc.now(cs, bs, 18, S.Bytes(l), t, r18), Cc.now(cs, bs, 19, 0, t, h19)),
    (Mp.has(n, o, ds, 10n, n4, Cc.now(cs, bs, 20, S.Bytes(o), t, r20), Cc.now(cs, bs, 21, 0, t, h21)),
    (has(n, t9, ds, 11n, n6, Cc.now(cs, bs, 22, y, t, (%sk : Sc.Now(cs, bs, 22, _); r22)), Cc.now(cs, bs, 23, 0, t, h23)),
    (Mp.has(n, o, ds, 12n, n4, Cc.now(cs, bs, 24, S.Bytes(o), t, r24), Cc.now(cs, bs, 25, 0, t, h25)),
    (has(n, t9, ds, 13n, n6, Cc.now(cs, bs, 26, y, t, (%sk : Sc.Now(cs, bs, 26, _); r26)), Cc.now(cs, bs, 27, 0, t, h27)),
    (Mp.has(n, e, ds, 14n, n5, Cc.now(cs, bs, 28, S.Bytes(e), t, r28), Cc.now(cs, bs, 29, 0, t, h29)),
    (nx, Unit{})))))))),
    (Mp.has(n, a, ds, 20n, n1, Cc.now(cs, bs, 40, S.Bytes(a), t, r40), Cc.now(cs, bs, 41, 0, t, h41)),
    (Mp.has(n, o, ds, 21n, n4, Cc.now(cs, bs, 42, S.Bytes(o), t, r42), Cc.now(cs, bs, 43, 0, t, h43)),
    (ze,
    (Mp.has(n, l, ds, 25n, n2, Cc.now(cs, bs, 50, S.Bytes(l), t, r50), Cc.now(cs, bs, 51, 0, t, h51)),
    Mp.has(n, base, ds, 27n, n3, Cc.now(cs, bs, 54, S.Bytes(base), t, r54), Cc.now(cs, bs, 55, 0, t, h55)))))))

# What stays
# ----------

def keep(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +hp: U32, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +i: U32, +x: U32, +n1: {St.Not(Sc.Nexts(True{}, True{}, 0, 0), 0, i) == True{} : Bool}, +n2: {St.Not(Sc.Froze(0, 0), 0, i) == True{} : Bool}, +n3: {St.Not(Sc.Moves(False{}, 0, 0, 0), 0, i) == True{} : Bool}, +l: {U32.is_le(64, i) == False{} : Bool},
  +f: Sc.Beyond(rel), h: Sc.Now(cs, bs, i, x)) -> Sc.Now(Sc.Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs), bs, i, x):
  Equal.trans(Maybe<&2, U32>, St.Get(Sc.Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs), bs, 0, i), St.Get(cs, bs, 0, i), Some{x}, shown.keeps(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs, bs, i, ((n1, n2), (n3, l)), f), h)

# a word of the buffers that Show does not write
def same(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +hp: U32, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +i: U32, +fr: Free(i), +f: Sc.Beyond(rel), +t0: St.There(cs, bs), +t1: St.There(Sc.Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs), bs)) -> {Me.Read(St.After(Sc.Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs), bs), 0, i) == Me.Read(St.After(cs, bs), 0, i) : Maybe<&2, U32>}:
  +ds = Sc.Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs)
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(ds, bs), 0, i), St.Get(ds, bs, 0, i), Me.Read(St.After(cs, bs), 0, i), St.get(ds, bs, 0, i, t1), Equal.trans(Maybe<&2, U32>, St.Get(ds, bs, 0, i), St.Get(cs, bs, 0, i), Me.Read(St.After(cs, bs), 0, i), shown.keeps(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs, bs, i, fr, f),
    Equal.sym(Maybe<&2, U32>, Me.Read(St.After(cs, bs), 0, i), St.Get(cs, bs, 0, i), St.get(cs, bs, 0, i, t0))))

def rest(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +hp: U32, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +n: Lr.Nums, +base: Nat, +next: Nt.Wd, +f: Sc.Beyond(rel), +t0: St.There(cs, bs), +t1: St.There(Sc.Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs), bs), h: Rest(n, cs, bs, base, next)) -> Rest(n, Sc.Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs), bs, base, next):
  ((((h17, (h19, (h21, (h23, (h25, h27))))), (h29, (h41, (h43, (h51, h55))))), r54), (nx, ze)) = h
  +ds = St.After(Sc.Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs), bs)
  ((((keep(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs, bs, 17, 0, {==}, {==}, {==}, {==}, f, h17), (keep(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs, bs, 19, 0, {==}, {==}, {==}, {==}, f, h19), (keep(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs, bs, 21, 0, {==}, {==}, {==}, {==}, f, h21), (keep(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs, bs, 23, 0, {==}, {==}, {==}, {==}, f, h23), (keep(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs, bs, 25, 0, {==}, {==}, {==}, {==}, f, h25), keep(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs, bs, 27, 0, {==}, {==}, {==}, {==}, f, h27)))))), (keep(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs, bs, 29, 0, {==}, {==}, {==}, {==}, f, h29), (keep(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs, bs, 41, 0, {==}, {==}, {==}, {==}, f, h41), (keep(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs, bs, 43, 0, {==}, {==}, {==}, {==}, f, h43), (keep(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs, bs, 51, 0, {==}, {==}, {==}, {==}, f, h51), keep(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs, bs, 55, 0, {==}, {==}, {==}, {==}, f, h55)))))), keep(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs, bs, 54, S.Bytes(base), {==}, {==}, {==}, {==}, f, r54)),
    (Mp.stays(n, next, St.After(cs, bs), ds, 15n, same(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs, bs, 30, (({==}, {==}), ({==}, {==})), f, t0, t1), same(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs, bs, 31, (({==}, {==}), ({==}, {==})), f, t0, t1), nx),
      Mp.stays(n, Nt.Wd.num{0n}, St.After(cs, bs), ds, 22n, same(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs, bs, 44, (({==}, {==}), ({==}, {==})), f, t0, t1), same(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs, bs, 45, (({==}, {==}), ({==}, {==})), f, t0, t1), ze)))

def top.is(+b: Bool, +np: Nat, +hp: Nat, +tp: Nat, +nb: U32, +e: {nb == S.Bytes(Mn.W(np)) : U32}) -> {U32.add(S.Bytes(At(b, tp, hp)), nb) == S.Bytes(Far(np, At(b, tp, hp))) : U32}:
  %Equal.sym(U32, nb, S.Bytes(Mn.W(np)), e) : {U32.add(S.Bytes(At(b, tp, hp)), _) == S.Bytes(Far(np, At(b, tp, hp))) : U32}
  Mn.bytes.add(At(b, tp, hp), Mn.W(np))

# LAW: Show leaves the memory with no cell in the registers
def show.at(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +n: Lr.Nums, +t9: Nat, +rel: U32, +cs: St.Stores(), +bs: Mm.Buffers, +hp: Nat, +x: U32, +tp: Nat, +en: Nat, +pu: Nat, +al: U32, +st: Nat, +lm: Nat, +base: Nat, +np: Nat, +nb: U32, +next: Nt.Wd, +enb: {nb == S.Bytes(Mn.W(np)) : U32},
  +e: {U32.is_eq(x, S.Bytes(lm)) == b : Bool}, +f: Sc.Beyond(rel), +pl: Sc.Places(bs, rel), +t0: St.There(cs, bs), +near: Need(q, Far(np, At(b, tp, hp))), +big: Gc.Le(64n, Far(np, At(b, tp, hp))), h: Sc.Regs(cs, bs, S.Bytes(hp), x, S.Bytes(tp), S.Bytes(en), Gr.U(pu), al, S.Bytes(st), S.Bytes(lm)), re: Rest(n, cs, bs, base, next), +sk: Slack(t9, Top(b, q, hp, tp, np)),
  ne: Nears(t9, Start(b, q, hp, st, tp), Lim(b, q, hp, tp, lm, np), base, Top(b, q, hp, tp, np), End(b, q, g, hp, tp, en, np))) ->
  S.Space.at(n, St.After(Sc.Shown(b, q, g, t, m, b3, b0, rel, S.Bytes(hp), S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs), bs), Showed(b, q, g, t9, hp, st, lm, tp, en, base, np, next)):
  +ds = Sc.Shown(b, q, g, t, m, b3, b0, rel, S.Bytes(hp), S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs)
  +o = At(b, tp, hp)
  +u = Far(np, o)
  +t1 = shown.there(b, q, g, t, m, b3, b0, rel, S.Bytes(hp), S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs, bs, pl, t0)
  space(n, t9, ds, bs, Start(b, q, hp, st, tp), Lim(b, q, hp, tp, lm, np), base, Top(b, q, hp, tp, np), End(b, q, g, hp, tp, en, np), Gr.U(Used(b, q, g, hp, tp, pu, np)), al, next, t1, sk, ne,
    regs(b, q, g, t, m, b3, b0, rel, cs, bs, hp, x, tp, en, pu, al, st, lm, np, nb, enb, e, f, near, big, h),
    (%bytes.at(q, u, o) : Old(ds, bs, _); %top.is(b, np, hp, tp, nb, enb) : Old(ds, bs, Bool.pick(U32, q, _, S.Bytes(o))); %bytes.at(b, tp, hp) : Old(ds, bs, Bool.pick(U32, q, U32.add(_, nb), _));
      shown.old(b, q, g, t, m, b3, b0, rel, S.Bytes(hp), S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs, bs, f)),
    rest(b, q, g, t, m, b3, b0, rel, S.Bytes(hp), S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs, bs, n, base, next, f, t0, t1, re))
