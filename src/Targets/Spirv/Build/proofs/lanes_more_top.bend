# Top behind Show
# ===============
#
# ran: as top of ./lanes_atop.bend, for a lane whose variable of the number of offers says anything, also more than there are entries: the run of Top, and what the variables are then.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/exp.bend as Ex
import ../../Code/impl.bend as Cd
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_watch.bend as Wa
import ./lanes_frame.bend as Fr
import ./lanes_pop.bend as Po
import ./lanes_told.bend as Td
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_note_run.bend as Nr
import ./lanes_top.bend as Tp
import ./lanes_now.bend as Nw
import ../../Link/proofs/ins_step.bend as In
import ../../Link/proofs/grow.bend as Gw
import ./lanes_topped.bend as Td2
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_note_law.bend as Nl
import ./lanes_atop.bend as At
import ./lanes_shows_asked.bend as Ak

def Vs() -> Data:
  List<&2, U32>

# us: what Top sets, ds: what it writes
def Run(+vs: Vs(), +v: Mm.Buffers, +c: Nat, +ds: St.Stores()) -> Data:
  Hp.Ex(Le.Sets(), us => Gc.And(Gc.And(J.Runs(G.Top(), vs, v, Le.Puts(us, vs), St.After(ds, v)), St.There(ds, v)), Gc.And(Gc.And(Le.Yes(Le.Sets.ok(us)), Le.Yes(Le.Sets.of(us, J.Top.vars()))),
    Gc.And(Gc.And(S.Vars.has(Le.Puts(us, vs), G.Fc(), Tp.Min(Gr.U(c), T.D(vs, G.Fc()))), S.Vars.has(Le.Puts(us, vs), G.Ripe(), Tp.Min(Gr.U(c), T.D(vs, G.Ripe())))),
      Gc.And(S.Vars.has(Le.Puts(us, vs), G.Spec(), 0), S.Vars.has(Le.Puts(us, vs), G.Ready(), U32.and(T.D(vs, G.Ready()), Nr.Mask(Gr.U(c)))))))))

def pick.if(q: Bool) -> {Bool.pick(U32, q, 0, 0) == 0 : U32}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def spec.of(+b: U32) -> {Me.Pick(b, 0, 0) == 0 : U32}:
  pick.if(U32.is_ne(b, 0))

def spec(+e: U32, +k: U32, +me: U32, +md: U32, +a: U32, +rp: U32, +sp: U32, +rd: U32, +rl: U32, +vs: Vs(), +v: Mm.Buffers, +z: {sp == 0 : U32}) -> {Tp.Spec(e, k, me, md, a, rp, sp, rd, rl, vs, v) == 0 : U32}:
  %Equal.sym(U32, sp, 0, z) : {Tp.Spec(e, k, me, md, a, rp, _, rd, rl, vs, v) == 0 : U32}
  spec.of(Me.Bit(U32.is_ge(e, 0)))

# the sets
def Sets(+vs: Vs(), +c: Nat, +rl: U32, +v: Mm.Buffers) -> Le.Sets():
  Tp.Sets7(Gr.U(c), T.D(vs, G.Fc()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Ready()), Tp.Spec(Gr.U(c), T.D(vs, G.Fc()), T.D(vs, G.Me()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), rl, vs, v), Nil{})

def Known(+vs: Vs(), +c: Nat, +rl: U32) -> Le.Sets():
  Tp.Known(Gr.U(c), T.D(vs, G.Fc()), T.D(vs, G.Me()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), rl)

def known(+vs: Vs(), +c: Nat, +rl: U32, +r: Le.Room(vs), he: S.Vars.has(vs, G.Ent(), Gr.U(c)), hl: S.Vars.has(vs, G.Rel(), rl)) -> {Le.Puts(Known(vs, c, rl), vs) == vs : Vs()}:
  Le.selfs(Known(vs, c, rl), vs, (he, (T.held(vs, G.Fc(), r, {==}), (T.held(vs, G.Me(), r, {==}), (T.held(vs, G.Mode(), r, {==}), (T.held(vs, G.Aged(), r, {==}), (T.held(vs, G.Ripe(), r, {==}), (T.held(vs, G.Spec(), r, {==}), (T.held(vs, G.Ready(), r, {==}), (hl, Unit{}))))))))))

def sv(+vs: Vs(), +c: Nat, +rl: U32, +v: Mm.Buffers, +z: {T.D(vs, G.Spec()) == 0 : U32}) -> {Some{Tp.Spec(Gr.U(c), T.D(vs, G.Fc()), T.D(vs, G.Me()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), rl, vs, v)} == Some{0} : Maybe<&2, U32>}:
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, Tp.Spec(Gr.U(c), T.D(vs, G.Fc()), T.D(vs, G.Me()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), rl, vs, v), 0, spec(Gr.U(c), T.D(vs, G.Fc()), T.D(vs, G.Me()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), rl, vs, v, z))

# a word of the slice that is there
def In0(+v: Mm.Buffers, +i: U32) -> Data:
  Hp.Ex(U32, f => {Me.Read(v, 0, i) == Some{f} : Maybe<&2, U32>})

def last.at(+rl: U32, +c: Nat) -> U32:
  U32.add(rl, U32.add(63, U32.shln(Gr.U(c), 1n)))

def ended(eq: Bool, +p: Nat, +vs: Vs(), +v: Mm.Buffers, +rl: U32, +b: Nat, +q: Nat, +room: Le.Room(vs), +hc: Gc.Le(1n+p, 24n), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q),
  +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+p)), +hr: S.Vars.has(vs, G.Rel(), rl), +hb: {Me.Read(v, 0, G.Reg.base()) == Some{Cd.Low8(Nat.add(960n, b))} : Maybe<&2, U32>}, +hs: {T.D(vs, G.Spec()) == 0 : U32}, +w: U32, +hw: {Me.Read(v, 1, Ls.At(Nl.Spot(b, p))) == Some{w} : Maybe<&2, U32>}, +f: U32, +hf: {Me.Read(v, 0, last.at(rl, 1n+p)) == Some{f} : Maybe<&2, U32>}, e: {U32.is_eq(Gr.U(1n+p), Tp.Min(Gr.U(1n+p), T.D(vs, G.Fc()))) == eq : Bool}) ->
  Run(vs, v, 1n+p, At.Cs(vs, b, 1n+p)):
  match eq e:
    case True{} e:
      +us = {Con{Le.Known{G.Watch(), w}, Sets(vs, 1n+p, rl, v)} : Le.Sets()}
      +u2 = {Con{Le.Known{G.Phase(), f}, us} : Le.Sets()}
      +i1 = Td2.slot(v, b, q, fq, pg, Nl.long.low(b, q, le))
      +i2 = Td2.slot(v, Td2.Late(b), q, fq, pg, At.long(b, q, le))
      +ds = {At.Cs(vs, b, 1n+p) : St.Stores()}
      +t = {(i2, (i1, Unit{})) : St.There(ds, v)}
      +g = At.seen(vs, v, b, 1n+p, p, q, w, fq, le, hc, hw)
      (u2, (((%known(vs, 1n+p, rl, room, he, hr) : {Me.Code.run(G.Top(), 0, 0, 0, _, v) == Some{Me.St{Le.Puts(u2, _), St.After(ds, v)}} : R.End()};
          Tp.entry(Gr.U(1n+p), Gr.U(p), T.D(vs, G.Fc()), T.D(vs, G.Me()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), rl, vs, v, Cd.Low8(Nat.add(960n, b)), Ls.At(Nat.add(960n, b)), Ls.At(b), Ls.At(Td2.Late(b)), Ls.At(Nl.Spot(b, p)), w, f, room,
            hb, Nl.base.shr(b, q, fq, le), Nl.count(b), At.late(b), i1, i2, At.ne.zero(p, K.le.trans(1n+p, 24n, 25n, hc, {==})), At.one.less(p), Nl.root(b, p), g, e, hf)), t),
        (({==}, {==}), ((Le.knows(u2, vs, G.Fc(), Tp.Min(Gr.U(1n+p), T.D(vs, G.Fc())), room, {==}, {==}), Le.knows(u2, vs, G.Ripe(), Tp.Min(Gr.U(1n+p), T.D(vs, G.Ripe())), room, {==}, {==})),
          (Le.knows(u2, vs, G.Spec(), 0, room, {==}, sv(vs, 1n+p, rl, v, hs)), Le.knows(u2, vs, G.Ready(), U32.and(T.D(vs, G.Ready()), Nr.Mask(Gr.U(1n+p))), room, {==}, {==}))))))
    case False{} e:
      +us = {Con{Le.Known{G.Watch(), w}, Sets(vs, 1n+p, rl, v)} : Le.Sets()}
      +u2 = {Con{Le.Known{G.Phase(), f}, us} : Le.Sets()}
      +i1 = Td2.slot(v, b, q, fq, pg, Nl.long.low(b, q, le))
      +i2 = Td2.slot(v, Td2.Late(b), q, fq, pg, At.long(b, q, le))
      +ds = {At.Cs(vs, b, 1n+p) : St.Stores()}
      +t = {(i2, (i1, Unit{})) : St.There(ds, v)}
      +g = At.seen(vs, v, b, 1n+p, p, q, w, fq, le, hc, hw)
      (us, (((%known(vs, 1n+p, rl, room, he, hr) : {Me.Code.run(G.Top(), 0, 0, 0, _, v) == Some{Me.St{Le.Puts(us, _), St.After(ds, v)}} : R.End()};
          Tp.noted(Gr.U(1n+p), Gr.U(p), T.D(vs, G.Fc()), T.D(vs, G.Me()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), rl, vs, v, Cd.Low8(Nat.add(960n, b)), Ls.At(Nat.add(960n, b)), Ls.At(b), Ls.At(Td2.Late(b)), Ls.At(Nl.Spot(b, p)), w, room,
            hb, Nl.base.shr(b, q, fq, le), Nl.count(b), At.late(b), i1, i2, At.ne.zero(p, K.le.trans(1n+p, 24n, 25n, hc, {==})), At.one.less(p), Nl.root(b, p), g, e)), t),
        (({==}, {==}), ((Le.knows(us, vs, G.Fc(), Tp.Min(Gr.U(1n+p), T.D(vs, G.Fc())), room, {==}, {==}), Le.knows(us, vs, G.Ripe(), Tp.Min(Gr.U(1n+p), T.D(vs, G.Ripe())), room, {==}, {==})),
          (Le.knows(us, vs, G.Spec(), 0, room, {==}, sv(vs, 1n+p, rl, v, hs)), Le.knows(us, vs, G.Ready(), U32.and(T.D(vs, G.Ready()), Nr.Mask(Gr.U(1n+p))), room, {==}, {==}))))))

def frame(+p: Nat, +vs: Vs(), +v: Mm.Buffers, +rl: U32, +b: Nat, +q: Nat, +room: Le.Room(vs), +hc: Gc.Le(1n+p, 24n), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q),
  +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+p)), +hr: S.Vars.has(vs, G.Rel(), rl), +hb: {Me.Read(v, 0, G.Reg.base()) == Some{Cd.Low8(Nat.add(960n, b))} : Maybe<&2, U32>}, +hs: {T.D(vs, G.Spec()) == 0 : U32}, h: Sigma<&2, &2, U32, x => {Me.Read(v, 1, Ls.At(Nl.Spot(b, p))) == Some{x} : Maybe<&2, U32>}>, l: In0(v, last.at(rl, 1n+p))) -> Run(vs, v, 1n+p, At.Cs(vs, b, 1n+p)):
  (+w, +hw) = h
  (+f, +hf) = l
  ended(U32.is_eq(Gr.U(1n+p), Tp.Min(Gr.U(1n+p), T.D(vs, G.Fc()))), p, vs, v, rl, b, q, room, hc, fq, pg, le, he, hr, hb, hs, w, hw, f, hf, {==})

def Lasts(c: Nat, +v: Mm.Buffers, +rl: U32) -> Data:
  match c:
    case 0n:
      Unit
    case 1n+(+p):
      In0(v, last.at(rl, 1n+p))

# LEMMA
def ran(c: Nat, +vs: Vs(), +v: Mm.Buffers, +rl: U32, +b: Nat, +q: Nat, +room: Le.Room(vs), +hc: Gc.Le(c, 24n), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q),
  +he: S.Vars.has(vs, G.Ent(), Gr.U(c)), +hr: S.Vars.has(vs, G.Rel(), rl), +hb: {Me.Read(v, 0, G.Reg.base()) == Some{Cd.Low8(Nat.add(960n, b))} : Maybe<&2, U32>}, +hs: {T.D(vs, G.Spec()) == 0 : U32}, l: Lasts(c, v, rl)) -> Run(vs, v, c, At.Cs(vs, b, c)):
  match c l:
    case 0n _:
      +us = {Sets(vs, 0n, rl, v) : Le.Sets()}
      +i1 = Td2.slot(v, b, q, fq, pg, Nl.long.low(b, q, le))
      +i2 = Td2.slot(v, Td2.Late(b), q, fq, pg, At.long(b, q, le))
      (us, (((%known(vs, 0n, rl, room, he, hr) : {Me.Code.run(G.Top(), 0, 0, 0, _, v) == Some{Me.St{Le.Puts(us, _), St.After(At.Cs(vs, b, 0n), v)}} : R.End()};
          Tp.none(T.D(vs, G.Fc()), T.D(vs, G.Me()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), rl, vs, v, Cd.Low8(Nat.add(960n, b)), Ls.At(Nat.add(960n, b)), Ls.At(b), Ls.At(Td2.Late(b)), room,
            hb, Nl.base.shr(b, q, fq, le), Nl.count(b), At.late(b), i1, i2)), (i2, (i1, Unit{}))),
        (({==}, {==}), ((Le.knows(us, vs, G.Fc(), Tp.Min(Gr.U(0n), T.D(vs, G.Fc())), room, {==}, {==}), Le.knows(us, vs, G.Ripe(), Tp.Min(Gr.U(0n), T.D(vs, G.Ripe())), room, {==}, {==})),
          (Le.knows(us, vs, G.Spec(), 0, room, {==}, sv(vs, 0n, rl, v, hs)), Le.knows(us, vs, G.Ready(), U32.and(T.D(vs, G.Ready()), Nr.Mask(Gr.U(0n))), room, {==}, {==}))))))
    case 1n+(+p) l:
      frame(p, vs, v, rl, b, q, room, hc, fq, pg, le, he, hr, hb, hs, Rf.read.in(v, 1, Ls.At(Nl.Spot(b, p)), Td2.slot(v, Nl.Spot(b, p), q, fq, pg, Nl.long.spot(b, p, q, hc, le))), l)
