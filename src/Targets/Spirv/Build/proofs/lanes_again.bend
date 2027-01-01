# lanes: a lane begins another work in the same epoch
# ===================================================
#
# Fresh and then Clean of ../../Machine/group.bend, when the piece of the lane is made already. lanes_begin.bend, first, is the first work. The nursery and the old space stay where the work before had them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/rows.bend as Ro
import ../../Machine/proofs/operand.bend as O
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_show.bend as Shw
import ./lanes_begin.bend as Be
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc

def Ended(+lo: U32, +pc: U32) -> St.Stores():
  Fc.Ended(lo, pc, Nil{})

# the only word that Fresh writes then says again where the piece ends
def later.idle(+n: Lr.Nums, +bs: Mm.Buffers, +lo: U32, +pc: U32, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +t: St.There(Ended(lo, pc), bs), +ends: {U32.add(lo, O.Left(pc, 16n)) == Cd.Low8(end) : U32},
  id: Cc.Idle(n, bs, start, lim, base, old, end, next)) -> Cc.Idle(n, St.After(Ended(lo, pc), bs), start, lim, base, old, end, next):
  (((+a1, +a2), ((+m1, +m2), ((+b1, +b2), ((+o1, +o2), (_, +e2))))), (nx, (ze, (+h17, (+h19, (+h21, (+h23, (+h25, +h27)))))))) = id
  +cs = Ended(lo, pc)
  +ds = St.After(cs, bs)
  (((Cc.now(cs, bs, 40, Cd.Low8(start), t, a1), Cc.now(cs, bs, 41, 0, t, a2)), ((Cc.now(cs, bs, 50, Cd.Low8(lim), t, m1), Cc.now(cs, bs, 51, 0, t, m2)), ((Cc.now(cs, bs, 54, Cd.Low8(base), t, b1), Cc.now(cs, bs, 55, 0, t, b2)),
      ((Cc.now(cs, bs, 42, Cd.Low8(old), t, o1), Cc.now(cs, bs, 43, 0, t, o2)), (Cc.now(cs, bs, 28, Cd.Low8(end), t, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.add(lo, O.Left(pc, 16n)), Cd.Low8(end), ends)), Cc.now(cs, bs, 29, 0, t, e2)))))),
    (Cc.has.kept(n, next, bs, ds, 15n, St.kept(cs, bs, 0, 30, t, {==}), St.kept(cs, bs, 0, 31, t, {==}), nx), (Cc.has.kept(n, Nt.Wd.num{0n}, bs, ds, 22n, St.kept(cs, bs, 0, 44, t, {==}), St.kept(cs, bs, 0, 45, t, {==}), ze),
      (Cc.now(cs, bs, 17, 0, t, h17), (Cc.now(cs, bs, 19, 0, t, h19), (Cc.now(cs, bs, 21, 0, t, h21), (Cc.now(cs, bs, 23, 0, t, h23), (Cc.now(cs, bs, 25, 0, t, h25), Cc.now(cs, bs, 27, 0, t, h27)))))))))

# the buffers after both
def Begun(+lo: U32, +pc: U32, +rel: U32, +start: Nat, +lim: Nat, +old: Nat, +bs: Mm.Buffers) -> Mm.Buffers:
  St.After(Be.Cleaned(start, lim, old, rel), St.After(Ended(lo, pc), bs))

# LAW: a later work of a lane in the epoch e, whose piece ends at the word end: the code comes to the end, and the registers are those of a lane with no cell in the places that it had
def later(+n: Lr.Nums, +l: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +lo: U32, +pc: U32, +rel: U32, +m: U32, +e: U32, +k: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +r: Le.Room(vs), +t: St.There(Ended(lo, pc), bs),
  +u: St.There(Be.Cleaned(start, lim, old, rel), St.After(Ended(lo, pc), bs)), hm: Cc.Read(bs, U32.add(rel, G.At.made()), m), he: Cc.Read(bs, U32.add(rel, G.At.epoch()), e), eq: {U32.is_eq(m, U32.add(e, 1)) == True{} : Bool},
  +c: {U32.is_le(64, U32.add(rel, G.At.copy())) == True{} : Bool}, +f: {U32.is_le(64, U32.add(rel, G.At.follow())) == True{} : Bool}, ends: {U32.add(lo, O.Left(pc, 16n)) == Cd.Low8(end) : U32}, ek: {Cd.Low8(k) == Cc.Slack8() : U32},
  lows: Cc.Lows(k, start, lim, base, old, end), id: Cc.Idle(n, bs, start, lim, base, old, end, next)) ->
  K.P2({Me.Code.run(G.Seq(G.Fresh(), G.Clean()), l, 0, 0, Le.Puts(Fc.Known(lo, pc, rel), vs), bs) ==
      Some{Me.St{Le.Puts(Cc.Frozen.vars(Cd.Low8(old), Cc.Known(rel)), Le.Puts(Fc.Known(lo, pc, rel), vs)), Begun(lo, pc, rel, start, lim, old, bs)}} : Maybe<&2, Me.St>},
    S.Space.at(n, Begun(lo, pc, rel, start, lim, old, bs), Shw.Space.empty(k, start, lim, base, old, end, next))):
  +us = Fc.Known(lo, pc, rel)
  +ws = Le.Puts(us, vs)
  +ds = St.After(Ended(lo, pc), bs)
  +id2 = later.idle(n, bs, lo, pc, start, lim, base, old, end, next, t, ends, id)
  +out = {Some{Me.St{Le.Puts(Cc.Frozen.vars(Cd.Low8(old), Cc.Known(rel)), ws), Begun(lo, pc, rel, start, lim, old, bs)}} : Maybe<&2, Me.St>}
  (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Seq(G.Fresh(), G.Clean()), l, 0, 0, ws, bs), Me.Code.run(G.Clean(), l, 0, 0, ws, ds), out,
      Ro.seq(1, G.Fresh(), Sh.Code.end{}, G.Clean(), l, ws, bs, ws, ds, {==}, Fc.fresh.later(l, vs, bs, lo, pc, rel, m, e, r, t, hm, he, eq)),
      (%Be.rel.known(lo, pc, rel, vs, r) : {Me.Code.run(G.Clean(), l, 0, 0, _, ds) == out : Maybe<&2, Me.St>};
        Be.clean.idle(n, l, ws, ds, rel, start, lim, old, Le.room.puts(us, vs, r), u, c, f, Be.idle.start(n, ds, start, lim, base, old, end, next, id2)))),
    Cc.clean.space(n, ds, rel, k, start, lim, base, old, end, next, u, c, f, ek, lows, id2))
