# A turn inside a function is no jump
# ===================================
#
# For Jumps of ./lanes_done_parts.bend. LEMMA plain: a turn inside a function, (Inside of ./lanes_hops.bend), is Plain, or it trapped. LEMMA calm: before the return of the run the word 0 of control is 0, so the turn in front of it did not trap.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U32p
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/asks_turn.bend as At
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ./lanes_walk_more.bend as Wm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_turns.bend as Tu
import ./lanes_over_run.bend as Ov
import ./lanes_sprung.bend as Sp
import ./lanes_walks_view.bend as Wv
import ./lanes_steps.bend as Ls
import ./lanes_hops.bend as Ho
import ../../../../Shared/proofs/nat.bend as Nb
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ./lanes_hops_kind.bend as Hk
import ./lanes_done_parts.bend as Dp
import ./lanes_one.bend as Oe
import ./lanes_ways.bend as Wy
import ./lanes_x2.bend as X
import ../../Link/proofs/ins.bend as I
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_hops.bend as Hs
import ../../Machine/proofs/host/more.bend as Mo

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# The five jumps
# --------------

def Five(+y: U32) -> Data:
  Gc.Alt(Gc.Alt({y == 0 : U32}, Gc.Alt({y == 1 : U32}, {y == 2 : U32})), Gc.Alt({y == 3 : U32}, {y == 4 : U32}))

def five.at(n: Nat, +y: U32, +e: {U32.from_nat(n) == y : U32}, h: {Nat.is_lt(n, 5n) == True{} : Bool}) -> Five(y):
  match n:
    case 0n:
      Inl{Inl{Equal.sym(U32, 0, y, e)}}
    case 1n:
      Inl{Inr{Inl{Equal.sym(U32, 1, y, e)}}}
    case 2n:
      Inl{Inr{Inr{Equal.sym(U32, 2, y, e)}}}
    case 3n:
      Inr{Inl{Equal.sym(U32, 3, y, e)}}
    case 4n:
      Inr{Inr{Equal.sym(U32, 4, y, e)}}
    case 5n:
      K.ff(Five(y), h)
    case 6n+_:
      K.ff(Five(y), h)

def five(+y: U32, +h: {U32.is_lt(y, 5) == True{} : Bool}) -> Five(y):
  five.at(U32.to_nat(y), y, Nb.from.to(y), Q.lt.nat(y, 5, h))

def back(+x: U32, +k: U32, +e: {U32.sub(x, 62) == k : U32}) -> {x == U32.add(k, 62) : U32}:
  %e : {x == U32.add(_, 62) : U32}
  Equal.sym(U32, U32.add(U32.sub(x, 62), 62), x, Gr.back(x, 62))

def kinds(+c: U32, h: Five(U32.sub(U32.and(c, 127), 62))) -> Gc.Alt(Hk.Jumps(c), Hk.Gotos(c)):
  match h:
    case Inl{Inl{+e}}:
      Inl{Inl{back(U32.and(c, 127), 0, e)}}
    case Inl{Inr{Inl{+e}}}:
      Inl{Inr{Inl{back(U32.and(c, 127), 1, e)}}}
    case Inl{Inr{Inr{+e}}}:
      Inl{Inr{Inr{back(U32.and(c, 127), 2, e)}}}
    case Inr{Inl{+e}}:
      Inr{Inl{back(U32.and(c, 127), 3, e)}}
    case Inr{Inr{+e}}:
      Inr{Inr{back(U32.and(c, 127), 4, e)}}

def jumps(+one: Bool, +c: U32, +h: {Qr.Hop.bad(one, c) == True{} : Bool}) -> Gc.Alt(Hk.Jumps(c), Hk.Gotos(c)):
  kinds(c, five(U32.sub(U32.and(c, 127), 62), K.and.l(Qr.Hop.op(c), one || Qr.Hop.goto(c), h)))

# The turn
# --------

# at the depth sp, the operation that stands at pc is c
def depth.at(+v: Mm.Buffers, +pc: U32, +sp: U32, +k: U32, +c: U32, +r: {Me.Read(v, 3, pc) == Some{k} : Mu()}, +e: {c == U32.and(k, 255) : U32}, +h: {Qr.Hop.bad(U32.is_eq(sp, 1), c) == False{} : Bool}) -> {Qr.Hop.at(Qr.Hop.one(Some{sp}), v, Some{pc}) == False{} : Bool}:
  %Equal.sym(Mu(), Me.Read(v, 3, pc), Some{k}, r) : {Qr.Hop.word(U32.is_eq(sp, 1), _) == False{} : Bool}
  %e : {Qr.Hop.bad(U32.is_eq(sp, 1), _) == False{} : Bool}
  h

def cases(b: Bool, +two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +us: Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +ws: Vs(), +f: Tr.From(two, us, S.Cpu{pc, fp, alt, sp, acc}), +tm: N.Turned(two, us, m, ws, m2), +t: N.Turned(two, us, v, ws, u), +w: S.Vars.cpu(ws, d1), +al: Hs.Alive(us), +c: U32, +hc: La.V(ws, Ma.Code(), c),
  +k: U32, +r: {Me.Read(v, 3, pc) == Some{k} : Mu()}, +e: {c == U32.and(k, 255) : U32}, +h: {(Bool.not(Qr.Hop.bad(U32.is_eq(sp, 1), c)) || Qr.Hop.halts(R.Run(Ma.Turn(), 0, 0, us, m))) == True{} : Bool}, +g: {Qr.Hop.bad(U32.is_eq(sp, 1), c) == b : Bool}) -> Gc.Alt(Dp.Plain(two, S.Cpu{pc, fp, alt, sp, acc}, v), Tu.Traps(two, S.Cpu{pc, fp, alt, sp, acc}, v)):
  match b:
    case True{}:
      Inr{Hk.trapped(two, S.Cpu{pc, fp, alt, sp, acc}, v, d1, u, us, m, m2, ws, f, tm, t, w, al, c, hc, jumps(U32.is_eq(sp, 1), c, g), Hk.may.of(Qr.Hop.bad(U32.is_eq(sp, 1), c), Qr.Hop.halts(R.Run(Ma.Turn(), 0, 0, us, m)), h, g))}
    case False{}:
      Inl{Inl{depth.at(v, pc, sp, k, c, r, e, g)}}

def some(+a: U32, +b: U32, +x: Mu(), +h: {x == Some{a} : Mu()}, +g: {x == Some{b} : Mu()}) -> {a == b : U32}:
  Equal.cong(Mu(), U32, y => Maybe.default(&2, U32, y, 0), Some{a}, Some{b}, Equal.trans(Mu(), Some{a}, x, Some{b}, Equal.sym(Mu(), x, Some{a}, h), g))

def heads(+two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +us: Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +ws: Vs(), +f: Tr.From(two, us, S.Cpu{pc, fp, alt, sp, acc}), +tm: N.Turned(two, us, m, ws, m2), +t: N.Turned(two, us, v, ws, u), +w: S.Vars.cpu(ws, d1), +al: Hs.Alive(us), +hp: La.V(us, Ma.Pc(), pc), +hs: La.V(us, Ma.Sp(), sp),
  +h: {(Bool.not(Qr.Hop.at(Qr.Hop.one(Me.At(U32, us, Ma.Sp(), 0)), m, Me.At(U32, us, Ma.Pc(), 0))) || Qr.Hop.halts(R.Run(Ma.Turn(), 0, 0, us, m))) == True{} : Bool}, g: Sp.Headed(m, pc, ws), j: Sp.Headed(v, pc, ws)) -> Gc.Alt(Dp.Plain(two, S.Cpu{pc, fp, alt, sp, acc}, v), Tu.Traps(two, S.Cpu{pc, fp, alt, sp, acc}, v)):
  match g j:
    case Tuple{+k, Tuple{+r, +hc}} Tuple{+k2, Tuple{+r2, +hc2}}:
      cases(Qr.Hop.bad(U32.is_eq(sp, 1), U32.and(k, 255)), two, pc, fp, alt, sp, acc, v, d1, u, us, m, m2, ws, f, tm, t, w, al, U32.and(k, 255), hc, k2, r2, some(U32.and(k, 255), U32.and(k2, 255), Me.At(U32, ws, Ma.Code(), 0), hc, hc2),
        (%Hk.at.is(us, m, pc, sp, k, hp, hs, r) : {(Bool.not(_) || Qr.Hop.halts(R.Run(Ma.Turn(), 0, 0, us, m))) == True{} : Bool}; h), {==})

def turned(+us: Vs(), +two: Nat, +pc: U32, +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +full: Gt.Full(us), +hp: La.V(us, Ma.Pc(), pc), +t: N.Turned(two, us, v, ws, u)) -> Sp.Headed(v, pc, ws):
  Sp.turned(us, v, pc, ws, u, Ov.fits.full(us, full), hp, K.p2.snd(Gc.And(S.Control.is(v, 0, 0), N.Turn.may(two, us, v)), {R.Run(Ma.Turn(), 0, 0, us, v) == Some{Me.St{ws, u}} : R.End()}, t))

def plain.of(+two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +us: Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +ws: Vs(), f: Tr.From(two, us, S.Cpu{pc, fp, alt, sp, acc}), +g: Tr.From(two, us, S.Cpu{pc, fp, alt, sp, acc}), +tm: N.Turned(two, us, m, ws, m2), +t: N.Turned(two, us, v, ws, u), +w: S.Vars.cpu(ws, d1), +al: Hs.Alive(us),
  +h: {(Bool.not(Qr.Hop.at(Qr.Hop.one(Me.At(U32, us, Ma.Sp(), 0)), m, Me.At(U32, us, Ma.Pc(), 0))) || Qr.Hop.halts(R.Run(Ma.Turn(), 0, 0, us, m))) == True{} : Bool}) -> Gc.Alt(Dp.Plain(two, S.Cpu{pc, fp, alt, sp, acc}, v), Tu.Traps(two, S.Cpu{pc, fp, alt, sp, acc}, v)):
  match f:
    case Tuple{+full, Tuple{Tuple{+hp, Tuple{_, Tuple{_, Tuple{+hs, _}}}}, _}}:
      heads(two, pc, fp, alt, sp, acc, v, d1, u, us, m, m2, ws, g, tm, t, w, al, hp, hs, h, turned(us, two, pc, m, ws, m2, full, hp, tm), turned(us, two, pc, v, ws, u, full, hp, t))

# LEMMA
def plain(+q: Ck.Rule, +ak: Mo.Asks, +two: Nat, d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Hs.Inside(q, ak, two, d, v, d1, u)) -> Gc.Alt(Dp.Plain(two, d, v), Tu.Traps(two, d, v)):
  match d h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+us, Tuple{+m, Tuple{+ws, Tuple{Tuple{Tuple{+f, +w}, Tuple{Tuple{Tuple{+m2, +tm}, +t}, Tuple{_, Tuple{+al, _}}}}, Tuple{+hm, _}}}}}:
      plain.of(two, pc, fp, alt, sp, acc, v, d1, u, us, m, m2, ws, f, f, tm, t, w, al, hm)

# The end of the run
# ------------------

# LEMMA
def calm(+ev: I.Env, +st: I.St, +w: Nt.Wd, +z: S.Cpu, +v: Mm.Buffers, h: Wy.Returns(ev, st, w, z, v)) -> S.Control.is(v, 0, 0):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{Tuple{_, Tuple{+a, _}}, _}, _}, _}}}}}}}}}:
      Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 0), Me.Read(Wy.One(v), 0, 0), Some{0}, Oe.word.back(v, 0, {==}), a)
