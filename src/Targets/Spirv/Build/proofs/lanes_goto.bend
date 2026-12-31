# The return as an operation
# ==========================
#
# LEMMA goto: Ma.Op.code(goto_one), the jump with one value to the function whose number is in X, when the first word of this function says as many words as the jump gives (PD). The lane goes on in its other frame, with
# the operand Y as the value.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/lets.bend as Le
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_steps.bend as T
import ./lanes_note_run.bend as Nr
import ./lanes_before.bend as Bf
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ./lanes_bottom.bend as Bo

# d: the shape of the call, e: where the words go, a: the other frame, p: the frame
def Us(+vs: List<&2, U32>, +xl: U32, +yl: U32, +yh: U32, +d: U32, +e: U32, +a: U32, +p: U32) -> Le.Sets():
  [Le.Known{Ma.XL(), xl}, Le.Known{Ma.YL(), yl}, Le.Known{Ma.YHi(), yh}, Le.Known{Ma.PD(), d}, Le.Known{Ma.PE(), e}, Le.Known{Ma.Alt(), a}, Le.Known{Ma.Fp(), p}]

# what it sets, the last one first
def Gs(+xl: U32, +yl: U32, +yh: U32, +e: U32, +a: U32, +p: U32) -> Le.Sets():
  [Le.Known{Ma.Many.var(), 1}, Le.Known{Ma.PD(), e}, Le.Known{Ma.Fp(), a}, Le.Known{Ma.Alt(), p}, Le.Known{Ma.To(), a}, Le.Known{Ma.Next(), U32.add(xl, 1)}, Le.Known{Ma.RH(), yh}, Le.Known{Ma.RL(), yl}]

def Goto.vars() -> List<&2, U32>:
  [Ma.RL(), Ma.RH(), Ma.Next(), Ma.To(), Ma.Alt(), Ma.Fp(), Ma.PD(), Ma.Many.var()]

# a question with two parts whose answer is yes
def yes.else(+t: Sh.Exp, +c: Sh.Code, +b: Sh.Code, +us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +x: U32, +fin: R.End(), +r: Le.Room(vs), +ok: Le.Yes(Le.Sets.ok(us)), +h: T.Ev(t, us, vs, Nil{}, v, x), +y: {U32.is_ne(x, 0) == True{} : Bool}, next: T.Go(c, us, vs, Nil{}, v, fin)) ->
  T.Go(Sh.Code.if{t, c, b, Ma.End()}, us, vs, Nil{}, v, fin):
  R.if.yes(o => {o == fin : R.End()}, t, c, b, Ma.End(), 0, 0, Le.Puts(us, vs), v, x, T.ev.is(t, us, vs, Nil{}, v, x, r, ok, Unit{}, h), y,
    Equal.trans(R.End(), R.Then(Me.Code.run(c, 0, 0, 0, Le.Puts(us, vs), v), Ma.End(), 0, 0), Me.Code.run(c, 0, 0, 0, Le.Puts(us, vs), v), fin, Jp.nothing(Me.Code.run(c, 0, 0, 0, Le.Puts(us, vs), v), 0, 0), next))

def goto.at(+vs: List<&2, U32>, +xl: U32, +yl: U32, +yh: U32, +d: U32, +e: U32, +a: U32, +p: U32, +v: Mm.Buffers, +r: Le.Room(vs), +f: {Me.Read(v, 3, xl) == Some{d} : Maybe<&2, U32>}) -> J.Runs(Ma.Op.code(Ma.Op.goto_one{}), Le.Puts(Us(vs, xl, yl, yh, d, e, a, p), vs), v, Le.Puts(Gs(xl, yl, yh, e, a, p), Le.Puts(Us(vs, xl, yl, yh, d, e, a, p), vs)), v):
  +u0 = {Us(vs, xl, yl, yh, d, e, a, p) : Le.Sets()}
  +u1 = {Con{Le.Known{Ma.RL(), yl}, u0} : Le.Sets()}
  +u2 = {Con{Le.Known{Ma.RH(), yh}, u1} : Le.Sets()}
  +u3 = {Con{Le.Known{Ma.Next(), U32.add(xl, 1)}, u2} : Le.Sets()}
  +u4 = {Con{Le.Known{Ma.To(), a}, u3} : Le.Sets()}
  +u5 = {Con{Le.Known{Ma.Alt(), p}, u4} : Le.Sets()}
  +u6 = {Con{Le.Known{Ma.Fp(), a}, u5} : Le.Sets()}
  +u7 = {Con{Le.Known{Ma.PD(), e}, u6} : Le.Sets()}
  +u8 = {Con{Le.Known{Ma.Many.var(), 1}, u7} : Le.Sets()}
  +c8 = {Ma.End() : Sh.Code}
  +c7 = {Ma.Let(Ma.Many.var(), Ma.K(1), c8) : Sh.Code}
  +c6 = {Ma.Let(Ma.PD(), Ma.V(Ma.PE()), c7) : Sh.Code}
  +c5 = {Ma.Let(Ma.Fp(), Ma.V(Ma.To()), c6) : Sh.Code}
  +c4 = {Ma.Let(Ma.Alt(), Ma.V(Ma.Fp()), c5) : Sh.Code}
  +c3 = {Ma.Let(Ma.To(), Ma.V(Ma.Alt()), c4) : Sh.Code}
  +c2 = {Ma.Let(Ma.Next(), Ma.Add(Ma.X(), Ma.K(1)), c3) : Sh.Code}
  +c1 = {Ma.Let(Ma.RH(), Ma.YH(), c2) : Sh.Code}
  +c0 = {Ma.Let(Ma.RL(), Ma.Y(), c1) : Sh.Code}
  +fin = {Some{Me.St{Le.Puts(u8, vs), v}} : R.End()}
  +same = {Wo.same(d) : {U32.is_eq(d, d) == True{} : Bool}}
  +t = {Ma.Eq(Sh.Exp.at{3, Ma.X()}, Ma.V(Ma.PD())) : Sh.Exp}
  yes.else(t, c0, Ma.Stop(Ma.K(6)), u0, vs, v, Me.Bit(U32.is_eq(d, d)), fin, r, {==}, T.ev.op(Sh.Bin.eq{}, Sh.Exp.at{3, Ma.X()}, Ma.V(Ma.PD()), u0, vs, Nil{}, v, d, d, Me.Bit(U32.is_eq(d, d)), T.ev.at(3, Ma.X(), u0, vs, Nil{}, v, xl, d, {==}, f), {==}, {==}), Wo.bit.yes(U32.is_eq(d, d), same),
    T.go.set(Ma.RL(), Ma.Y(), c1, u0, vs, Nil{}, v, yl, fin, r, {==}, Unit{}, {==},
    T.go.set(Ma.RH(), Ma.YH(), c2, u1, vs, Nil{}, v, yh, fin, r, {==}, Unit{}, {==},
    T.go.set(Ma.Next(), Ma.Add(Ma.X(), Ma.K(1)), c3, u2, vs, Nil{}, v, U32.add(xl, 1), fin, r, {==}, Unit{}, T.ev.op(Sh.Bin.add{}, Ma.X(), Ma.K(1), u2, vs, Nil{}, v, xl, 1, U32.add(xl, 1), {==}, {==}, {==}),
    T.go.set(Ma.To(), Ma.V(Ma.Alt()), c4, u3, vs, Nil{}, v, a, fin, r, {==}, Unit{}, {==},
    T.go.set(Ma.Alt(), Ma.V(Ma.Fp()), c5, u4, vs, Nil{}, v, p, fin, r, {==}, Unit{}, {==},
    T.go.set(Ma.Fp(), Ma.V(Ma.To()), c6, u5, vs, Nil{}, v, a, fin, r, {==}, Unit{}, {==},
    T.go.set(Ma.PD(), Ma.V(Ma.PE()), c7, u6, vs, Nil{}, v, e, fin, r, {==}, Unit{}, {==},
    T.go.set(Ma.Many.var(), Ma.K(1), c8, u7, vs, Nil{}, v, 1, fin, r, {==}, Unit{}, {==},
    {==})))))))))

# LEMMA
def goto(+vs: List<&2, U32>, +xl: U32, +yl: U32, +yh: U32, +d: U32, +e: U32, +a: U32, +p: U32, +v: Mm.Buffers, +long: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, hx: S.Vars.has(vs, Ma.XL(), xl), hy: S.Vars.has(vs, Ma.YL(), yl), hh: S.Vars.has(vs, Ma.YHi(), yh), hd: S.Vars.has(vs, Ma.PD(), d), he: S.Vars.has(vs, Ma.PE(), e), ha: S.Vars.has(vs, Ma.Alt(), a), hp: S.Vars.has(vs, Ma.Fp(), p),
  +f: {Me.Read(v, 3, xl) == Some{d} : Maybe<&2, U32>}) -> J.Runs(Ma.Op.code(Ma.Op.goto_one{}), vs, v, Le.Puts(Gs(xl, yl, yh, e, a, p), vs), v):
  %Le.selfs(Us(vs, xl, yl, yh, d, e, a, p), vs, (hx, (hy, (hh, (hd, (he, (ha, (hp, Unit{})))))))) : J.Runs(Ma.Op.code(Ma.Op.goto_one{}), _, v, Le.Puts(Gs(xl, yl, yh, e, a, p), _), v)
  goto.at(vs, xl, yl, yh, d, e, a, p, v, T.room(vs, long), f)
