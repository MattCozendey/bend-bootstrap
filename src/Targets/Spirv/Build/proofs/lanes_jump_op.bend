# The operation of a jump, on what the lane sees
# ==============================================
#
# LEMMA run: jump_one and jump_two go on behind the first word of their function, with one or two values, in the other frame. The return goto_one is that of ./lanes_goto.bend.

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
import ./lanes_goto.bend as Go
import ./lanes_pass_behind.bend as Bh

# d: the function of the call, e: where the values go, a: the other frame, p: the frame
def Us(+d: U32, +e: U32, +a: U32, +p: U32) -> Le.Sets():
  [Le.Known{Ma.PD(), d}, Le.Known{Ma.PE(), e}, Le.Known{Ma.Alt(), a}, Le.Known{Ma.Fp(), p}]

# k: how many values
def Js(+k: U32, +d: U32, +e: U32, +a: U32, +p: U32) -> Le.Sets():
  [Le.Known{Ma.Many.var(), k}, Le.Known{Ma.PD(), e}, Le.Known{Ma.Fp(), a}, Le.Known{Ma.Alt(), p}, Le.Known{Ma.To(), a}, Le.Known{Ma.Next(), U32.add(d, 1)}]

def call.at(+k: U32, +vs: List<&2, U32>, +d: U32, +e: U32, +a: U32, +p: U32, +v: Mm.Buffers, +r: Le.Room(vs)) -> J.Runs(Ma.Jump(Ma.V(Ma.PD()), Ma.K(k)), Le.Puts(Us(d, e, a, p), vs), v, Le.Puts(Js(k, d, e, a, p), Le.Puts(Us(d, e, a, p), vs)), v):
  +u2 = {Us(d, e, a, p) : Le.Sets()}
  +u3 = {Con{Le.Known{Ma.Next(), U32.add(d, 1)}, u2} : Le.Sets()}
  +u4 = {Con{Le.Known{Ma.To(), a}, u3} : Le.Sets()}
  +u5 = {Con{Le.Known{Ma.Alt(), p}, u4} : Le.Sets()}
  +u6 = {Con{Le.Known{Ma.Fp(), a}, u5} : Le.Sets()}
  +u7 = {Con{Le.Known{Ma.PD(), e}, u6} : Le.Sets()}
  +u8 = {Con{Le.Known{Ma.Many.var(), k}, u7} : Le.Sets()}
  +c8 = {Ma.End() : Sh.Code}
  +c7 = {Ma.Let(Ma.Many.var(), Ma.K(k), c8) : Sh.Code}
  +c6 = {Ma.Let(Ma.PD(), Ma.V(Ma.PE()), c7) : Sh.Code}
  +c5 = {Ma.Let(Ma.Fp(), Ma.V(Ma.To()), c6) : Sh.Code}
  +c4 = {Ma.Let(Ma.Alt(), Ma.V(Ma.Fp()), c5) : Sh.Code}
  +c3 = {Ma.Let(Ma.To(), Ma.V(Ma.Alt()), c4) : Sh.Code}
  +fin = {Some{Me.St{Le.Puts(u8, vs), v}} : R.End()}
  T.go.set(Ma.Next(), Ma.Add(Ma.V(Ma.PD()), Ma.K(1)), c3, u2, vs, Nil{}, v, U32.add(d, 1), fin, r, {==}, Unit{}, T.ev.op(Sh.Bin.add{}, Ma.V(Ma.PD()), Ma.K(1), u2, vs, Nil{}, v, d, 1, U32.add(d, 1), {==}, {==}, {==}),
    T.go.set(Ma.To(), Ma.V(Ma.Alt()), c4, u3, vs, Nil{}, v, a, fin, r, {==}, Unit{}, {==},
    T.go.set(Ma.Alt(), Ma.V(Ma.Fp()), c5, u4, vs, Nil{}, v, p, fin, r, {==}, Unit{}, {==},
    T.go.set(Ma.Fp(), Ma.V(Ma.To()), c6, u5, vs, Nil{}, v, a, fin, r, {==}, Unit{}, {==},
    T.go.set(Ma.PD(), Ma.V(Ma.PE()), c7, u6, vs, Nil{}, v, e, fin, r, {==}, Unit{}, {==},
    T.go.set(Ma.Many.var(), Ma.K(k), c8, u7, vs, Nil{}, v, k, fin, r, {==}, Unit{}, {==},
    {==}))))))

def call(+k: U32, +vs: List<&2, U32>, +d: U32, +e: U32, +a: U32, +p: U32, +v: Mm.Buffers, +r: Le.Room(vs), +hd: S.Vars.has(vs, Ma.PD(), d), +he: S.Vars.has(vs, Ma.PE(), e), +ha: S.Vars.has(vs, Ma.Alt(), a), +hp: S.Vars.has(vs, Ma.Fp(), p)) -> J.Runs(Ma.Jump(Ma.V(Ma.PD()), Ma.K(k)), vs, v, Le.Puts(Js(k, d, e, a, p), vs), v):
  %Le.selfs(Us(d, e, a, p), vs, (hd, (he, (ha, (hp, Unit{}))))) : J.Runs(Ma.Jump(Ma.V(Ma.PD()), Ma.K(k)), _, v, Le.Puts(Js(k, d, e, a, p), _), v)
  call.at(k, vs, d, e, a, p, v, r)

# Any of the three
# ----------------

# xl: the function of a return, yl, yh: its value
def Out(o: Bh.Jump, +xl: U32, +yl: U32, +yh: U32, +d: U32, +e: U32, +a: U32, +p: U32) -> Le.Sets():
  match o:
    case Bh.Jump.one{}:
      Js(1, d, e, a, p)
    case Bh.Jump.two{}:
      Js(2, d, e, a, p)
    case Bh.Jump.goto{}:
      Go.Gs(xl, yl, yh, e, a, p)

def Reads(o: Bh.Jump, +v: Mm.Buffers, +xl: U32, +d: U32) -> Data:
  match o:
    case Bh.Jump.goto{}:
      {Me.Read(v, 3, xl) == Some{d} : Maybe<&2, U32>}
    case _:
      Unit

# LEMMA. A return asks that its function takes as many words as the jump says
def run(o: Bh.Jump, +vs: List<&2, U32>, +xl: U32, +yl: U32, +yh: U32, +d: U32, +e: U32, +a: U32, +p: U32, +v: Mm.Buffers, +long: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +hx: S.Vars.has(vs, Ma.XL(), xl), +hy: S.Vars.has(vs, Ma.YL(), yl), +hh: S.Vars.has(vs, Ma.YHi(), yh), +hd: S.Vars.has(vs, Ma.PD(), d), +he: S.Vars.has(vs, Ma.PE(), e), +ha: S.Vars.has(vs, Ma.Alt(), a), +hp: S.Vars.has(vs, Ma.Fp(), p),
  f: Reads(o, v, xl, d)) -> J.Runs(Ma.Op.code(Bh.Jump.op(o)), vs, v, Le.Puts(Out(o, xl, yl, yh, d, e, a, p), vs), v):
  match o f:
    case Bh.Jump.one{} _:
      call(1, vs, d, e, a, p, v, T.room(vs, long), hd, he, ha, hp)
    case Bh.Jump.two{} _:
      call(2, vs, d, e, a, p, v, T.room(vs, long), hd, he, ha, hp)
    case Bh.Jump.goto{} +f0:
      Go.goto(vs, xl, yl, yh, d, e, a, p, v, long, hx, hy, hh, hd, he, ha, hp, f0)

# what it sets: all of it is among the variables of a return
def sets(o: Bh.Jump, +vs: List<&2, U32>, +xl: U32, +yl: U32, +yh: U32, +d: U32, +e: U32, +a: U32, +p: U32) -> J.Sets(vs, Le.Puts(Out(o, xl, yl, yh, d, e, a, p), vs), Go.Goto.vars()):
  match o:
    case Bh.Jump.one{}:
      (Js(1, d, e, a, p), ({==}, ({==}, {==})))
    case Bh.Jump.two{}:
      (Js(2, d, e, a, p), ({==}, ({==}, {==})))
    case Bh.Jump.goto{}:
      (Go.Gs(xl, yl, yh, e, a, p), ({==}, ({==}, {==})))
