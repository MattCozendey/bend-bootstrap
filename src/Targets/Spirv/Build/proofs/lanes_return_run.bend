# The operation of a return
# =========================
#
# LEMMA goes: goto_one of ../../Machine/impl.bend, when the function at the place xl takes one value. It sets the variables Goto.vars of ./lanes_pops.bend and writes no word of a buffer. So for the kinds pops and joins the
# turn has to give only that no lane is to stop or to show its calls.

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_joins.bend as Jo
import ./lanes_last_jump.bend as Lj
import ./lanes_pops.bend as Po

# what the operation reads: where the function is, the value, how many words it takes, where it goes, and the two frames
def Us(+xl: U32, +yl: U32, +yh: U32, +p: U32, +e: U32, +alt: U32, +fp: U32) -> Le.Sets():
  [Le.Known{Ma.XL(), xl}, Le.Known{Ma.YL(), yl}, Le.Known{Ma.YHi(), yh}, Le.Known{Ma.PD(), p}, Le.Known{Ma.PE(), e}, Le.Known{Ma.Alt(), alt}, Le.Known{Ma.Fp(), fp}]

def Asks(+ds: List<&2, U32>, +xl: U32, +yl: U32, +yh: U32, +p: U32, +e: U32, +alt: U32, +fp: U32) -> Data:
  Le.Has.all(Us(xl, yl, yh, p, e, alt, fp), ds)

# what it sets
def New(+xl: U32, +yl: U32, +yh: U32, +e: U32, +alt: U32, +fp: U32) -> Le.Sets():
  [Le.Known{Ma.Many.var(), 1}, Le.Known{Ma.PD(), e}, Le.Known{Ma.Fp(), alt}, Le.Known{Ma.Alt(), fp}, Le.Known{Ma.To(), alt}, Le.Known{Ma.Next(), U32.add(xl, 1)}, Le.Known{Ma.RH(), yh}, Le.Known{Ma.RL(), yl}]

def one(+p: U32) -> {Me.Bin.eval(Sh.Bin.eq{}, p, p) == Some{1} : Maybe<&2, U32>}:
  Equal.cong(Bool, Maybe<&2, U32>, b => Some{Me.Bit(b)}, U32.is_eq(p, p), True{}, Q.eq.same(p))

# from the list in which these variables are known
def run(+ds: List<&2, U32>, +u: Mm.Buffers, +xl: U32, +yl: U32, +yh: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +r: Le.Room(ds), +rd: {Me.Read(u, 3, xl) == Some{p} : Maybe<&2, U32>}) ->
  J.Runs(Ma.Op.code(Ma.Op.goto_one{}), Le.Puts(Us(xl, yl, yh, p, e, alt, fp), ds), u, Le.Puts(New(xl, yl, yh, e, alt, fp), Le.Puts(Us(xl, yl, yh, p, e, alt, fp), ds)), u):
  +fin = {Some{Me.St{Le.Puts(New(xl, yl, yh, e, alt, fp), Le.Puts(Us(xl, yl, yh, p, e, alt, fp), ds)), u}} : R.End()}
  +u0 = {Us(xl, yl, yh, p, e, alt, fp) : Le.Sets()}
  +u1 = {Con{Le.Known{Ma.RL(), yl}, u0} : Le.Sets()}
  +u2 = {Con{Le.Known{Ma.RH(), yh}, u1} : Le.Sets()}
  +u3 = {Con{Le.Known{Ma.Next(), U32.add(xl, 1)}, u2} : Le.Sets()}
  +u4 = {Con{Le.Known{Ma.To(), alt}, u3} : Le.Sets()}
  +u5 = {Con{Le.Known{Ma.Alt(), fp}, u4} : Le.Sets()}
  +u6 = {Con{Le.Known{Ma.Fp(), alt}, u5} : Le.Sets()}
  +u7 = {Con{Le.Known{Ma.PD(), e}, u6} : Le.Sets()}
  +c7 = {Ma.Many(Ma.K(1)) : Sh.Code}
  +c6 = {Ma.Let(Ma.PD(), Ma.V(Ma.PE()), c7) : Sh.Code}
  +c5 = {Ma.Let(Ma.Fp(), Ma.V(Ma.To()), c6) : Sh.Code}
  +c4 = {Ma.Let(Ma.Alt(), Ma.V(Ma.Fp()), c5) : Sh.Code}
  +c3 = {Ma.Let(Ma.To(), Ma.V(Ma.Alt()), c4) : Sh.Code}
  +c2 = {Ma.Let(Ma.Next(), Ma.Add(Ma.X(), Ma.K(1)), c3) : Sh.Code}
  +c1 = {Ma.Let(Ma.RH(), Ma.YH(), c2) : Sh.Code}
  +c0 = {Ma.Let(Ma.RL(), Ma.Y(), c1) : Sh.Code}
  +t = {Ma.Eq(Sh.Exp.at{3, Ma.X()}, Ma.V(Ma.PD())) : Sh.Exp}
  +asks = {T.ev.op(Sh.Bin.eq{}, Sh.Exp.at{3, Ma.X()}, Ma.V(Ma.PD()), u0, ds, Nil{}, u, p, p, 1, T.ev.at(3, Ma.X(), u0, ds, Nil{}, u, xl, p, {==}, rd), {==}, one(p)) : T.Ev(t, u0, ds, Nil{}, u, 1)}
  +body = {T.go.set(Ma.RL(), Ma.Y(), c1, u0, ds, Nil{}, u, yl, fin, r, {==}, Unit{}, {==},
    T.go.set(Ma.RH(), Ma.YH(), c2, u1, ds, Nil{}, u, yh, fin, r, {==}, Unit{}, {==},
    T.go.set(Ma.Next(), Ma.Add(Ma.X(), Ma.K(1)), c3, u2, ds, Nil{}, u, U32.add(xl, 1), fin, r, {==}, Unit{}, {==},
    T.go.set(Ma.To(), Ma.V(Ma.Alt()), c4, u3, ds, Nil{}, u, alt, fin, r, {==}, Unit{}, {==},
    T.go.set(Ma.Alt(), Ma.V(Ma.Fp()), c5, u4, ds, Nil{}, u, fp, fin, r, {==}, Unit{}, {==},
    T.go.set(Ma.Fp(), Ma.V(Ma.To()), c6, u5, ds, Nil{}, u, alt, fin, r, {==}, Unit{}, {==},
    T.go.set(Ma.PD(), Ma.V(Ma.PE()), c7, u6, ds, Nil{}, u, e, fin, r, {==}, Unit{}, {==},
    T.go.set(Ma.Many.var(), Ma.K(1), Ma.End(), u7, ds, Nil{}, u, 1, fin, r, {==}, Unit{}, {==}, {==})))))))) : T.Go(c0, u0, ds, Nil{}, u, fin)}
  Lj.when.yes(t, c0, Ma.Stop(Ma.K(6)), Le.Puts(u0, ds), u, 1, Le.Puts(New(xl, yl, yh, e, alt, fp), Le.Puts(u0, ds)), u, T.ev.is(t, u0, ds, Nil{}, u, 1, r, {==}, Unit{}, asks), {==}, body)

# LEMMA. no: no lane is to stop, and none is to show its calls, after the operation
def goes(+ds: List<&2, U32>, +u: Mm.Buffers, +xl: U32, +yl: U32, +yh: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +r: Le.Room(ds), +k: Asks(ds, xl, yl, yh, p, e, alt, fp), +rd: {Me.Read(u, 3, xl) == Some{p} : Maybe<&2, U32>}, +hg: S.Vars.has(ds, G.Goes(), 1),
  no: Gc.And(R.Is(G.Due(), Le.Puts(New(xl, yl, yh, e, alt, fp), ds), u, 0), R.Is(G.Soon(), Le.Puts(New(xl, yl, yh, e, alt, fp), ds), u, 0))) -> Po.Goes(ds, u, Le.Puts(New(xl, yl, yh, e, alt, fp), ds)):
  +self = {Le.selfs(Us(xl, yl, yh, p, e, alt, fp), ds, k) : {Le.Puts(Us(xl, yl, yh, p, e, alt, fp), ds) == ds : List<&2, U32>}}
  +j = {(New(xl, yl, yh, e, alt, fp), ({==}, ({==}, {==}))) : J.Sets(ds, Le.Puts(New(xl, yl, yh, e, alt, fp), ds), Po.Goto.vars())}
  (j, ((%self : J.Runs(Ma.Op.code(Ma.Op.goto_one{}), _, u, Le.Puts(New(xl, yl, yh, e, alt, fp), _), u); run(ds, u, xl, yl, yh, p, e, alt, fp, r, rd)), (T.sets.stay(ds, Le.Puts(New(xl, yl, yh, e, alt, fp), ds), Po.Goto.vars(), G.Goes(), 1, r, {==}, j, hg), no)))
