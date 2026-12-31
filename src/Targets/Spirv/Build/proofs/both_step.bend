# frames in time: one step of both programs
# =========================================
#
# A step of p and one of the other program, from states that are at the same place. The other program needs two steps for a push of f' with its g, and p
# two when such a frame gets its value.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../group.bend as Gb
import ./hoist_spec.bend as H
import ./hoist_stay.bend as Sy
import ./hoist_enter.bend as E

import ./both_find.bend as F
import ./both_enter.bend as Eb
import ./both_spec.bend as B

def Tr(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def May() -> Data:
  Maybe<&2, Fl.Block>

def Hm() -> Data:
  Maybe<&2, Gb.Hoist>

def Frs() -> Data:
  List<&2, Fl.Frame>

def Vm() -> Data:
  Maybe<&2, Fl.Val>

def O(+st: Bls(), +ps: Pts()) -> Bls():
  Eb.O(st, ps)

def N(+st: Bls(), +ps: Pts()) -> Bls():
  Eb.N(st, ps)

def C(c: Fl.Code, +t: Gb.Hoists()) -> Fl.Code:
  Gb.Code.hoist(c, t)

# States at the same place
# ------------------------

def Len(fs: Frs()) -> Nat:
  List.length(&2, Fl.Frame, fs)

# zs is the stack of the other program where fs is that of p, with wn frames more
def On(+st: Bls(), +ps: Pts(), +wn: Nat, +fs: Frs(), +zs: Frs()) -> Data:
  K.P2(B.Stacks(Fs.Prog{st, ps}, fs, zs), {Len(zs) == Nat.add(wn, Len(fs)) : Nat})

# c is a code of the home h
def Go(ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), c: Fl.Code) -> Data:
  K.P2(Eb.Where(ps, h, all, t), Tr(H.Code.is_framed(c, h, all)))

def Same(+st: Bls(), +ps: Pts(), s: Fl.State, u: Fl.State) -> Data:
  match s u:
    case Fl.State{+c, +e, +fs} Fl.State{+d, +e2, +zs}:
      Sigma<&2, &2, Nt.Home, +h => Sigma<&2, &2, Bls(), +all => Sigma<&2, &2, Gb.Hoists(), +t => K.P2(Go(ps, h, all, t, c), K.P2(K.P2({C(c, t) == d : Fl.Code}, {e == e2 : Fl.Val}), B.Stacks(Fs.Prog{st, ps}, fs, zs)))>>>

# u is where p is after one step more from s
def Late(+st: Bls(), +ps: Pts(), +wn: Nat, +s: Fl.State, +u: Fl.State) -> Data:
  Sigma<&2, &2, Fl.State, +s2 => K.P2({Fl.State.step(O(st, ps), s) == Fl.Step.next{s2} : Fl.Step}, K.P2({1n+Len(H.State.frames(u)) == Nat.add(wn, Len(H.State.frames(s2))) : Nat}, Same(st, ps, s2, u)))>

# a and b: what a step of p and one of the other program give, when it had wn frames more. Where p is wrong nothing is said
def Rel(+st: Bls(), +ps: Pts(), +wn: Nat, a: Fl.Step, b: Fl.Step) -> Data:
  match a b:
    case Fl.Step.wrong{} _:
      Unit
    case Fl.Step.next{+s} Fl.Step.next{+u}:
      Either<&2, &2, K.P2({Len(H.State.frames(u)) == Nat.add(wn, Len(H.State.frames(s))) : Nat}, Same(st, ps, s, u)), Late(st, ps, wn, s, u)>
    case Fl.Step.done{v} Fl.Step.done{u}:
      {v == u : Fl.Val}
    case Fl.Step.stuck{} Fl.Step.stuck{}:
      Unit
    case _ _:
      Empty

# the same frame on both
def on.stack(zs: Frs(), +st: Bls(), +ps: Pts(), +F: Fl.Frame, +fs: Frs(), k: B.Stacks(Fs.Prog{st, ps}, fs, zs)) -> B.Stacks(Fs.Prog{st, ps}, Con{F, fs}, Con{F, zs}):
  match zs:
    case Nil{}:
      ({==}, k)
    case Con{+z, +gr}:
      Inl{({==}, k)}

def on.push(+st: Bls(), +ps: Pts(), +F: Fl.Frame, +fs: Frs(), +zs: Frs(), +wn: Nat, on: On(st, ps, wn, fs, zs)) -> On(st, ps, wn, Con{F, fs}, Con{F, zs}):
  (k, n) = on
  (on.stack(zs, st, ps, F, fs, k), Equal.trans(Nat, 1n+Len(zs), 1n+Nat.add(wn, Len(fs)), Nat.add(wn, 1n+Len(fs)), Equal.cong(Nat, Nat, z => 1n+z, Len(zs), Nat.add(wn, Len(fs)), n), Equal.sym(Nat, Nat.add(wn, 1n+Len(fs)), 1n+Nat.add(wn, Len(fs)), K.add.succ(wn, Len(fs)))))

# Within a block
# --------------

def go(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +c: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, on: On(st, ps, wn, fs, zs), +gc: Go(ps, h, all, t, c)) -> Rel(st, ps, wn, Fl.Step.next{Fl.State{c, e, fs}}, Fl.Step.next{Fl.State{C(c, t), e, zs}}):
  (k, n) = on
  Inl{(n, (h, (all, (t, (gc, (({==}, {==}), k))))))}

def ifs(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), z: Bool, +c: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs), +gc: Go(ps, h, all, t, c)) -> Rel(st, ps, wn, Fl.Step.if(z, Fl.State{c, e, fs}), Fl.Step.if(z, Fl.State{C(c, t), e, zs})):
  match z:
    case True{}:
      go(st, ps, h, all, t, c, e, fs, zs, wn, on, gc)
    case False{}:
      Unit{}

def open(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Fl.Val, +c: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs), +gc: Go(ps, h, all, t, c)) -> Rel(st, ps, wn, Fl.Step.open(v, c, e, fs), Fl.Step.open(v, C(c, t), e, zs)):
  match v:
    case Fl.Val.lab{+k0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q0, +a0, +b0}:
      Unit{}
    case Fl.Val.ctor{+k0, +v0}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k0}:
      Unit{}
    case Fl.Val.fun{+f0, +v0}:
      Unit{}
    case Fl.Val.exp{+f0, +v0}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+a0, +b0}:
      go(st, ps, h, all, t, c, Fl.Val.snoc(Fl.Val.snoc(e, a0), b0), fs, zs, wn, on, gc)

def split(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), tw: Maybe<&2, Fl.Two>, +q: Bool, +c: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs), +gc: Go(ps, h, all, t, c)) -> Rel(st, ps, wn, Fl.Step.split(q, tw, c, e, fs), Fl.Step.split(q, tw, C(c, t), e, zs)):
  match tw:
    case None{}:
      Unit{}
    case Some{Fl.Two{+q1, +a, +b}}:
      ifs(st, ps, h, all, t, Nt.Bool.is_eq(q, Cd.Quan.is_dead(q1)), c, Fl.Val.snoc(Fl.Val.snoc(e, a), b), fs, zs, wn, on, gc)

def unpair(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), tw: Maybe<&2, Fl.Two>, +c: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs), +gc: Go(ps, h, all, t, c)) -> Rel(st, ps, wn, Fl.Step.unpair(tw, c, e, fs), Fl.Step.unpair(tw, C(c, t), e, zs)):
  match tw:
    case None{}:
      Unit{}
    case Some{Fl.Two{+q1, +a, +b}}:
      go(st, ps, h, all, t, c, Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(e, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), a), b), fs, zs, wn, on, gc)

def pick(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), z: Bool, +y: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs), +gy: Go(ps, h, all, t, y), +gm: Go(ps, h, all, t, m)) -> Rel(st, ps, wn, Fl.Step.pick(z, y, m, e, fs), Fl.Step.pick(z, C(y, t), C(m, t), e, zs)):
  match z:
    case True{}:
      go(st, ps, h, all, t, y, e, fs, zs, wn, on, gy)
    case False{}:
      go(st, ps, h, all, t, m, e, fs, zs, wn, on, gm)

def mat(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Fl.Val, +k: List<&2, Word(8n)>, +y: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs), +gy: Go(ps, h, all, t, y), +gm: Go(ps, h, all, t, m)) -> Rel(st, ps, wn, Fl.Step.mat(v, k, y, m, e, fs), Fl.Step.mat(v, k, C(y, t), C(m, t), e, zs)):
  match v:
    case Fl.Val.lab{+k0}:
      pick(st, ps, h, all, t, Sd.Name.is_eq(k0, k), y, m, e, fs, zs, wn, on, gy, gm)
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q0, +a0, +b0}:
      Unit{}
    case Fl.Val.ctor{+k0, +v0}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k0}:
      Unit{}
    case Fl.Val.fun{+f0, +v0}:
      Unit{}
    case Fl.Val.exp{+f0, +v0}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+a0, +b0}:
      Unit{}

def bind(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Vm(), +c: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs), +gc: Go(ps, h, all, t, c)) -> Rel(st, ps, wn, Fl.Step.bind(v, c, e, fs), Fl.Step.bind(v, C(c, t), e, zs)):
  match v:
    case None{}:
      Unit{}
    case Some{+a}:
      go(st, ps, h, all, t, c, Fl.Val.snoc(e, a), fs, zs, wn, on, gc)

def more(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Fl.Val, +y: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs), +gy: Go(ps, h, all, t, y), +gm: Go(ps, h, all, t, m)) -> Rel(st, ps, wn, Fl.Step.more(v, y, m, e, fs), Fl.Step.more(v, C(y, t), C(m, t), e, zs)):
  match v:
    case Fl.Val.lab{+k0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q0, +a0, +b0}:
      Unit{}
    case Fl.Val.ctor{+k0, +v0}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k0}:
      Unit{}
    case Fl.Val.fun{+f0, +v0}:
      Unit{}
    case Fl.Val.exp{+f0, +v0}:
      Unit{}
    case Fl.Val.nil{}:
      go(st, ps, h, all, t, m, e, fs, zs, wn, on, gm)
    case Fl.Val.con{+a0, +b0}:
      go(st, ps, h, all, t, y, e, fs, zs, wn, on, gy)

def arm.hit(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), z: Bool, +vs: Fl.Val, +y: Fl.Code, +o: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs), +gy: Go(ps, h, all, t, y), +go1: Go(ps, h, all, t, o)) -> Rel(st, ps, wn, Fl.Step.arm.hit(z, vs, y, o, e, fs), Fl.Step.arm.hit(z, vs, C(y, t), C(o, t), e, zs)):
  match z:
    case True{}:
      go(st, ps, h, all, t, y, Fl.Val.append(e, vs), fs, zs, wn, on, gy)
    case False{}:
      go(st, ps, h, all, t, o, e, fs, zs, wn, on, go1)

def arm.if(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), z: Bool, +n: Nat, +vs: Fl.Val, +y: Fl.Code, +o: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs), +gy: Go(ps, h, all, t, y), +go1: Go(ps, h, all, t, o), +gm: Go(ps, h, all, t, m)) -> Rel(st, ps, wn, Fl.Step.arm.if(z, n, vs, y, o, m, e, fs), Fl.Step.arm.if(z, n, vs, C(y, t), C(o, t), C(m, t), e, zs)):
  match z:
    case True{}:
      arm.hit(st, ps, h, all, t, Nat.is_eq(n, Fl.Val.length(vs)), vs, y, o, e, fs, zs, wn, on, gy, go1)
    case False{}:
      go(st, ps, h, all, t, m, e, fs, zs, wn, on, gm)

def arm.of(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Maybe<&2, Fl.View>, +k: List<&2, Word(8n)>, +n: Nat, +y: Fl.Code, +o: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs), +gy: Go(ps, h, all, t, y), +go1: Go(ps, h, all, t, o), +gm: Go(ps, h, all, t, m)) -> Rel(st, ps, wn, Fl.Step.arm.of(v, k, n, y, o, m, e, fs), Fl.Step.arm.of(v, k, n, C(y, t), C(o, t), C(m, t), e, zs)):
  match v:
    case None{}:
      Unit{}
    case Some{Fl.View{+j, +vs}}:
      arm.if(st, ps, h, all, t, Sd.Name.is_eq(j, k), n, vs, y, o, m, e, fs, zs, wn, on, gy, go1, gm)

def arm(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Fl.Val, +k: List<&2, Word(8n)>, +n: Nat, +y: Fl.Code, +o: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs), +gy: Go(ps, h, all, t, y), +go1: Go(ps, h, all, t, o), +gm: Go(ps, h, all, t, m)) -> Rel(st, ps, wn, Fl.Step.arm(v, k, n, y, o, m, e, fs), Fl.Step.arm(v, k, n, C(y, t), C(o, t), C(m, t), e, zs)):
  match v:
    case Fl.Val.lab{+k0}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.lab{k0}), k, n, y, o, m, e, fs, zs, wn, on, gy, go1, gm)
    case Fl.Val.rfl{}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.rfl{}), k, n, y, o, m, e, fs, zs, wn, on, gy, go1, gm)
    case Fl.Val.opq{}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.opq{}), k, n, y, o, m, e, fs, zs, wn, on, gy, go1, gm)
    case Fl.Val.tup{+q0, +a0, +b0}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.tup{q0, a0, b0}), k, n, y, o, m, e, fs, zs, wn, on, gy, go1, gm)
    case Fl.Val.ctor{+k0, +v0}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.ctor{k0, v0}), k, n, y, o, m, e, fs, zs, wn, on, gy, go1, gm)
    case Fl.Val.nat{+n0}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.nat{n0}), k, n, y, o, m, e, fs, zs, wn, on, gy, go1, gm)
    case Fl.Val.u32{+x0}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.u32{x0}), k, n, y, o, m, e, fs, zs, wn, on, gy, go1, gm)
    case Fl.Val.word{+n0, +w0}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.word{n0, w0}), k, n, y, o, m, e, fs, zs, wn, on, gy, go1, gm)
    case Fl.Val.odd{+k0}:
      pick(st, ps, h, all, t, Sd.Name.is_eq(k0, k), o, m, e, fs, zs, wn, on, go1, gm)
    case Fl.Val.fun{+f0, +v0}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.fun{f0, v0}), k, n, y, o, m, e, fs, zs, wn, on, gy, go1, gm)
    case Fl.Val.exp{+f0, +v0}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.exp{f0, v0}), k, n, y, o, m, e, fs, zs, wn, on, gy, go1, gm)
    case Fl.Val.nil{}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.nil{}), k, n, y, o, m, e, fs, zs, wn, on, gy, go1, gm)
    case Fl.Val.con{+a0, +b0}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.con{a0, b0}), k, n, y, o, m, e, fs, zs, wn, on, gy, go1, gm)

def test(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Maybe<&2, Bool>, +y: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs), +gy: Go(ps, h, all, t, y), +gm: Go(ps, h, all, t, m)) -> Rel(st, ps, wn, Fl.Step.test(v, y, m, e, fs), Fl.Step.test(v, C(y, t), C(m, t), e, zs)):
  match v:
    case None{}:
      Unit{}
    case Some{+b}:
      pick(st, ps, h, all, t, b, y, m, e, fs, zs, wn, on, gy, gm)

def rfl(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Fl.Val, +c: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs), +gc: Go(ps, h, all, t, c)) -> Rel(st, ps, wn, Fl.Step.rfl(v, Fl.State{c, e, fs}), Fl.Step.rfl(v, Fl.State{C(c, t), e, zs})):
  match v:
    case Fl.Val.lab{+k0}:
      Unit{}
    case Fl.Val.rfl{}:
      go(st, ps, h, all, t, c, e, fs, zs, wn, on, gc)
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q0, +a0, +b0}:
      Unit{}
    case Fl.Val.ctor{+k0, +v0}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k0}:
      Unit{}
    case Fl.Val.fun{+f0, +v0}:
      Unit{}
    case Fl.Val.exp{+f0, +v0}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+a0, +b0}:
      Unit{}

def found(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Vm(), +y: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs), +gy: Go(ps, h, all, t, y), +gm: Go(ps, h, all, t, m)) -> Rel(st, ps, wn, Fl.Step.found(v, y, m, e, fs), Fl.Step.found(v, C(y, t), C(m, t), e, zs)):
  match v:
    case None{}:
      go(st, ps, h, all, t, m, e, fs, zs, wn, on, gm)
    case Some{+a}:
      go(st, ps, h, all, t, y, Fl.Val.snoc(e, a), fs, zs, wn, on, gy)

def array(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Maybe<&2, Vm()>, +y: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs), +gy: Go(ps, h, all, t, y), +gm: Go(ps, h, all, t, m)) -> Rel(st, ps, wn, Fl.Step.array(v, y, m, e, fs), Fl.Step.array(v, C(y, t), C(m, t), e, zs)):
  match v:
    case None{}:
      Unit{}
    case Some{+a}:
      found(st, ps, h, all, t, a, y, m, e, fs, zs, wn, on, gy, gm)

def with(v: Vm(), +st: Bls(), +ps: Pts(), +wn: Nat, -f: Fl.Val -> Fl.Step, -g: Fl.Val -> Fl.Step, k: @+a: Fl.Val -> Rel(st, ps, wn, f(a), g(a))) -> Rel(st, ps, wn, Fl.Step.with(v, f), Fl.Step.with(v, g)):
  match v:
    case None{}:
      Unit{}
    case Some{+a}:
      k(a)

def with2(v: Vm(), w: Vm(), +st: Bls(), +ps: Pts(), +wn: Nat, -f: Fl.Val -> Fl.Val -> Fl.Step, -g: Fl.Val -> Fl.Val -> Fl.Step, k: @+a: Fl.Val -> @+b: Fl.Val -> Rel(st, ps, wn, f(a, b), g(a, b))) -> Rel(st, ps, wn, Fl.Step.with2(v, w, f), Fl.Step.with2(v, w, g)):
  match v w:
    case Some{+a} Some{+b}:
      k(a, b)
    case Some{+a} None{}:
      Unit{}
    case None{} Some{+b}:
      Unit{}
    case None{} None{}:
      Unit{}

def fine(z: Bool, +st: Bls(), +ps: Pts(), +wn: Nat, +s: Fl.State, +u: Fl.State, k: Rel(st, ps, wn, Fl.State.step.of(O(st, ps), s), Fl.State.step.of(N(st, ps), u))) -> Rel(st, ps, wn, Fl.State.step.if(z, O(st, ps), s), Fl.State.step.if(z, N(st, ps), u)):
  match z:
    case True{}:
      k
    case False{}:
      Unit{}

# To another block
# ----------------

def start(z: Bool, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +c: Fl.Code, +vs: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs), +gc: Go(ps, h, all, t, c)) -> Rel(st, ps, wn, Fl.Step.start(z, c, vs, fs), Fl.Step.start(z, C(c, t), vs, zs)):
  match z:
    case True{}:
      go(st, ps, h, all, t, c, vs, fs, zs, wn, on, gc)
    case False{}:
      Unit{}

def enter.plain(+st: Bls(), +ps: Pts(), +x: Fl.Block, +w: Fl.Way, +vs: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs), r: Eb.Plain(ps, x)) -> Rel(st, ps, wn, Fl.Step.enter(Some{x}, w, vs, fs), Fl.Step.enter(Some{x}, w, vs, zs)):
  (+f1, r1) = r
  (+w1, r2) = r1
  (+n, r3) = r2
  (+c, r4) = r3
  (+h, r5) = r4
  (+all, r6) = r5
  (gc, e) = r6
  %Equal.sym(Fl.Block, x, Fl.Block{f1, w1, n, c}, e) : Rel(st, ps, wn, Fl.Step.enter(Some{_}, w, vs, fs), Fl.Step.enter(Some{_}, w, vs, zs))
  %Sy.code.empty(c) : Rel(st, ps, wn, Fl.Step.enter(Some{Fl.Block{f1, w1, n, c}}, w, vs, fs), Fl.Step.enter(Some{Fl.Block{f1, w1, n, _}}, w, vs, zs))
  start(Fl.Way.is_eq(w1, w) && Nat.is_eq(n, Fl.Val.length(vs)), st, ps, h, all, Sy.E(), c, vs, fs, zs, wn, on, gc)

def enter.of(a: May(), +b: May(), +st: Bls(), +ps: Pts(), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs), r: F.Twins(ps, f, a, b)) -> Rel(st, ps, wn, Fl.Step.enter(a, w, vs, fs), Fl.Step.enter(b, w, vs, zs)):
  match a r:
    case None{} _:
      Unit{}
    case Some{+x} Tuple{+e, h}:
      %Equal.sym(May(), b, Some{x}, e) : Rel(st, ps, wn, Fl.Step.enter(Some{x}, w, vs, fs), Fl.Step.enter(_, w, vs, zs))
      enter.plain(st, ps, x, w, vs, fs, zs, wn, on, Eb.plain(x, ps, f, h))

def enter(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: On(st, ps, wn, fs, zs)) -> Rel(st, ps, wn, Fl.Step.enter(Fl.Block.find(O(st, ps), f), w, vs, fs), Fl.Step.enter(Fl.Block.find(N(st, ps), f), w, vs, zs)):
  enter.of(Fl.Block.find(O(st, ps), f), Fl.Block.find(N(st, ps), f), st, ps, f, w, vs, fs, zs, wn, on, Eb.twins(st, ps, good, f))

# The values of a frame before it waits
# -------------------------------------

def Has(m: Vm()) -> Data:
  Sigma<&2, &2, Fl.Val, +a => {m == Some{a} : Vm()}>

def at.some(v: Fl.Val, i: Nat, +o: Tr(Nat.is_lt(i, Fl.Val.length(v)))) -> Has(Fl.Val.at(v, i)):
  match v i:
    case Fl.Val.con{+a, +b} 0n:
      (a, {==})
    case Fl.Val.con{+a, +b} 1n+(+p):
      at.some(b, p, o)
    case Fl.Val.lab{+k0} 0n:
      K.ff(Has(Fl.Val.at(Fl.Val.lab{k0}, 0n)), o)
    case Fl.Val.lab{+k0} 1n+(+p):
      K.ff(Has(Fl.Val.at(Fl.Val.lab{k0}, 1n+p)), o)
    case Fl.Val.rfl{} 0n:
      K.ff(Has(Fl.Val.at(Fl.Val.rfl{}, 0n)), o)
    case Fl.Val.rfl{} 1n+(+p):
      K.ff(Has(Fl.Val.at(Fl.Val.rfl{}, 1n+p)), o)
    case Fl.Val.opq{} 0n:
      K.ff(Has(Fl.Val.at(Fl.Val.opq{}, 0n)), o)
    case Fl.Val.opq{} 1n+(+p):
      K.ff(Has(Fl.Val.at(Fl.Val.opq{}, 1n+p)), o)
    case Fl.Val.tup{+q0, +a0, +b0} 0n:
      K.ff(Has(Fl.Val.at(Fl.Val.tup{q0, a0, b0}, 0n)), o)
    case Fl.Val.tup{+q0, +a0, +b0} 1n+(+p):
      K.ff(Has(Fl.Val.at(Fl.Val.tup{q0, a0, b0}, 1n+p)), o)
    case Fl.Val.ctor{+k0, +v0} 0n:
      K.ff(Has(Fl.Val.at(Fl.Val.ctor{k0, v0}, 0n)), o)
    case Fl.Val.ctor{+k0, +v0} 1n+(+p):
      K.ff(Has(Fl.Val.at(Fl.Val.ctor{k0, v0}, 1n+p)), o)
    case Fl.Val.nat{+n0} 0n:
      K.ff(Has(Fl.Val.at(Fl.Val.nat{n0}, 0n)), o)
    case Fl.Val.nat{+n0} 1n+(+p):
      K.ff(Has(Fl.Val.at(Fl.Val.nat{n0}, 1n+p)), o)
    case Fl.Val.u32{+x0} 0n:
      K.ff(Has(Fl.Val.at(Fl.Val.u32{x0}, 0n)), o)
    case Fl.Val.u32{+x0} 1n+(+p):
      K.ff(Has(Fl.Val.at(Fl.Val.u32{x0}, 1n+p)), o)
    case Fl.Val.word{+n0, +w0} 0n:
      K.ff(Has(Fl.Val.at(Fl.Val.word{n0, w0}, 0n)), o)
    case Fl.Val.word{+n0, +w0} 1n+(+p):
      K.ff(Has(Fl.Val.at(Fl.Val.word{n0, w0}, 1n+p)), o)
    case Fl.Val.odd{+k0} 0n:
      K.ff(Has(Fl.Val.at(Fl.Val.odd{k0}, 0n)), o)
    case Fl.Val.odd{+k0} 1n+(+p):
      K.ff(Has(Fl.Val.at(Fl.Val.odd{k0}, 1n+p)), o)
    case Fl.Val.fun{+f0, +v0} 0n:
      K.ff(Has(Fl.Val.at(Fl.Val.fun{f0, v0}, 0n)), o)
    case Fl.Val.fun{+f0, +v0} 1n+(+p):
      K.ff(Has(Fl.Val.at(Fl.Val.fun{f0, v0}, 1n+p)), o)
    case Fl.Val.exp{+f0, +v0} 0n:
      K.ff(Has(Fl.Val.at(Fl.Val.exp{f0, v0}, 0n)), o)
    case Fl.Val.exp{+f0, +v0} 1n+(+p):
      K.ff(Has(Fl.Val.at(Fl.Val.exp{f0, v0}, 1n+p)), o)
    case Fl.Val.nil{} 0n:
      K.ff(Has(Fl.Val.at(Fl.Val.nil{}, 0n)), o)
    case Fl.Val.nil{} 1n+(+p):
      K.ff(Has(Fl.Val.at(Fl.Val.nil{}, 1n+p)), o)

# an early atom has a value that does not depend on the first one
def Alike(+x: Fl.Val, +y: Fl.Val, +vs: Fl.Val, +a: Fl.Atom) -> Data:
  Sigma<&2, &2, Fl.Val, +r => K.P2({Fl.Atom.val(Fl.Val.con{x, vs}, a) == Some{r} : Vm()}, {Fl.Atom.val(Fl.Val.con{y, vs}, a) == Some{r} : Vm()})>

def alike.of(-x: Fl.Val, -y: Fl.Val, +vs: Fl.Val, +p: Nat, h: Has(Fl.Val.at(vs, p))) -> Alike(x, y, vs, Fl.Atom.loc{1n+p}):
  (+r, +e) = h
  (r, (e, e))

def alike(a: Fl.Atom, +x: Fl.Val, +y: Fl.Val, +vs: Fl.Val, +e: Tr(H.Atom.is_early(a)), +b: Tr(H.Atom.is_below(a, 1n+Fl.Val.length(vs)))) -> Alike(x, y, vs, a):
  match a:
    case Fl.Atom.imm{+v}:
      (v, ({==}, {==}))
    case Fl.Atom.loc{0n}:
      K.ff(Alike(x, y, vs, Fl.Atom.loc{0n}), e)
    case Fl.Atom.loc{1n+(+p)}:
      alike.of(x, y, vs, p, at.some(vs, p, b))

def Alikes(+x: Fl.Val, +y: Fl.Val, +vs: Fl.Val, +as: E.Atoms()) -> Data:
  Sigma<&2, &2, Fl.Val, +r => K.P2({Fl.Atom.vals(Fl.Val.con{x, vs}, as) == Some{r} : Vm()}, {Fl.Atom.vals(Fl.Val.con{y, vs}, as) == Some{r} : Vm()})>

def vals.con(+a: Vm(), +b: Vm(), +r: Fl.Val, +q: Fl.Val, e: {a == Some{r} : Vm()}, d: {b == Some{q} : Vm()}) -> {Fl.Atom.vals.con(a, b) == Some{Fl.Val.con{r, q}} : Vm()}:
  %Equal.sym(Vm(), a, Some{r}, e) : {Fl.Atom.vals.con(_, b) == Some{Fl.Val.con{r, q}} : Vm()}
  %Equal.sym(Vm(), b, Some{q}, d) : {Fl.Atom.vals.con(Some{r}, _) == Some{Fl.Val.con{r, q}} : Vm()}
  {==}

def alikes.con(+x: Fl.Val, +y: Fl.Val, +vs: Fl.Val, +a: Fl.Atom, +as: E.Atoms(), h: Alike(x, y, vs, a), k: Alikes(x, y, vs, as)) -> Alikes(x, y, vs, Con{a, as}):
  (+r, r1) = h
  (e1, e2) = r1
  (+q, q1) = k
  (d1, d2) = q1
  (Fl.Val.con{r, q}, (vals.con(Fl.Atom.val(Fl.Val.con{x, vs}, a), Fl.Atom.vals(Fl.Val.con{x, vs}, as), r, q, e1, d1), vals.con(Fl.Atom.val(Fl.Val.con{y, vs}, a), Fl.Atom.vals(Fl.Val.con{y, vs}, as), r, q, e2, d2)))

def alikes(as: E.Atoms(), +x: Fl.Val, +y: Fl.Val, +vs: Fl.Val, +e: Tr(H.Atoms.are_early(as)), +b: Tr(H.Atoms.are_below(as, 1n+Fl.Val.length(vs)))) -> Alikes(x, y, vs, as):
  match as:
    case Nil{}:
      (Fl.Val.nil{}, ({==}, {==}))
    case Con{+a, +rest}:
      +n = {1n+Fl.Val.length(vs) : Nat}
      alikes.con(x, y, vs, a, rest, alike(a, x, y, vs, K.and.l(H.Atom.is_early(a), H.Atoms.are_early(rest), e), K.and.l(H.Atom.is_below(a, n), H.Atoms.are_below(rest, n), b)),
        alikes(rest, x, y, vs, K.and.r(H.Atom.is_early(a), H.Atoms.are_early(rest), e), K.and.r(H.Atom.is_below(a, n), H.Atoms.are_below(rest, n), b)))
