# frames in time: one step
# ========================
#
# A step of p and one of the hoisted program, from states that are at the same place. The hoisted program needs two steps for
# a push of a frame that does something, and p two when such a frame gets its value.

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

def P(st: Bls(), ps: Pts()) -> Fs.Prog:
  Fs.Prog{st, ps}

def O(+st: Bls(), +ps: Pts()) -> Bls():
  H.Old(Fs.Prog{st, ps})

def N(+st: Bls(), +ps: Pts()) -> Bls():
  H.New(Fs.Prog{st, ps})

def X(+st: Bls(), +ps: Pts(), fs: Frs()) -> Frs():
  H.Frames.hoist(Fs.Prog{st, ps}, fs)

def W(+st: Bls(), +ps: Pts(), fs: Frs()) -> Nat:
  H.Frames.more(Fs.Prog{st, ps}, fs)

def C(c: Fl.Code, +t: Gb.Hoists()) -> Fl.Code:
  Gb.Code.hoist(c, t)

# States at the same place
# ------------------------

# c is a code of the home h
def Go(ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), c: Fl.Code) -> Data:
  K.P2(E.Where(ps, h, all, t), Tr(H.Code.is_framed(c, h, all)))

def Same(+st: Bls(), +ps: Pts(), s: Fl.State, +u: Fl.State) -> Data:
  match s:
    case Fl.State{+c, +e, +fs}:
      Sigma<&2, &2, Nt.Home, +h => Sigma<&2, &2, Bls(), +all => Sigma<&2, &2, Gb.Hoists(), +t => K.P2(Go(ps, h, all, t, c), {Fl.State{C(c, t), e, X(st, ps, fs)} == u : Fl.State})>>>

# u is where p is after one step more from s. w: how many frames more there were before
def Late(+st: Bls(), +ps: Pts(), +w: Nat, +s: Fl.State, +u: Fl.State) -> Data:
  Sigma<&2, &2, Fl.State, +s2 => K.P2({Fl.State.step(O(st, ps), s) == Fl.Step.next{s2} : Fl.Step}, K.P2({1n+W(st, ps, H.State.frames(s2)) == w : Nat}, Same(st, ps, s2, u)))>

# a and b: what a step of p and one of the hoisted program give
def Rel(+st: Bls(), +ps: Pts(), +w: Nat, a: Fl.Step, b: Fl.Step) -> Data:
  match a b:
    case Fl.Step.next{+s} Fl.Step.next{+u}:
      Either<&2, &2, K.P2({W(st, ps, H.State.frames(s)) == w : Nat}, Same(st, ps, s, u)), Late(st, ps, w, s, u)>
    case Fl.Step.done{v} Fl.Step.done{u}:
      K.P2({v == u : Fl.Val}, {w == 0n : Nat})
    case Fl.Step.stuck{} Fl.Step.stuck{}:
      Unit
    case Fl.Step.wrong{} Fl.Step.wrong{}:
      Unit
    case _ _:
      Empty

# the same for two steps of the hoisted program, after which it has one frame more
def Twice(+st: Bls(), +ps: Pts(), +w: Nat, a: Fl.Step, b: Fl.Step) -> Data:
  match a b:
    case Fl.Step.next{+s} Fl.Step.next{+u}:
      K.P2({W(st, ps, H.State.frames(s)) == 1n+w : Nat}, Same(st, ps, s, u))
    case Fl.Step.wrong{} Fl.Step.wrong{}:
      Unit
    case _ _:
      Empty

def SR(+st: Bls(), +ps: Pts(), +fs: Frs(), a: Fl.Step, b: Fl.Step) -> Data:
  Rel(st, ps, W(st, ps, fs), a, b)

# Within a block
# --------------

def go(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +c: Fl.Code, +e: Fl.Val, +fs: Frs(), +gc: Go(ps, h, all, t, c)) -> SR(st, ps, fs, Fl.Step.next{Fl.State{c, e, fs}}, Fl.Step.next{Fl.State{C(c, t), e, X(st, ps, fs)}}):
  Inl{({==}, (h, (all, (t, (gc, {==})))))}

def ifs(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), z: Bool, +c: Fl.Code, +e: Fl.Val, +fs: Frs(), +gc: Go(ps, h, all, t, c)) -> SR(st, ps, fs, Fl.Step.if(z, Fl.State{c, e, fs}), Fl.Step.if(z, Fl.State{C(c, t), e, X(st, ps, fs)})):
  match z:
    case True{}:
      go(st, ps, h, all, t, c, e, fs, gc)
    case False{}:
      Unit{}

def open(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Fl.Val, +c: Fl.Code, +e: Fl.Val, +fs: Frs(), +gc: Go(ps, h, all, t, c)) -> SR(st, ps, fs, Fl.Step.open(v, c, e, fs), Fl.Step.open(v, C(c, t), e, X(st, ps, fs))):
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
      go(st, ps, h, all, t, c, Fl.Val.snoc(Fl.Val.snoc(e, a0), b0), fs, gc)

def split(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), tw: Maybe<&2, Fl.Two>, +q: Bool, +c: Fl.Code, +e: Fl.Val, +fs: Frs(), +gc: Go(ps, h, all, t, c)) -> SR(st, ps, fs, Fl.Step.split(q, tw, c, e, fs), Fl.Step.split(q, tw, C(c, t), e, X(st, ps, fs))):
  match tw:
    case None{}:
      Unit{}
    case Some{Fl.Two{+q1, +a, +b}}:
      ifs(st, ps, h, all, t, Nt.Bool.is_eq(q, Cd.Quan.is_dead(q1)), c, Fl.Val.snoc(Fl.Val.snoc(e, a), b), fs, gc)

def unpair(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), tw: Maybe<&2, Fl.Two>, +c: Fl.Code, +e: Fl.Val, +fs: Frs(), +gc: Go(ps, h, all, t, c)) -> SR(st, ps, fs, Fl.Step.unpair(tw, c, e, fs), Fl.Step.unpair(tw, C(c, t), e, X(st, ps, fs))):
  match tw:
    case None{}:
      Unit{}
    case Some{Fl.Two{+q1, +a, +b}}:
      go(st, ps, h, all, t, c, Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(e, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), a), b), fs, gc)

def pick(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), z: Bool, +y: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Frs(), +gy: Go(ps, h, all, t, y), +gm: Go(ps, h, all, t, m)) -> SR(st, ps, fs, Fl.Step.pick(z, y, m, e, fs), Fl.Step.pick(z, C(y, t), C(m, t), e, X(st, ps, fs))):
  match z:
    case True{}:
      go(st, ps, h, all, t, y, e, fs, gy)
    case False{}:
      go(st, ps, h, all, t, m, e, fs, gm)

def mat(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Fl.Val, +k: List<&2, Word(8n)>, +y: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Frs(), +gy: Go(ps, h, all, t, y), +gm: Go(ps, h, all, t, m)) -> SR(st, ps, fs, Fl.Step.mat(v, k, y, m, e, fs), Fl.Step.mat(v, k, C(y, t), C(m, t), e, X(st, ps, fs))):
  match v:
    case Fl.Val.lab{+k0}:
      pick(st, ps, h, all, t, Sd.Name.is_eq(k0, k), y, m, e, fs, gy, gm)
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

def bind(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Vm(), +c: Fl.Code, +e: Fl.Val, +fs: Frs(), +gc: Go(ps, h, all, t, c)) -> SR(st, ps, fs, Fl.Step.bind(v, c, e, fs), Fl.Step.bind(v, C(c, t), e, X(st, ps, fs))):
  match v:
    case None{}:
      Unit{}
    case Some{+a}:
      go(st, ps, h, all, t, c, Fl.Val.snoc(e, a), fs, gc)

def more(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Fl.Val, +y: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Frs(), +gy: Go(ps, h, all, t, y), +gm: Go(ps, h, all, t, m)) -> SR(st, ps, fs, Fl.Step.more(v, y, m, e, fs), Fl.Step.more(v, C(y, t), C(m, t), e, X(st, ps, fs))):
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
      go(st, ps, h, all, t, m, e, fs, gm)
    case Fl.Val.con{+a0, +b0}:
      go(st, ps, h, all, t, y, e, fs, gy)

def arm.hit(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), z: Bool, +vs: Fl.Val, +y: Fl.Code, +o: Fl.Code, +e: Fl.Val, +fs: Frs(), +gy: Go(ps, h, all, t, y), +go1: Go(ps, h, all, t, o)) -> SR(st, ps, fs, Fl.Step.arm.hit(z, vs, y, o, e, fs), Fl.Step.arm.hit(z, vs, C(y, t), C(o, t), e, X(st, ps, fs))):
  match z:
    case True{}:
      go(st, ps, h, all, t, y, Fl.Val.append(e, vs), fs, gy)
    case False{}:
      go(st, ps, h, all, t, o, e, fs, go1)

def arm.if(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), z: Bool, +n: Nat, +vs: Fl.Val, +y: Fl.Code, +o: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Frs(), +gy: Go(ps, h, all, t, y), +go1: Go(ps, h, all, t, o), +gm: Go(ps, h, all, t, m)) -> SR(st, ps, fs, Fl.Step.arm.if(z, n, vs, y, o, m, e, fs), Fl.Step.arm.if(z, n, vs, C(y, t), C(o, t), C(m, t), e, X(st, ps, fs))):
  match z:
    case True{}:
      arm.hit(st, ps, h, all, t, Nat.is_eq(n, Fl.Val.length(vs)), vs, y, o, e, fs, gy, go1)
    case False{}:
      go(st, ps, h, all, t, m, e, fs, gm)

def arm.of(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Maybe<&2, Fl.View>, +k: List<&2, Word(8n)>, +n: Nat, +y: Fl.Code, +o: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Frs(), +gy: Go(ps, h, all, t, y), +go1: Go(ps, h, all, t, o), +gm: Go(ps, h, all, t, m)) -> SR(st, ps, fs, Fl.Step.arm.of(v, k, n, y, o, m, e, fs), Fl.Step.arm.of(v, k, n, C(y, t), C(o, t), C(m, t), e, X(st, ps, fs))):
  match v:
    case None{}:
      Unit{}
    case Some{Fl.View{+j, +vs}}:
      arm.if(st, ps, h, all, t, Sd.Name.is_eq(j, k), n, vs, y, o, m, e, fs, gy, go1, gm)

def arm(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Fl.Val, +k: List<&2, Word(8n)>, +n: Nat, +y: Fl.Code, +o: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Frs(), +gy: Go(ps, h, all, t, y), +go1: Go(ps, h, all, t, o), +gm: Go(ps, h, all, t, m)) -> SR(st, ps, fs, Fl.Step.arm(v, k, n, y, o, m, e, fs), Fl.Step.arm(v, k, n, C(y, t), C(o, t), C(m, t), e, X(st, ps, fs))):
  match v:
    case Fl.Val.lab{+k0}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.lab{k0}), k, n, y, o, m, e, fs, gy, go1, gm)
    case Fl.Val.rfl{}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.rfl{}), k, n, y, o, m, e, fs, gy, go1, gm)
    case Fl.Val.opq{}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.opq{}), k, n, y, o, m, e, fs, gy, go1, gm)
    case Fl.Val.tup{+q0, +a0, +b0}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.tup{q0, a0, b0}), k, n, y, o, m, e, fs, gy, go1, gm)
    case Fl.Val.ctor{+k0, +v0}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.ctor{k0, v0}), k, n, y, o, m, e, fs, gy, go1, gm)
    case Fl.Val.nat{+n0}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.nat{n0}), k, n, y, o, m, e, fs, gy, go1, gm)
    case Fl.Val.u32{+x0}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.u32{x0}), k, n, y, o, m, e, fs, gy, go1, gm)
    case Fl.Val.word{+n0, +w0}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.word{n0, w0}), k, n, y, o, m, e, fs, gy, go1, gm)
    case Fl.Val.odd{+k0}:
      pick(st, ps, h, all, t, Sd.Name.is_eq(k0, k), o, m, e, fs, go1, gm)
    case Fl.Val.fun{+f0, +v0}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.fun{f0, v0}), k, n, y, o, m, e, fs, gy, go1, gm)
    case Fl.Val.exp{+f0, +v0}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.exp{f0, v0}), k, n, y, o, m, e, fs, gy, go1, gm)
    case Fl.Val.nil{}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.nil{}), k, n, y, o, m, e, fs, gy, go1, gm)
    case Fl.Val.con{+a0, +b0}:
      arm.of(st, ps, h, all, t, Fl.Val.view(Fl.Val.con{a0, b0}), k, n, y, o, m, e, fs, gy, go1, gm)

def test(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Maybe<&2, Bool>, +y: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Frs(), +gy: Go(ps, h, all, t, y), +gm: Go(ps, h, all, t, m)) -> SR(st, ps, fs, Fl.Step.test(v, y, m, e, fs), Fl.Step.test(v, C(y, t), C(m, t), e, X(st, ps, fs))):
  match v:
    case None{}:
      Unit{}
    case Some{+b}:
      pick(st, ps, h, all, t, b, y, m, e, fs, gy, gm)

def rfl(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Fl.Val, +c: Fl.Code, +e: Fl.Val, +fs: Frs(), +gc: Go(ps, h, all, t, c)) -> SR(st, ps, fs, Fl.Step.rfl(v, Fl.State{c, e, fs}), Fl.Step.rfl(v, Fl.State{C(c, t), e, X(st, ps, fs)})):
  match v:
    case Fl.Val.lab{+k0}:
      Unit{}
    case Fl.Val.rfl{}:
      go(st, ps, h, all, t, c, e, fs, gc)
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

def found(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Vm(), +y: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Frs(), +gy: Go(ps, h, all, t, y), +gm: Go(ps, h, all, t, m)) -> SR(st, ps, fs, Fl.Step.found(v, y, m, e, fs), Fl.Step.found(v, C(y, t), C(m, t), e, X(st, ps, fs))):
  match v:
    case None{}:
      go(st, ps, h, all, t, m, e, fs, gm)
    case Some{+a}:
      go(st, ps, h, all, t, y, Fl.Val.snoc(e, a), fs, gy)

def array(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), v: Maybe<&2, Vm()>, +y: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Frs(), +gy: Go(ps, h, all, t, y), +gm: Go(ps, h, all, t, m)) -> SR(st, ps, fs, Fl.Step.array(v, y, m, e, fs), Fl.Step.array(v, C(y, t), C(m, t), e, X(st, ps, fs))):
  match v:
    case None{}:
      Unit{}
    case Some{+a}:
      found(st, ps, h, all, t, a, y, m, e, fs, gy, gm)

def with(v: Vm(), +st: Bls(), +ps: Pts(), +fs: Frs(), -f: Fl.Val -> Fl.Step, -g: Fl.Val -> Fl.Step, k: @+a: Fl.Val -> SR(st, ps, fs, f(a), g(a))) -> SR(st, ps, fs, Fl.Step.with(v, f), Fl.Step.with(v, g)):
  match v:
    case None{}:
      Unit{}
    case Some{+a}:
      k(a)

def with2(v: Vm(), w: Vm(), +st: Bls(), +ps: Pts(), +fs: Frs(), -f: Fl.Val -> Fl.Val -> Fl.Step, -g: Fl.Val -> Fl.Val -> Fl.Step, k: @+a: Fl.Val -> @+b: Fl.Val -> SR(st, ps, fs, f(a, b), g(a, b))) -> SR(st, ps, fs, Fl.Step.with2(v, w, f), Fl.Step.with2(v, w, g)):
  match v w:
    case Some{+a} Some{+b}:
      k(a, b)
    case Some{+a} None{}:
      Unit{}
    case None{} Some{+b}:
      Unit{}
    case None{} None{}:
      Unit{}

def fine(z: Bool, +st: Bls(), +ps: Pts(), +fs: Frs(), +s: Fl.State, +u: Fl.State, k: SR(st, ps, fs, Fl.State.step.of(O(st, ps), s), Fl.State.step.of(N(st, ps), u))) -> SR(st, ps, fs, Fl.State.step.if(z, O(st, ps), s), Fl.State.step.if(z, N(st, ps), u)):
  match z:
    case True{}:
      k
    case False{}:
      Unit{}

# To another block
# ----------------

def Good(+st: Bls(), +ps: Pts()) -> Data:
  K.P2(Tr(Fs.Prog.is_ok(Fs.Prog{st, ps})), Tr(H.Prog.is_framed(Fs.Prog{st, ps})))

def named(+st: Bls(), +ps: Pts(), good: Good(st, ps)) -> Tr(Fs.Parts.are_named(ps)):
  Jb.ok.parts(st, ps, O(st, ps), K.p2.fst(Tr(Fs.Prog.is_ok(Fs.Prog{st, ps})), Tr(H.Prog.is_framed(Fs.Prog{st, ps})), good))

def entered(+st: Bls(), +ps: Pts(), good: Good(st, ps), +f: Nt.Fn) -> E.Entered(ps, f, Fl.Block.find(O(st, ps), f), Fl.Block.find(N(st, ps), f)):
  (a, b) = good
  E.entered(st, ps, a, b, f)

def start(z: Bool, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +c: Fl.Code, +vs: Fl.Val, +fs: Frs(), +gc: Go(ps, h, all, t, c)) -> SR(st, ps, fs, Fl.Step.start(z, c, vs, fs), Fl.Step.start(z, C(c, t), vs, X(st, ps, fs))):
  match z:
    case True{}:
      go(st, ps, h, all, t, c, vs, fs, gc)
    case False{}:
      Unit{}

# a way that is not that of a frame
def Way.other(w: Fl.Way) -> Bool:
  match w:
    case Fl.Way.frame{}:
      False{}
    case Fl.Way.run{}:
      True{}
    case Fl.Way.fun{_}:
      True{}
    case Fl.Way.exp{}:
      True{}

def enter.still(+st: Bls(), +ps: Pts(), +f: Nt.Fn, +a: Fl.Block, +b: Fl.Block, +w: Fl.Way, +vs: Fl.Val, +fs: Frs(), r: E.Still(ps, f, a, b)) -> SR(st, ps, fs, Fl.Step.enter(Some{a}, w, vs, fs), Fl.Step.enter(Some{b}, w, vs, X(st, ps, fs))):
  (+f1, r1) = r
  (+w1, r2) = r1
  (+n, r3) = r2
  (+c, r4) = r3
  (+h, r5) = r4
  (+all, r6) = r5
  (+t, r7) = r6
  (gc, r8) = r7
  (_, r9) = r8
  (ea, eb) = r9
  %Equal.sym(Fl.Block, a, Fl.Block{f1, w1, n, c}, ea) : SR(st, ps, fs, Fl.Step.enter(Some{_}, w, vs, fs), Fl.Step.enter(Some{b}, w, vs, X(st, ps, fs)))
  %Equal.sym(Fl.Block, b, Fl.Block{f1, w1, n, C(c, t)}, eb) : SR(st, ps, fs, Fl.Step.enter(Some{Fl.Block{f1, w1, n, c}}, w, vs, fs), Fl.Step.enter(Some{_}, w, vs, X(st, ps, fs)))
  start(Fl.Way.is_eq(w1, w) && Nat.is_eq(n, Fl.Val.length(vs)), st, ps, h, all, t, c, vs, fs, gc)

def wrong.way(w: Fl.Way, +n: Nat, +vs: Fl.Val, +c: Fl.Code, +fs: Frs(), +f: Nt.Fn, o: Tr(Way.other(w))) -> {Fl.Step.enter(Some{Fl.Block{f, Fl.Way.frame{}, n, c}}, w, vs, fs) == Fl.Step.wrong{} : Fl.Step}:
  match w:
    case Fl.Way.frame{}:
      K.ff({Fl.Step.enter(Some{Fl.Block{f, Fl.Way.frame{}, n, c}}, Fl.Way.frame{}, vs, fs) == Fl.Step.wrong{} : Fl.Step}, o)
    case Fl.Way.run{}:
      {==}
    case Fl.Way.fun{_}:
      {==}
    case Fl.Way.exp{}:
      {==}

def enter.early(+st: Bls(), +ps: Pts(), +f: Nt.Fn, +a: Fl.Block, +b: Fl.Block, +w: Fl.Way, +vs: Fl.Val, +fs: Frs(), +o: Tr(Way.other(w)), r: E.Early(ps, f, a, b)) -> SR(st, ps, fs, Fl.Step.enter(Some{a}, w, vs, fs), Fl.Step.enter(Some{b}, w, vs, X(st, ps, fs))):
  (+g, r1) = r
  (+as, r2) = r1
  (+n, r3) = r2
  (+c, r4) = r3
  (+h, r5) = r4
  (+all, r6) = r5
  (+t, r7) = r6
  (_, r8) = r7
  (_, r9) = r8
  (_, r10) = r9
  (ea, eb) = r10
  %Equal.sym(Fl.Block, a, Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}}, ea) : SR(st, ps, fs, Fl.Step.enter(Some{_}, w, vs, fs), Fl.Step.enter(Some{b}, w, vs, X(st, ps, fs)))
  %Equal.sym(Fl.Block, b, Fl.Block{f, Fl.Way.frame{}, n, C(c, t)}, eb) : SR(st, ps, fs, Fl.Step.enter(Some{Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}}}, w, vs, fs), Fl.Step.enter(Some{_}, w, vs, X(st, ps, fs)))
  %Equal.sym(Fl.Step, Fl.Step.enter(Some{Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}}}, w, vs, fs), Fl.Step.wrong{}, wrong.way(w, n, vs, Fl.Code.push{g, as, c}, fs, f, o)) : SR(st, ps, fs, _, Fl.Step.enter(Some{Fl.Block{f, Fl.Way.frame{}, n, C(c, t)}}, w, vs, X(st, ps, fs)))
  %Equal.sym(Fl.Step, Fl.Step.enter(Some{Fl.Block{f, Fl.Way.frame{}, n, C(c, t)}}, w, vs, X(st, ps, fs)), Fl.Step.wrong{}, wrong.way(w, n, vs, C(c, t), X(st, ps, fs), f, o)) : SR(st, ps, fs, Fl.Step.wrong{}, _)
  Unit{}

def enter.of(a: May(), b: May(), +st: Bls(), +ps: Pts(), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Frs(), +o: Tr(Way.other(w)), r: E.Entered(ps, f, a, b)) -> SR(st, ps, fs, Fl.Step.enter(a, w, vs, fs), Fl.Step.enter(b, w, vs, X(st, ps, fs))):
  match a b r:
    case None{} None{} _:
      Unit{}
    case Some{+x} Some{+y} Inl{z}:
      enter.still(st, ps, f, x, y, w, vs, fs, z)
    case Some{+x} Some{+y} Inr{z}:
      enter.early(st, ps, f, x, y, w, vs, fs, o, z)
    case None{} Some{+y} z:
      Empty.absurd(SR(st, ps, fs, Fl.Step.enter(None{}, w, vs, fs), Fl.Step.enter(Some{y}, w, vs, X(st, ps, fs))), z)
    case Some{+x} None{} z:
      Empty.absurd(SR(st, ps, fs, Fl.Step.enter(Some{x}, w, vs, fs), Fl.Step.enter(None{}, w, vs, X(st, ps, fs))), z)

def enter(+st: Bls(), +ps: Pts(), +good: Good(st, ps), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Frs(), +o: Tr(Way.other(w))) -> SR(st, ps, fs, Fl.Step.enter(Fl.Block.find(O(st, ps), f), w, vs, fs), Fl.Step.enter(Fl.Block.find(N(st, ps), f), w, vs, X(st, ps, fs))):
  enter.of(Fl.Block.find(O(st, ps), f), Fl.Block.find(N(st, ps), f), st, ps, f, w, vs, fs, o, entered(st, ps, good, f))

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

def alike(a: Fl.Atom, +x: Fl.Val, +y: Fl.Val, +vs: Fl.Val, +e: Tr(Gb.Atom.is_early(a)), +b: Tr(H.Atom.is_below(a, 1n+Fl.Val.length(vs)))) -> Alike(x, y, vs, a):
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

def alikes(as: E.Atoms(), +x: Fl.Val, +y: Fl.Val, +vs: Fl.Val, +e: Tr(Gb.Atoms.are_early(as)), +b: Tr(H.Atoms.are_below(as, 1n+Fl.Val.length(vs)))) -> Alikes(x, y, vs, as):
  match as:
    case Nil{}:
      (Fl.Val.nil{}, ({==}, {==}))
    case Con{+a, +rest}:
      +n = {1n+Fl.Val.length(vs) : Nat}
      alikes.con(x, y, vs, a, rest, alike(a, x, y, vs, K.and.l(Gb.Atom.is_early(a), Gb.Atoms.are_early(rest), e), K.and.l(H.Atom.is_below(a, n), H.Atoms.are_below(rest, n), b)),
        alikes(rest, x, y, vs, K.and.r(Gb.Atom.is_early(a), Gb.Atoms.are_early(rest), e), K.and.r(H.Atom.is_below(a, n), H.Atoms.are_below(rest, n), b)))
