# A call that runs ahead is never wrong
# =====================================
#
# r: the call b with the values that the program has when it comes there. The program is not wrong from r on, so
# b is not wrong either while the frames of r wait for it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Select/proofs/lanes_calls.bend as C
import ../../../../Compiler/Select/proofs/lanes_frames.bend as Fr
import ../../../../Compiler/Select/proofs/lanes_fork.bend as Lf

def Beside.frame(b: Nc.Beside) -> Fl.Frame:
  match b:
    case Nc.Beside{_, _, _, g, _, _}:
      g

def Beside.rest(b: Nc.Beside, fs: Fr.Fs()) -> Fr.Fs():
  match b:
    case Nc.Beside{_, _, _, _, _, js}:
      List.append(&2, Fl.Frame, js, fs)

# Beside.is_safe of Pair/role.bend
def Safe(+bs: C.Bls(), +b: Nc.Beside, +f: Fl.Frame, +fs: Fr.Fs()) -> Type:
  @+n: Nat -> {Fl.State.run(n, bs, Nc.Beside.start(b, Nc.Beside.values(b), Con{f, fs})) == Fl.Step.wrong{} : Fl.Step} -> Empty

# the program is never wrong from r on
def Fine(+bs: C.Bls(), +r: Nc.Beside, +fs: Fr.Fs()) -> Type:
  @+n: Nat -> {Fl.State.run(n, bs, Lf.Beside.start_of(r, fs)) == Fl.Step.wrong{} : Fl.Step} -> Empty

def call.safe(+bs: C.Bls(), b: Nc.Beside, r: Nc.Beside, +fs: Fr.Fs(), +q: Cc.Free(b), l: Nc.Beside.is_like(b, r), h: Fine(bs, r, fs)) ->
  Safe(bs, b, Beside.frame(r), Beside.rest(r, fs)):
  match b r:
    case Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +gs, +js} Nc.Beside{+d, +u, +hs2, Fl.Frame{+k, +ws}, +gs2, +js2}:
      (+cd, (_, (_, (_, (s, _))))) = l
      +n => w => h(n, (%cd : {Fl.State.run(n, bs, Fl.Step.next{Fl.State{_, u, Con{Fl.Frame{k, ws}, List.append(&2, Fl.Frame, js2, fs)}}}) == Fl.Step.wrong{} : Fl.Step};
        Lf.call.wrong(n, bs, c, e, u, hs, Fl.Frame{k, ws}, List.append(&2, Fl.Frame, js2, fs), q, A.same.of(hs, e, u, s), w)))
