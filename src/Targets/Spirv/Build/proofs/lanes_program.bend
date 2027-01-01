import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/bittree.bend as Bt
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/contracts.bend as Ic
import ../impl.bend as Bui
import ../../Link/impl.bend as Lk
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/turn.bend as Tu
import ./lanes_bodies.bend as Lb
import ./lanes_homes.bend as Lh
import ./lanes_words.bend as Lw

# The program that all lanes run
# ==============================
#
# The buffer 3 has the linked words of the program, and no dispatch writes it. So this is a clause of the state (N.Loaded of ./lanes_now.bend). The blocks st and ps are those that Select got: ps has each home by itself,
# since the flags of the headers and the new versions of blocks come from the blocks of one home (Obj.of.blocks of ../group.bend).

def Blocks() -> Data:
  List<&2, Fl.Block>

# the functions of each home, with the new versions
def Parts.both(ps: List<&2, Fs.Part>) -> List<&2, Nt.Part>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Fs.Part{h, +bs}, rest}:
      Con{Nt.Part{h, Lh.Funs.both(bs)}, Parts.both(rest)}

# what the linker gets, before marks
def Source(+y: Rt.Layout, +st: Blocks(), +ps: List<&2, Fs.Part>) -> Rp.Source:
  Rp.Source{Rl.Runtime.funs(y), Sl.Blocks.sel(st), Parts.both(ps)}

# the homes with their tables; the runtime and the start have none
def Homes(ps: List<&2, Fs.Part>, +y: Rt.Layout, +st: Blocks()) -> List<&2, Lb.Home>:
  match ps:
    case Nil{}:
      [Lb.Home{Nt.Home.rt{}, Bui.Funs.bodies(Rl.Runtime.funs(y), Bui.Funs.bodies(Sl.Blocks.sel(st), Nil{})), Bt.BitTree.none{}, Bt.BitTree.none{}}]
    case Con{Fs.Part{+h, +bs}, rest}:
      Con{Lh.Home.of(h, bs), Homes(rest, y, st)}

# The marks of the program: the flags of its headers
def Marks(+y: Rt.Layout, +st: Blocks(), +ps: List<&2, Fs.Part>) -> Lw.Marks():
  Lb.Homes.marks(Homes(ps, y, st))

# The function Turn.out of the linker is no function of the program. It calls the program, and it says the status of the result to the host
def Turn.in(+n: Re.Nums, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, at => Gc.And(Re.Place.at(n, Lk.Fn.turn(), at), Bl.Block(Tu.Out.xs(Lk.Turn.out()), n, v, U32.add(at, 1), U32.add(U32.add(at, 1), 76))))

# The first mark says only that the program has marks: then a jump of a def to a def has its own (Marks.on of ../../Link/proofs/rel.bend). Which function it names is not looked at: each body puts its own in front.
# v has the program of q: blocks: all its blocks; n: the places and labels, with its marks ms; top: the words of a frame, two: of both frames of a depth
def Loaded(q: Ss.Fix, +blocks: Blocks(), +n: Re.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +v: Mm.Buffers) -> Data:
  match q:
    case Ss.Fix{+x, +lim, +max, +st, +ps}:
      Gc.And(Gc.And({x == y : Rt.Layout}, {blocks == Ss.Fix.bs(Ss.Fix{x, lim, max, st, ps}) : Blocks()}), Gc.And(Gc.And({ms == Marks(y, st, ps) : Lw.Marks()}, {n == Lw.Marked(n, ms) : Re.Nums}),
        Gc.And(Gc.And({two == Nat.double(top) : Nat}, Turn.in(n, v)), Hp.Ex(List<&2, Nat>, ds => Ic.ProgEnv(Source(y, st, ps), ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), Con{Re.Mark.at{Nt.Fn.rt{0n}}, ms}, v)))))
