# A real stop
# ===========
#
# What collect of lanes_halt_trees.bend asks for holds in this state, with the layout of the tuning: the first lane stops at a call with a pair that is a shown cell and with two frames,
# one in the nursery and one in the old space, and it watches both.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sel
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_real.bend as Rr
import ../../../../Compiler/Runtime/proofs/lane_whole.bend as W
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/gc_layout.bend as Gl
import ../../../../Compiler/Runtime/proofs/gc_num.bend as Nm
import ../../tuning.bend as Tu
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_halt_places.bend as P
import ./lanes_halt_trees.bend as T

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Y() -> Rt.Layout:
  Tu.layout()

def F(u: Nat) -> Nt.Fn:
  Nt.Fn.rt{u}

# the frame in the nursery, and the one in the old space
def Young() -> Fl.Frame:
  Fl.Frame{F(7n), Fl.Val.nil{}}

def Aged() -> Fl.Frame:
  Fl.Frame{F(8n), Fl.Val.nil{}}

def Two() -> Fl.Val:
  Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.nat{1n}, Fl.Val.nat{2n}}

def Call() -> Ss.Call:
  Ss.Call.eval{Two(), [Young(), Aged()]}

def Noted() -> List<&2, S.Noted>:
  [S.Noted{Aged(), Nil{}}, S.Noted{Young(), [Aged()]}]

def To(a: Nat) -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, False{}}

def To.pair() -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, True{}, 40n, False{}}

def put(a: Nat, w: Nt.Wd, m: Words()) -> Words():
  Nt.Wds.set(m, a, w)

def Mem() -> Words():
  put(Nt.Flat.at(), Rr.Flat(), put(2n, Nt.Wd.hdr{2n, Nt.Fn.rt{Sel.Rt.done()}}, put(3n, Nt.Wd.none{}, put(40n, Nt.Wd.nat{1n}, put(41n, Nt.Wd.nat{2n},
    put(64n, Nt.Wd.num{2n}, put(65n, To(1024n), put(66n, To(1026n), put(1023n, Nt.Wd.num{0n},
      put(1024n, Nt.Wd.hdr{2n, F(8n)}, put(1025n, To(Rt.Bottom.frame()), put(1026n, Nt.Wd.hdr{2n, F(7n)}, put(1027n, To(1024n), Nil{})))))))))))))

def Shown() -> Spots():
  [Gc.Spot{40n, 2n}]

def New() -> Spots():
  [Gc.Spot{1026n, 2n}]

def Old() -> Spots():
  [Gc.Spot{1024n, 2n}]

def Lay() -> S.Lay:
  S.Lay{New(), Old()}

def Hands() -> Gc.Regs:
  Gc.Regs{1028n, 1026n, Nt.Wd.adr{1024n}, Nt.Wd.adr{0n}, 1088n, 0n, Rr.End(Y()), Nt.Wd.num{0n}}

def Regs() -> Words():
  +n = {Nt.Wd.num{0n} : Nt.Wd}
  [n, n, n, n, Nt.Wd.adr{1026n}, Nt.Wd.adr{1024n}, Nt.Wd.num{62n}, n, n, Nt.Wd.adr{1026n}, n, Nt.Wd.adr{1024n}, Nt.Wd.adr{1088n}]

def places() -> N.Halted.places(Y(), Shown(), New(), Old(), 1026n, 1026n, 1024n, 1024n, 1088n, 62n, Hands()):
  (({==}, ({==}, {==})), ((1028n, (1088n, (Inl{({==}, ({==}, {==}))}, ((({==}, ({==}, {==})), (({==}, ({==}, {==})), (Inr{{==}}, Unit{}))), (({==}, ({==}, ({==}, {==}))), {==}))))),
    (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), ((Unit{}, (({==}, {==}), Unit{})), (Inr{{==}}, Unit{})))))

def named() -> P.Named(Regs(), 1026n, 1026n, 1024n, 1024n, 1088n, 62n):
  (({==}, ({==}, {==})), ({==}, ({==}, {==})))

def engine() -> T.Engine(Y(), Mem(), Hands(), Rr.Eng(Y()), Nil{}):
  ({==}, (({==}, {==}), ({==}, Rr.arrays(34n, {==}))))

def aged() -> S.Holds.at(Re.Frames.tree([Aged()]), Mem(), New(), Old(), Shown(), Gc.At.word{To(1024n)}):
  ({==}, ({==}, ({==}, ({==}, Inr{Inl{(Inl{({==}, {==})}, (({==}, {==}), (({==}, ({==}, ({==}, ({==}, Inr{Inr{Inr{({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))}}})))), Unit{})))}}))))

def young() -> S.Holds.at(Re.Frames.tree([Young(), Aged()]), Mem(), New(), Old(), Shown(), Gc.At.word{To(1026n)}):
  ({==}, ({==}, ({==}, ({==}, Inl{(Inl{({==}, {==})}, (({==}, {==}), (aged(), Unit{})))}))))

def pair() -> S.Holds.at(Re.Tree.of(Two()), Mem(), New(), Old(), Shown(), Gc.At.word{To.pair()}):
  ({==}, ({==}, ({==}, ({==}, Inr{Inr{Inl{(Inl{({==}, {==})}, ({==}, (({==}, {==}), (({==}, {==}), Unit{}))))}}}))))

def holds() -> S.Holds.all(Mem(), Lay(), Shown(), Ss.Call.trees(Call()), [To.pair(), To(1026n)]):
  (Inl{pair()}, (Inl{young()}, Unit{}))

def watched() -> N.Halted.watched(Call(), To(1026n), Noted(), Mem(), Shown(), T.Space(1026n, 1026n, 1024n, 1024n, Hands(), New(), Old())):
  (((([Young()], {==}), {==}), (((Nil{}, {==}), {==}), Unit{})), (({==}, (0n, ({==}, {==}))), ((Inl{aged()}, ({==}, {==})), ((Inl{young()}, ({==}, {==})), Unit{}))))

# the frame in the old space stays when there is no more memory
def Early() -> Spots():
  [Gc.Spot{1024n, 2n}]

# of the program: it has the functions of a lane, and Rt.collect of two words as the lanes have it
def collected(+fs: List<&2, Nt.Fun>, +funs: Gc.Funs.in(W.Funs(Y()), fs), +has: {Nt.Fun.find(fs, Nt.Fn.rt{Sel.Rt.collect(2n)}) == Some{Lc.Collect.fun(2n)} : Maybe<&2, Nt.Fun>}, +f: Nt.Fn) ->
  T.Collected(Early(), Y(), fs, Kp.app(Nil{}, Shown()), 1026n, 1026n, 1024n, 1088n, Hands(), Regs(), Mem(), Rr.Eng(Y()), Nil{}, Call(), [To.pair(), To(1026n)], Noted(), 1n, f):
  T.collect(Early(), Nil{}, Y(), fs, Shown(), New(), Old(), 1026n, 1026n, 1024n, 1024n, 1088n, 62n, Hands(), Regs(), Mem(), Rr.Eng(Y()), Nil{}, Call(), [To.pair(), To(1026n)], Noted(), 1n, f,
    (Gl.fine(Y(), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}), ({==}, ((funs, has), ({==}, Nm.lit.le(1, Gc.Ask.most(), {==}))))), engine(), places(), named(), holds(), watched(), Unit{}, (({==}, {==}), Unit{}), Unit{}, Unit{})
