# selection: the beginning of a turn
# ==================================
#
# The host puts its input in the memory and calls Rt.run (Native: Program.turn). Rt.run
# writes the bottom frame, Rt.input makes the list of the bytes, and Rt.turn calls the
# function that takes this list: the first one of the program, or what the last turn
# left in Reg.next. The laws are for any program that has the runtime's functions.

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ../../../Shared/proofs/kit.bend as K

# the word of the bottom frame
def Turn.frame() -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Rt.Bottom.frame(), False{}}

# the code of Rt.turn, whose local is the list
def Turn.first() -> Nt.Ins:
  Rt.Go(Rt.Rt.start(), [Rt.L(0n), Rt.W(Turn.frame())])

def Turn.next() -> Nt.Ins:
  Sl.Ins.app(False{}, Rt.Reg(Nt.Reg.next()), Rt.L(0n), Rt.W(Turn.frame()))

def Turn.code() -> Nt.Ins:
  Rt.If1(Nt.Test.nil{}, Rt.Reg(Nt.Reg.next()), Turn.first(), Turn.next())

# Rt.run on the b bytes at the address a
def Turn.run(+n: Nat, +a: Nat, +b: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{b}], s, fs)

# no cell of the tree z is a frame. No value has one (turn_free.bend), and between two turns
# Reg.next holds a value
def Tree.is_free(z: Gc.Tree) -> Bool:
  match z:
    case Gc.Tree.cell{Nt.Cell.frame{}, _, _}:
      False{}
    case Gc.Tree.cell{_, _, xs}:
      Tree.is_free(xs)
    case Gc.Tree.con{x, xs}:
      Bool.and(Tree.is_free(x), Tree.is_free(xs))
    case _:
      True{}

# the heap h where Rt.turn begins: w holds the list of the bytes i, the bottom frame is
# there, Reg.next holds the tree z still, hp is not past lim, and fl says which flat arrays there are
def Begun(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +i: List<&2, Word(8n)>, h: Ss.Here, +w: Nt.Wd) -> Data:
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      Gc.And(Gc.And(Hp.Live(y, q, max, r, g, new, old), {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}), Gc.And(Gc.Regs.room(r, 0n), Gc.And(Ah.Holds(z, m, new, old, Gc.Regs.next(r)),
        Ah.Holds.all(Re.Pair.trees(Re.Tree.of(Fs.Bytes.val(i)), Re.Frames.tree(Nil{})), m, new, old, [w, Turn.frame()]))))

# LAW: from the input that law input leaves, Rt.run takes 2 steps, and one for each byte, to
# get to the code of Rt.turn. It writes the bottom frame, so Reg.next may hold no frame
law begins:
  for +y: Rt.Layout
  for +fine: Gc.Layout.fine(y)
  for +fs: List<&2, Nt.Fun>
  for +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs)
  for +q: Gc.Lim
  for +max: Nat
  for +m: List<&2, Nt.Wd>
  for +r: Gc.Regs
  for +g: Hp.Eng
  for +new: List<&2, Gc.Spot>
  for +old: List<&2, Gc.Spot>
  for +z: Gc.Tree
  for +i: List<&2, Word(8n)>
  for +a: Nat
  for +ws: List<&2, Nt.Wd>
  for +fl: Nt.Wd
  for +same: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}
  for +input: Ah.Input.is(y, q, max, z, i, a, Hp.Turned.goes{ws, m, r, g, new, old})
  for +free: K.Yes(Tree.is_free(z))
  exs w: Nt.Wd
  exs h: Ss.Here
  Begun(y, q, max, fl, z, i, h, w) &
    (@+p: Nat -> {Turn.run(Nat.add(2n+List.length(&2, Word(8n), i), p), a, List.length(&2, Word(8n), i), Hp.State.of(m, r, g), fs) == Nt.Ins.run(p, Turn.code(), [w], Ss.Here.state(h), fs) : Nt.Res}) &
    (@+p: Nat -> Gc.Lt(p, 2n+List.length(&2, Word(8n), i)) -> {Turn.run(p, a, List.length(&2, Word(8n), i), Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res})
