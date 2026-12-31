# frames in time: the premise, for the program of each book
# =========================================================
#
# hoist_spec.bend: what hoisting needs of a program p is Prog.is_framed(p). Here is what has to be proven for the programs that the
# builder gives. group.bend hoists the blocks of a home after Select has joined them, so p is the joined program.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ./hoist_spec.bend as H

# each program of a book: its frames are of their own homes, have the values that their blocks take, and name only levels that are there
def Books.are_framed(~limits: Cfg.Limits) -> Type:
  @+n: Nat -> @+ds: List<&2, Bk.Def> -> @+hs: List<&2, Nt.Home> -> @ok: Bp.Homes.are_ok(~limits, n, ds, hs) -> {H.Prog.is_framed(J.Prog.join(~limits, Bp.Book.prog(~limits, n, ds, hs))) == True{} : Bool}
