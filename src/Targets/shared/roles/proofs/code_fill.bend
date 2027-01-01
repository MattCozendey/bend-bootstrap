# roles: the code of a collection of a role is a code with a hole
# ===============================================================
#
# FACT collect: Fun.collect after its first part (collect_does.bend, Code). FACT row: Fun.alloc after its first test. In the hole is what the role does
# after the collection. So walk of code_walk.bend is about both.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../slots.bend as Ss
import ../collect.bend as Co
import ./code_hole.bend as Ho
import ./collect_mid.bend as Cm
import ./collect_does.bend as Cd

# Roots.save and Roots.load
def Save(+s: Ss.Slots, +a: Nt.Exp, d: Ho.Cx) -> Ho.Cx:
  Ho.Cx.store{a, 0n, Rt.Reg(Nt.Reg.next()), Ho.Cx.call{Rt.Rt.copy(), [Rt.A(Ss.Slots.values(s)), Rt.Plus(a, Rt.N(1n)), Ss.Exp.used()], d}}

def Load(+s: Ss.Slots, +a: Nt.Exp, d: Ho.Cx) -> Ho.Cx:
  Ho.Cx.set{Nt.Reg.next(), Nt.Exp.load{a, 0n}, Ho.Cx.call{Rt.Rt.copy(), [Rt.Plus(a, Rt.N(1n)), Rt.A(Ss.Slots.values(s)), Ss.Exp.used()], d}}

# collect_mid.bend, Code
def Mid(+plain: Bool, +j: Nat, +n: Nat, +s: Ss.Slots, +room: Nt.Exp) -> Ho.Cx:
  Save(s, Cm.At(plain, j, n), Ho.Cx.call{Rt.Rt.tidy(), [Rt.L(j), Co.Roots.size(n), room, Rt.Reg(Nt.Reg.full())], Ho.Cx.none{2n+j, Load(s, Cm.At(plain, 2n+j, n), Ho.Cx.hole{})}})

# collect_does.bend, Code.first
def First(+j: Nat, +n: Nat, d: Ho.Cx) -> Ho.Cx:
  Ho.Cx.call{Rt.Rt.reserve(), [Co.Roots.size(n)], Ho.Cx.none{j, d}}

# Rt.Ins.save: k words from the word i on
def Put(k: Nat, +a: Nt.Exp, +i: Nat, d: Ho.Cx) -> Ho.Cx:
  match k:
    case 0n:
      d
    case 1n+p:
      Ho.Cx.store{a, i, Rt.L(i), Put(p, a, 1n+i, d)}

def put.fill(k: Nat, +a: Nt.Exp, +i: Nat, +d: Ho.Cx, +v: Nt.Wd, +c: Nt.Ins) -> {Rt.Ins.save(k, a, i, Ho.fill(d, v, c)) == Ho.fill(Put(k, a, i, d), v, c) : Nt.Ins}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nt.Ins, Nt.Ins, x => Nt.Ins.store{a, i, Rt.L(i), x}, Rt.Ins.save(p, a, 1n+i, Ho.fill(d, v, c)), Ho.fill(Put(p, a, 1n+i, d), v, c), put.fill(p, a, 1n+i, d, v, c))

def put.depth(k: Nat, +a: Nt.Exp, +i: Nat, +d: Ho.Cx) -> {Ho.depth(Put(k, a, i, d)) == Ho.depth(d) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      put.depth(p, a, 1n+i, d)

# n: the words of the function, e: how many words more than it asks for
def Whole(+n: Nat, +s: Ss.Slots, +e: Nat) -> Ho.Cx:
  First(2n+n, n, Put(n, Rt.L(2n+n), 0n, Mid(False{}, 2n+n, n, s, Cd.Room(e, n))))

# FACT
def collect(+n: Nat, +s: Ss.Slots, +e: Nat, +c: Nt.Ins) -> {Cd.Code(n, s, e, c) == Ho.fill(Whole(n, s, e), Nt.Status.memory(), c) : Nt.Ins}:
  +v = Nt.Status.memory()
  +d = Mid(False{}, 2n+n, n, s, Cd.Room(e, n))
  Equal.cong(Nt.Ins, Nt.Ins, x => Cd.Code.first(2n+n, n, v, x), Rt.Ins.save(n, Rt.L(2n+n), 0n, Ho.fill(d, v, c)), Ho.fill(Put(n, Rt.L(2n+n), 0n, d), v, c), put.fill(n, Rt.L(2n+n), 0n, d, v, c))

# it adds the address that Rt.reserve gives, a number, the address of the words now, and a number
def collect.depth(+n: Nat, +s: Ss.Slots, +e: Nat) -> {Ho.depth(Whole(n, s, e)) == 4n : Nat}:
  Equal.cong(Nat, Nat, x => 1n+x, Ho.depth(Put(n, Rt.L(2n+n), 0n, Mid(False{}, 2n+n, n, s, Cd.Room(e, n)))), 3n, put.depth(n, Rt.L(2n+n), 0n, Mid(False{}, 2n+n, n, s, Cd.Room(e, n))))

# FACT: for a function that takes no words and gives none when the memory is full
def row(+j: Nat, +s: Ss.Slots, +room: Nt.Exp, +c: Nt.Ins) ->
  {Cd.Code.first(j, 0n, Nt.Wd.none{}, Cm.Code(True{}, j, 0n, s, room, Nt.Wd.none{}, c)) == Ho.fill(First(j, 0n, Mid(True{}, j, 0n, s, room)), Nt.Wd.none{}, c) : Nt.Ins}:
  {==}
