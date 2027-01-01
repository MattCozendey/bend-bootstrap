# Native's half of the counterexample to Ways.law and Ways.hops.law (./x2-alone.txt). In each case the functions of the collector are there (Iq.Runs), and Alone.run of lanes_ways.bend lets f go on with g, one of fns. But the turn of the lane that does it is no Tr.Backs(True{})

import Base
import ../../src/Compiler/Native/impl.bend as Nt
import ../../src/Compiler/Native/proofs/hop.bend as Ho
import ../../src/Compiler/Runtime/impl.bend as Rt
import ../../src/Compiler/Runtime/lanes.bend as Rl
import ../../src/Targets/Spirv/Link/proofs/ruled_ins.bend as Iq
import ../../src/Targets/Spirv/Build/proofs/lanes_ways.bend as Wy

def G() -> Nt.Fn:
  Nt.Fn.rt{300n}

# the program: the collector, the function f of n words with the code c, and g, which gives 0
def Fs(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +k: Nat) -> List<&2, Nt.Fun>:
  [Rt.Fun.copy(), Rt.Fun.move(), Rt.Fun.follow(), Rt.Fun.scan(), Nt.Fun{Nt.Fn.rt{12n}, 2n, Rl.Slide.code()}, Nt.Fun{f, n, c}, Nt.Fun{G(), k, Nt.Ins.ret{Nt.Exp.imm{Nt.Wd.num{0n}}}}]

def S() -> Nt.State:
  Nt.State{Nil{}, Nil{}, 0n, 0n, Nil{}}

def Goal() -> Nt.Res:
  Ho.done(Nt.Wd.num{0n}, S())

def One() -> Nt.Wd:
  Nt.Wd.num{1n}

# A: the function with the number of Rt.collect(1n) has another code, and jumps
def A.code() -> Nt.Ins:
  Nt.Ins.jump{G(), [Nt.Exp.loc{0n}]}

def a.runs() -> Iq.Runs(Fs(Nt.Fn.rt{43n}, 3n, A.code(), 1n)):
  (({==}, ({==}, {==})), ({==}, {==}))

def a.alone() -> Wy.Alone.run(1n, [G()], Fs(Nt.Fn.rt{43n}, 3n, A.code(), 1n), 2n, Nt.Fn.rt{43n}, [One(), One(), Nt.Wd.hdr{0n, G()}], S(), Goal()):
  (A.code(), (1n, (G(), ([One()], (S(), ({==}, ({==}, (Inr{{==}}, (Nt.Ins.ret{Nt.Exp.imm{Nt.Wd.num{0n}}}, ({==}, {==}))))))))))

# B: a function of no words. The goto at the end of Rt.collect(0n) has no word to give, so it is no goto_one
def B.code() -> Nt.Ins:
  Nt.Ins.goto{Nt.Exp.loc{1n}, Nil{}}

def b.alone() -> Wy.Alone.run(1n, [G()], Fs(Nt.Fn.rt{42n}, 2n, B.code(), 0n), 2n, Nt.Fn.rt{42n}, [One(), Nt.Wd.hdr{0n, G()}], S(), Goal()):
  (B.code(), (1n, (G(), (Nil{}, (S(), ({==}, ({==}, (Inr{{==}}, (Nt.Ins.ret{Nt.Exp.imm{Nt.Wd.num{0n}}}, ({==}, {==}))))))))))

# C: the word for the function that goes on is a header of 2 words, so its high half is not 1920
def C.code() -> Nt.Ins:
  Nt.Ins.goto{Nt.Exp.loc{2n}, [Nt.Exp.loc{0n}]}

def c.alone() -> Wy.Alone.run(1n, [G()], Fs(Nt.Fn.rt{43n}, 3n, C.code(), 1n), 2n, Nt.Fn.rt{43n}, [One(), One(), Nt.Wd.hdr{2n, G()}], S(), Goal()):
  (C.code(), (1n, (G(), ([One()], (S(), ({==}, ({==}, (Inr{{==}}, (Nt.Ins.ret{Nt.Exp.imm{Nt.Wd.num{0n}}}, ({==}, {==}))))))))))
