# A state that is right by kinds (Ws of Compiler/Code/proofs/kinds.bend) can step to a wrong step. So Wp with Empty for a wrong step does not hold.
# opens: the sort list says nothing of the length of a list, and Code.open is wrong on an empty one. calls: a list of arguments can start with a value that is no label.
# jumps: Kd does not ask that the program has the def k.
import Base
import ../src/Compiler/Code/impl.bend as Cd
import ../src/Compiler/Code/proofs/kinds.bend as K

def Opens() -> Cd.State:
  Cd.State{Cd.Code.open{Cd.Atom.nil{}, Cd.Code.stuck{}}, Cd.Val.nil{}, Nil{}}

def opens.right() -> K.Ws(Opens(), Nil{}):
  (Nil{}, K.Sort.term{}, Unit{}, ({==}, Unit{}), {==})

def opens() -> {Cd.State.step(Nil{}, Opens()) == Cd.Step.wrong{} : Cd.Step}:
  {==}

def Calls() -> Cd.State:
  Cd.State{Cd.Code.apply{False{}, Cd.Atom.rfl{}, Cd.Atom.loc{0n}}, Cd.Val.con{Cd.Val.con{Cd.Val.rfl{}, Cd.Val.nil{}}, Cd.Val.nil{}}, Nil{}}

def calls.right() -> K.Ws(Calls(), Nil{}):
  ([K.Sort.list{}], K.Sort.term{}, ((Unit{}, Unit{}), Unit{}), ({==}, {==}, {==}), {==})

def calls() -> {Cd.State.step(Nil{}, Calls()) == Cd.Step.wrong{} : Cd.Step}:
  {==}

def Jumps() -> Cd.State:
  Cd.State{Cd.Code.jump{Nil{}}, Cd.Val.nil{}, Nil{}}

def jumps.right() -> K.Ws(Jumps(), Nil{}):
  (Nil{}, K.Sort.term{}, Unit{}, {==}, {==})

def jumps() -> {Cd.State.step(Nil{}, Jumps()) == Cd.Step.wrong{} : Cd.Step}:
  {==}
