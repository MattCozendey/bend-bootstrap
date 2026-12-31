import Base
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as Gr
import ./known.bend as Kn
import ./known_leads.bend as Le

def Us() -> Data:
  List<&2, U32>

def Num(ds: Us()) -> Kn.Fact:
  Kn.Fact.one{Nil{}, ds}

def Sym(k: U32) -> Kn.Fact:
  Kn.Fact.one{[k], [0]}

def Free(i: U32) -> Kn.Var:
  Kn.Var{i, Kn.Fact.none{}}

def At(d: U32, f: Kn.Fact) -> Kn.Cell:
  Kn.Cell{Nil{}, d, f}

def Rel(d: U32, f: Kn.Fact) -> Kn.Cell:
  Kn.Cell{[1], d, f}

def Loc(d: U32, f: Kn.Fact) -> Kn.Cell:
  Kn.Cell{[2], d, f}

# 1 the start of the slice, 2 the first local; 3 to 7 the registers of the machine; 8 to 10 those of the collector; 11 the local, 12 to 15 the words of the scan; 16 the lane, 17 minus its slice
def Kept() -> List<&2, Kn.Cell>:
  [At(20, Sym(8)), At(22, Sym(9)), At(24, Sym(10)), Loc(0, Sym(11)), Loc(1, Kn.Fact.none{}), Loc(4, Kn.Fact.none{}), Loc(5, Kn.Fact.none{}), Rel(96, Sym(12)), Rel(97, Sym(13)), Rel(98, Sym(14)), Rel(99, Sym(15))]

def Before.cells() -> List<&2, Kn.Cell>:
  List.append(&2, Kn.Cell, [At(6, Kn.Fact.none{}), At(7, Kn.Fact.none{}), At(8, Kn.Fact.none{}), At(9, Kn.Fact.none{}), At(10, Kn.Fact.none{})], Kept())

def After.cells() -> List<&2, Kn.Cell>:
  List.append(&2, Kn.Cell, [At(6, Sym(3)), At(7, Sym(4)), At(8, Sym(5)), At(9, Sym(6)), At(10, Sym(7))], Kept())

def Fars() -> List<&2, Kn.Far>:
  [Kn.Far{Nil{}, 64, [1], 128}, Kn.Far{Nil{}, 64, [2], 8}, Kn.Far{[1], 128, Nil{}, 64}, Kn.Far{[1], 128, [2], 8}]

# of a helper: 16 its number, 17 where its slice starts, 18 the frames, 19 that by 32, 20 where the counts are, 21 the word of its own count
def Fars.other() -> List<&2, Kn.Far>:
  List.append(&2, Kn.Far, [Kn.Far{[21], 1, Nil{}, 64}, Kn.Far{[21], 1, [1], 128}, Kn.Far{[21], 1, [2], 8}], Fars())

def Side.other() -> Kn.Side:
  Kn.Side{[16], [Kn.Rule{8, [18], 0, Nil{}, 5, [19], 0}, Kn.Rule{2, Nil{}, 64, [19], 256, [20], 0}, Kn.Rule{1, [20, 16], 0, [17], 0, [21], 0}]}

def End.vars(me: Kn.Fact, base: Kn.Fact) -> List<&2, Kn.Var>:
  [Kn.Var{Gr.Fail(), Num([0])}, Kn.Var{Gr.On(), Num([1])}, Kn.Var{Gr.Rel(), Sym(1)}, Kn.Var{Gr.Bank(), Num([0, 1])}, Kn.Var{Ma.Pc(), Sym(3)}, Kn.Var{Ma.Fp(), Sym(4)}, Kn.Var{Ma.Alt(), Sym(5)}, Kn.Var{Ma.Sp(), Sym(6)}, Kn.Var{Ma.Acc(), Sym(7)},
   Kn.Var{Gr.Me(), me}, Kn.Var{Gr.Base(), base}, Free(Gr.J()), Free(Gr.T()), Free(Gr.T2()), Free(Gr.U0())]

def end.first.cells() -> {Le.Code.leads(Gr.Group.end(), Kn.Env{End.vars(Num([0]), Num([0])), Before.cells()}, Kn.Env{Nil{}, After.cells()}, Fars(), Kn.Side{Nil{}, Nil{}}) == True{} : Bool}:
  {==}
def end.first.a() -> {Le.Code.leads(Gr.Group.end(), Kn.Env{End.vars(Num([0]), Num([0])), Before.cells()}, Kn.Env{Nil{}, [At(6, Sym(3))]}, Fars(), Kn.Side{Nil{}, Nil{}}) == True{} : Bool}:
  {==}
def end.first.b() -> {Le.Code.leads(Gr.Group.end(), Kn.Env{End.vars(Num([0]), Num([0])), Before.cells()}, Kn.Env{Nil{}, [Rel(96, Sym(12))]}, Fars(), Kn.Side{Nil{}, Nil{}}) == True{} : Bool}:
  {==}
def end.first.c() -> {Le.Code.leads(Gr.Group.end(), Kn.Env{End.vars(Num([0]), Num([0])), Before.cells()}, Kn.Env{Nil{}, [Loc(0, Sym(11))]}, Fars(), Kn.Side{Nil{}, Nil{}}) == True{} : Bool}:
  {==}
def end.first.some() -> {Le.Code.leads(Gr.Group.end(), Kn.Env{End.vars(Num([0]), Num([0])), Before.cells()}, Kn.Env{Nil{}, Nil{}}, Fars(), Kn.Side{Nil{}, Nil{}}) == True{} : Bool}:
  {==}
def end.other() -> {Le.Code.leads(Gr.Group.end(), Kn.Env{Con{Kn.Var{Ma.Two(), Sym(18)}, End.vars(Sym(16), Sym(17))}, Before.cells()}, Kn.Env{Nil{}, After.cells()}, Fars.other(), Side.other()) == True{} : Bool}:
  {==}
