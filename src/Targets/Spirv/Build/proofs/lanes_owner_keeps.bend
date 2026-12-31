# The variables that the first lane keeps when it decides at its place
# ====================================================================
#
# Group.decide of ../../Machine/group.bend, for a lane with Me 0 and Aside 0: it does not take work from another lane, so its machine stays. By ../../Machine/proofs/known.bend, which goes once through the code.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_law.bend as Kl
import ../../Machine/proofs/known_leads.bend as Le

def Side() -> Kn.Side:
  Kn.Side{Nil{}, Nil{}, Nil{}}

# the lane is at its place, and the variable i has a value that nobody knows
def First(+i: U32) -> Kn.Env:
  Kn.Env{[Kn.Var{G.Me(), Kn.Fact.one{Nil{}, [0]}}, Kn.Var{G.Aside(), Kn.Fact.one{Nil{}, [0]}}, Kn.Var{G.Stage(), Kn.Fact.one{Nil{}, [9]}}, Kn.Var{i, Kn.Fact.one{[0], [0]}}], Nil{}}

def Last(+i: U32) -> Kn.Env:
  Kn.Env{[Kn.Var{i, Kn.Fact.one{[0], [0]}}], Nil{}}

# WHETHER THE LANE KEEPS THE VARIABLE i. The solver can compute it
def Keeps(+i: U32) -> Bool:
  Le.Code.leads(Pa.Pass(), First(i), Last(i), Nil{}, Side())

def zero.at(+x: U32, +ss: List<&2, U32>, +e: {x == Kn.Sum([0], ss) : U32}) -> Kn.Is(Kn.Fact.one{[0], [0]}, x, ss):
  Inl{(%Equal.sym(U32, U32.add(Kn.Sum([0], ss), 0), Kn.Sum([0], ss), Gr.zero(Kn.Sum([0], ss))) : {x == _ : U32}; e)}

def last.of(+x: U32, +y: U32, +i: U32, +ws: List<&2, U32>, +a: {Me.At(U32, ws, i, 0) == Some{y} : Maybe<&2, U32>}, h: Kn.Is(Kn.Fact.one{[0], [0]}, y, [x])) -> Bt.Vars.has(ws, i, x):
  match h:
    case Inl{+e}:
      %Equal.trans(U32, y, U32.add(U32.add(x, 0), 0), x, e, Equal.trans(U32, U32.add(U32.add(x, 0), 0), U32.add(x, 0), x, Gr.zero(U32.add(x, 0)), Gr.zero(x))) : Bt.Vars.has(ws, i, _)
      a
    case Inr{n}:
      Empty.absurd(Bt.Vars.has(ws, i, x), n)

def ends.of(+x: U32, +i: U32, +m: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, h: Kl.Ends(Last(i), m, Me.St{ws, cs}, [x])) -> Bt.Vars.has(ws, i, x):
  match h:
    case ((((+y, (+a, b)), _), _), _):
      last.of(x, y, i, ws, a, b)

# LAW
def keeps(+i: U32, +x: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +k: {Keeps(i) == True{} : Bool}, +run: {Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>},
  +hs: Bt.Vars.has(vs, G.Stage(), 9), +hm: Bt.Vars.has(vs, G.Me(), 0), +ha: Bt.Vars.has(vs, G.Aside(), 0), +hi: Bt.Vars.has(vs, i, x)) -> Bt.Vars.has(ws, i, x):
  ends.of(x, i, bs, ws, cs, Le.leads(Pa.Pass(), First(i), Last(i), Nil{}, Side(), n, vs, bs, [x], Me.St{ws, cs}, k, run,
    (((0, (hm, Inl{{==}})), ((0, (ha, Inl{{==}})), ((9, (hs, Inl{{==}})), ((x, (hi, zero.at(x, [x], Equal.sym(U32, U32.add(x, 0), x, Gr.zero(x))))), Unit{})))), Unit{}), Unit{}, (Unit{}, (Unit{}, Unit{}))))

def kG_Me() -> {Keeps(G.Me()) == True{} : Bool}:
  {==}

def kG_Base() -> {Keeps(G.Base()) == True{} : Bool}:
  {==}

def kG_Turns() -> {Keeps(G.Turns()) == True{} : Bool}:
  {==}

def kMa_Two() -> {Keeps(Ma.Two()) == True{} : Bool}:
  {==}

def kG_Rel() -> {Keeps(G.Rel()) == True{} : Bool}:
  {==}

def kG_On() -> {Keeps(G.On()) == True{} : Bool}:
  {==}

def kG_Vars() -> {Keeps(G.Vars()) == True{} : Bool}:
  {==}

def kG_Bank() -> {Keeps(G.Bank()) == True{} : Bool}:
  {==}

def kG_Aside() -> {Keeps(G.Aside()) == True{} : Bool}:
  {==}

def kG_Fail() -> {Keeps(G.Fail()) == True{} : Bool}:
  {==}

def kG_Goes() -> {Keeps(G.Goes()) == True{} : Bool}:
  {==}

def kG_Again() -> {Keeps(G.Again()) == True{} : Bool}:
  {==}

def kG_Taken() -> {Keeps(G.Taken()) == True{} : Bool}:
  {==}

def kG_Join() -> {Keeps(G.Join()) == True{} : Bool}:
  {==}

def kMa_Left() -> {Keeps(Ma.Left()) == True{} : Bool}:
  {==}

def kG_CH() -> {Keeps(G.CH()) == True{} : Bool}:
  {==}

def kG_Ripe() -> {Keeps(G.Ripe()) == True{} : Bool}:
  {==}

def kG_Spec() -> {Keeps(G.Spec()) == True{} : Bool}:
  {==}

def kG_Ent() -> {Keeps(G.Ent()) == True{} : Bool}:
  {==}

def kG_Piece() -> {Keeps(G.Piece()) == True{} : Bool}:
  {==}

