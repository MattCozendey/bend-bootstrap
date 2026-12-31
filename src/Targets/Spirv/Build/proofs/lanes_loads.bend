# lanes: the words of the call that goes on after the way back
# ===========================================================
#
# The function Back.fn(i) of ../../../../Compiler/Runtime/lanes.bend loads i words, which are at the address of its first local, and goes on with the function of its second one. This is some turns of the machine (Loads.law), and
# they are what Home.law of lanes_home.bend asks (Comes).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as Fe
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_home.bend as Hm
import ../../Link/proofs/block.bend as Bl
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss

# The code
# --------

# the word i of the call goes to the local 2
def Moves(+i: Nat) -> Cd.Instr:
  Cd.Instr{Ma.Op.move{}, Cd.Ref.cell{0n, i}, Cd.Ref.any{}, 0, Cd.Word32.k{2}}

# the instructions for 1 + k words from the word i on, of ar words in all
def Code(k: Nat, +i: Nat, +ar: U32) -> List<&2, Cd.Instr>:
  match k:
    case 0n:
      [Moves(i), Cd.Instr{Ma.Op.goto_one{}, Cd.Ref.local{1n}, Cd.Ref.local{2n}, U32.from_nat(i), Cd.Word32.k{ar}}]
    case 1n:
      Con{Cd.Instr{Ma.Op.arg{}, Cd.Ref.cell{0n, i}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, Code(0n, 1n+i, ar)}
    case 2n+j:
      Con{Moves(1n+i), Con{Cd.Instr{Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, 0, Cd.Word32.k{U32.from_nat(i)}}, Code(j, 2n+i, ar)}}

def Out.xs(o: Cd.Out) -> List<&2, Cd.Instr>:
  match o:
    case Cd.Out{_, _, xs}:
      xs

# That is what the compiler makes of the function
# ------------------------------------------------

def Goes(+k: Nat, +i: Nat, +ar: U32) -> Cd.Out:
  Cd.Goto.put(Rt.Exp.loads(1n+k, Rt.L(0n), i), Rt.L(1n), Cd.Word32.k{ar}, i, 2n, Cd.Out{0, 2n, Nil{}})

# b: whether the machine reads such a word in an instruction
def Pl(+b: Bool, +i: Nat) -> Maybe<&2, Cd.Ref>:
  Cd.Load.ref(b, Rt.L(0n), i)

def Moved(+b: Bool, +i: Nat, +r: Cd.Out) -> Cd.Out:
  Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Pl(b, i)), Cd.Give(Ma.Op.move{}, Maybe.default(&2, Cd.Ref, Pl(b, i), Cd.Ref.local{2n}), Cd.Ref.any{}, 2n, r), Cd.Load.put(Cd.Ref.local{0n}, i, 2n, r))

def give.xs(+x: Cd.Ref, r: Cd.Out) -> {Out.xs(Cd.Give(Ma.Op.move{}, x, Cd.Ref.any{}, 2n, r)) == Con{Cd.Instr{Ma.Op.move{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{2}}, Out.xs(r)} : List<&2, Cd.Instr>}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def put.xs(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, r: Cd.Out) -> {Out.xs(Cd.Put(o, x, y, i, r)) == Con{Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(i)}}, Out.xs(r)} : List<&2, Cd.Instr>}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def moved.xs(+i: Nat, +r: Cd.Out, +h: {Nat.is_lt(i, 1000n) == True{} : Bool}) -> {Out.xs(Cd.Exp.put(Nt.Exp.load{Rt.L(0n), i}, 2n, 2n, r)) == Con{Moves(i), Out.xs(r)} : List<&2, Cd.Instr>}:
  %Equal.sym(Bool, Nat.is_lt(i, 1000n), True{}, h) : {Out.xs(Moved(_, i, r)) == Con{Moves(i), Out.xs(r)} : List<&2, Cd.Instr>}
  give.xs(Cd.Ref.cell{0n, i}, r)

def One(+b: Bool, +i: Nat, +r: Cd.Out) -> Cd.Out:
  +o = Cd.Put(Ma.Op.arg{}, Maybe.default(&2, Cd.Ref, Pl(b, i), Cd.Ref.local{2n}), Cd.Ref.any{}, i, r)
  Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Pl(b, i)), o, Cd.Exp.put(Nt.Exp.load{Rt.L(0n), i}, 2n, 2n, o))

def Two(+b: Bool, +i: Nat, +r: Cd.Out) -> Cd.Out:
  +x = Maybe.default(&2, Cd.Ref, Pl(b, i), Cd.Ref.local{2n})
  +u = Bool.pick(Nat, Maybe.is_some(&2, Cd.Ref, Pl(b, i)), 2n, 3n)
  +y = {Nt.Exp.load{Rt.L(0n), 1n+i} : Nt.Exp}
  +ok = Cd.Ref.leaves(x)
  +o = Cd.Exp.need(y, ok, u, Cd.Put(Ma.Op.arg_two{}, x, Cd.Exp.ref(y, ok, u), i, r))
  Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Pl(b, i)), o, Cd.Exp.put(Nt.Exp.load{Rt.L(0n), i}, 2n, 2n, o))

def lt.of(+a: Nat, +b: Nat, h: Gc.Le(1n+a, b)) -> {Nat.is_lt(a, b) == True{} : Bool}:
  K.le.lt(a, b, h)

# LEMMA
def code.is(k: Nat, +i: Nat, +ar: U32, +lo: Gc.Le(Nat.add(k, 1n+i), 1000n)) -> {Out.xs(Goes(k, i, ar)) == Code(k, i, ar) : List<&2, Cd.Instr>}:
  match k:
    case 0n:
      moved.xs(i, Cd.Last(Ma.Op.goto_one{}, Cd.Ref.local{1n}, Cd.Ref.local{2n}, i, Cd.Word32.k{ar}, Cd.Out{0, 2n, Nil{}}), lt.of(i, 1000n, lo))
    case 1n:
      +hi = {lt.of(i, 1000n, K.le.trans(1n+i, 2n+i, 1000n, K.le.right(1n, 1n+i), lo)) : {Nat.is_lt(i, 1000n) == True{} : Bool}}
      %Equal.sym(Bool, Nat.is_lt(i, 1000n), True{}, hi) : {Out.xs(One(_, i, Goes(0n, 1n+i, ar))) == Code(1n, i, ar) : List<&2, Cd.Instr>}
      %Equal.sym(List<&2, Cd.Instr>, Out.xs(Cd.Put(Ma.Op.arg{}, Cd.Ref.cell{0n, i}, Cd.Ref.any{}, i, Goes(0n, 1n+i, ar))), Con{Cd.Instr{Ma.Op.arg{}, Cd.Ref.cell{0n, i}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, Out.xs(Goes(0n, 1n+i, ar))}, put.xs(Ma.Op.arg{}, Cd.Ref.cell{0n, i}, Cd.Ref.any{}, i, Goes(0n, 1n+i, ar))) : {_ == Code(1n, i, ar) : List<&2, Cd.Instr>}
      %Equal.sym(List<&2, Cd.Instr>, Out.xs(Goes(0n, 1n+i, ar)), Code(0n, 1n+i, ar), code.is(0n, 1n+i, ar, lo)) : {Con{Cd.Instr{Ma.Op.arg{}, Cd.Ref.cell{0n, i}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, _} == Code(1n, i, ar) : List<&2, Cd.Instr>}
      {==}
    case 2n+(+j):
      +r = {Goes(j, 2n+i, ar) : Cd.Out}
      +t = Cd.Put(Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, i, r)
      +l2 = {K.le.trans(3n+i, Nat.add(j, 3n+i), 1000n, K.le.right(j, 3n+i), (%Equal.sym(Nat, Nat.add(j, 3n+i), 2n+Nat.add(j, 1n+i), Equal.trans(Nat, Nat.add(j, 3n+i), 1n+Nat.add(j, 2n+i), 2n+Nat.add(j, 1n+i), K.add.succ(j, 2n+i), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(j, 2n+i), 1n+Nat.add(j, 1n+i), K.add.succ(j, 1n+i)))) : Gc.Le(_, 1000n); lo)) : Gc.Le(3n+i, 1000n)}
      +hi = {lt.of(i, 1000n, K.le.trans(1n+i, 3n+i, 1000n, K.le.right(2n, 1n+i), l2)) : {Nat.is_lt(i, 1000n) == True{} : Bool}}
      +hy = {lt.of(1n+i, 1000n, K.le.trans(2n+i, 3n+i, 1000n, K.le.right(1n, 2n+i), l2)) : {Nat.is_lt(1n+i, 1000n) == True{} : Bool}}
      %Equal.sym(Bool, Nat.is_lt(i, 1000n), True{}, hi) : {Out.xs(Two(_, i, r)) == Code(2n+j, i, ar) : List<&2, Cd.Instr>}
      %Equal.sym(List<&2, Cd.Instr>, Out.xs(Cd.Exp.put(Nt.Exp.load{Rt.L(0n), 1n+i}, 2n, 2n, t)), Con{Moves(1n+i), Out.xs(t)}, moved.xs(1n+i, t, hy)) : {_ == Code(2n+j, i, ar) : List<&2, Cd.Instr>}
      %Equal.sym(List<&2, Cd.Instr>, Out.xs(t), Con{Cd.Instr{Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, 0, Cd.Word32.k{U32.from_nat(i)}}, Out.xs(r)}, put.xs(Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, i, r)) : {Con{Moves(1n+i), _} == Code(2n+j, i, ar) : List<&2, Cd.Instr>}
      %Equal.sym(List<&2, Cd.Instr>, Out.xs(r), Code(j, 2n+i, ar), code.is(j, 2n+i, ar, (%Equal.sym(Nat, Nat.add(j, 3n+i), 2n+Nat.add(j, 1n+i), Equal.trans(Nat, Nat.add(j, 3n+i), 1n+Nat.add(j, 2n+i), 2n+Nat.add(j, 1n+i), K.add.succ(j, 2n+i), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(j, 2n+i), 1n+Nat.add(j, 1n+i), K.add.succ(j, 1n+i)))) : Gc.Le(_, 1000n); lo))) :
        {Con{Moves(1n+i), Con{Cd.Instr{Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, 0, Cd.Word32.k{U32.from_nat(i)}}, _}} == Code(2n+j, i, ar) : List<&2, Cd.Instr>}
      {==}

# What the turns need, and leave as it was
# ----------------------------------------
#
# The call is one deep. The first frame of this depth has the two locals of the function, and the words of the call go to the second one, which is the frame of the next function

def F(+tp: Nat) -> Nat:
  Fr.Fp(1n, tp, False{})

def A(+tp: Nat) -> Nat:
  Fr.Fp(1n, tp, True{})

# the words of the call: ar words from the word a on
def Words(+m: H.Mem(), +a: Nat, +ar: U32) -> H.Mem():
  Hp.Mem.words(U32.to_nat(ar), m, a)

# a: where these words are; fw: the place of the next function, which has ar of them; hf: the high half of its name. s and m: the memory of the lane
def Keep(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +v: Mm.Buffers) -> Data:
  Gc.And(Fr.Room(v, tp), Gc.And(N.Calm(v), Gc.And({Me.Read(v, 0, Ls.At(F(tp))) == Some{Cd.Low8(a)} : Maybe<&2, U32>}, Gc.And(W.Holds(v, 0, Ls.At(1n+F(tp)), fw, hf), Gc.And(Fe.At(v, 3, fw, ar), Gc.And(Ls.Words(Words(m, a, ar), nn, v, 1, a),
    Gc.And(S.Space.at(nn, v, s), Gc.And(Gc.And(N.Highs.zero(v), Ls.Has(nn, Nt.Wd.adr{N.Space.old(s)}, v, 0, 28n)), Gc.And(N.Ground.frame(0n, nn, tp, v), Gc.And(S.Arrays.at(0n, nn, v, m, s), Lw.Words(m, nn, ms, v, 1, 0n)))))))))))

# STATEMENT. Back.fn: the machine is at the code of the function for the 1 + k words of the call c, at the word a, with this address and the function of c in its two locals. In some turns it is at the start of c. A frame has 41 words of 64
# bits or more, or as many as the call has
def Loads.law() -> Type:
  @+nn: Lr.Nums -> @+ms: Lw.Marks() -> @+m: H.Mem() -> @+s: S.Space -> @+tp: Nat -> @+two: Nat -> @+a: Nat -> @+fw: U32 -> @+hf: U32 -> @+ar: U32 -> @+k: Nat -> @+pc: U32 -> @+kc: U32 -> @+v: Mm.Buffers -> @+c: Ss.Call ->
    {two == Nat.double(tp) : Nat} -> Gc.Le(3n, tp) -> Gc.Le(U32.to_nat(ar), tp) -> Gc.Le(U32.to_nat(ar), 41n) -> {1n+k == U32.to_nat(ar) : Nat} -> {Nu.fits(Nms.n32(), Q.times2(3n, a)) == True{} : Bool} -> Keep(nn, ms, m, s, tp, a, fw, hf, ar, v) -> Bl.Block(Code(k, 0n, ar), nn, v, pc, kc) ->
      Lr.Place.at(nn, Ss.Call.fn(c), fw) -> S.Holds.all(m, S.Space.lay(s), Nil{}, Ss.Call.trees(c), Words(m, a, ar)) -> S.Space.is_tight(s) -> Ah.Flats(m, N.Pages.most()) ->
        Hm.Comes(nn, ms, tp, two, c, m, s, S.Cpu{pc, U32.from_nat(F(tp)), U32.from_nat(A(tp)), 1, 4294967295}, v)

