# lanes: the law of a lane that begins speaks of a state that there is
# ====================================================================
#
# lanes_begin.bend, first, on the slice of the lane 1 that no work has used, in the first of the pieces of lanes_real.bend: control has 4096 words that are 0, but the epoch, which is 1.
# A frame has 8 words of 64 bits here.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Sd
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Code/impl.bend as Cd
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_begin.bend as Be
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_real.bend as R

def Names() -> Lr.Nums:
  Lr.Nums{Pl.Places.none(), Lb.Labels.none(), Nil{}}

# where the words behind the machine start: 128 + 32 * 8
def Rel() -> U32:
  384

def Control() -> Mm.Buffer:
  Mm.Buffer{4096, Tr.Tree.set(Word(32n), Tr.Tree.none{}, U32.add(Rel(), G.At.epoch()), Me.Word.of(1)), Tr.Tree.none{}}

def Buffers() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 1, Mm.Buffer{1572864, Tr.Tree.none{}, Tr.Tree.none{}}), 0, Control())

def Room() -> Nat:
  U32.to_nat(33728)

def zero(+i: Nat, h: W.Holds(Buffers(), 0, Ls.At(i), 0, 0)) -> Ls.Has(Names(), Nt.Wd.num{0n}, Buffers(), 0, i):
  (0, (0, ((({==}, Unit{}), ({==}, {==})), h)))

def Base() -> Nat:
  R.At(0n)

def Start() -> Nat:
  Nat.add(Rt.Layout.start(Tune.layout()), Base())

def Lim() -> Nat:
  Nat.add(Room(), Base())

def Old() -> Nat:
  Nat.add(Nat.add(R.Words(), Rt.Layout.start(Tune.layout())), Base())

def Fresh.stores() -> St.Stores():
  Fc.Freshed(Cd.Low8(Base()), 8, Rel(), 1)

def places() -> St.There(Fresh.stores(), Buffers()):
  ((4096, ({==}, {==})), ((4096, ({==}, {==})), ((4096, ({==}, {==})), ((1572864, ({==}, {==})), ((1572864, ({==}, {==})), ((4096, ({==}, {==})), ((4096, ({==}, {==})), ((4096, ({==}, {==})), Unit{}))))))))

def size(+cs: St.Stores(), t: St.There(cs, Buffers())) -> {W.Size(St.After(cs, Buffers()), 0) == Some{4096} : Maybe<&2, U32>}:
  St.after.size(cs, Buffers(), 0, t)

def there(+bs: Mm.Buffers, +i: U32, e: {W.Size(bs, 0) == Some{4096} : Maybe<&2, U32>}, h: {Bool.and(U32.is_lt(i, 1073741824), U32.is_lt(i, 4096)) == True{} : Bool}) -> W.In(bs, 0, i):
  (4096, (e, h))

# control has the words that Clean writes, whatever is in them
def cleans(+bs: Mm.Buffers, +p: U32, +l: U32, +o: U32, +e: {W.Size(bs, 0) == Some{4096} : Maybe<&2, U32>}) -> St.There(Cc.Cleaned(p, l, o, Rel()), bs):
  (there(bs, 27, e, {==}), (there(bs, 26, e, {==}), (there(bs, 23, e, {==}), (there(bs, 22, e, {==}), (there(bs, 24, e, {==}), (there(bs, 20, e, {==}), (there(bs, 56, e, {==}), (there(bs, 42, e, {==}), (there(bs, U32.add(Rel(), G.At.copy()), e, {==}), (there(bs, U32.add(Rel(), G.At.follow()), e, {==}), (there(bs, 18, e, {==}), (there(bs, 16, e, {==}), Unit{}))))))))))))

def cleaned() -> St.There(Be.Cleaned(Start(), Lim(), Old(), Rel()), St.After(Fresh.stores(), Buffers())):
  cleans(St.After(Fresh.stores(), Buffers()), Cd.Low8(Start()), Cd.Low8(Lim()), Cd.Low8(Old()), size(Fresh.stores(), places()))

def blank() -> Fc.Blank(Names(), Buffers(), Nt.Wd.num{0n}):
  (zero(15n, ({==}, {==})), (zero(22n, ({==}, {==})), (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), ({==}, ({==}, ({==}, ({==}, {==})))))))

# the address x, as a word
def low(+x: U32, +a: Nat, e: {U32.to_nat(x) == a : Nat}, z: {U32.shrn(x, Nms.n29()) == 0 : U32}) -> Cc.Low(a):
  %e : Cc.Low(_)
  (Na.to.fits(x), (%Equal.sym(U32, U32.from_nat(U32.to_nat(x)), x, Na.from.to(x)) : {U32.shrn(_, Nms.n29()) == 0 : U32}; z))

def lows() -> Cc.Lows(R.Slack(), Start(), Lim(), Start(), Old(), Nat.add(R.Piece(), Base())):
  (low(279552, Start(), {==}, {==}), (low(312256, Lim(), {==}, {==}), (low(279552, Start(), {==}, {==}), (low(312320, Old(), {==}, {==}), (low(344064, Nat.add(R.Piece(), Base()), {==}, {==}), low(65536, R.Slack(), {==}, {==}))))))

def Run() -> Data:
  {Me.Code.run(G.Seq(G.Fresh(), G.Clean()), 1, 0, 0, Le.Puts(Fc.Known(Cd.Low8(R.At(0n)), 8, Rel()), Sd.Zeros(U32.to_nat(G.Vars()))), Buffers()) == Some{Me.St{Le.Puts(Cc.Frozen.vars(Cd.Low8(Nat.add(Nat.add(R.Words(), Rt.Layout.start(Tune.layout())), R.At(0n))), Cc.Known(Rel())), Le.Puts(Fc.Known(Cd.Low8(R.At(0n)), 8, Rel()), Sd.Zeros(U32.to_nat(G.Vars())))), Be.Begun(Tune.layout(), R.Words(), Room(), R.At(0n), 8, Rel(), 1, Buffers())}} : Maybe<&2, Me.St>}

# the registers of the lane 1 after its Fresh and its Clean
def begins() -> S.Space.at(Names(), Be.Begun(Tune.layout(), R.Words(), Room(), R.At(0n), 8, Rel(), 1, Buffers()), R.Mem(0n)):
  K.p2.snd(Run(), S.Space.at(Names(), Be.Begun(Tune.layout(), R.Words(), Room(), R.At(0n), 8, Rel(), 1, Buffers()), R.Mem(0n)),
    Be.first(Names(), Tune.layout(), 1, Sd.Zeros(U32.to_nat(G.Vars())), Buffers(), 8, Rel(), 0, 1, R.At(0n), R.Slack(), R.Words(), Room(), R.Piece(), Nt.Wd.num{0n}, {==}, places(), cleaned(), {==}, {==}, {==}, {==}, {==}, {==}, ({==}, ({==}, ({==}, {==}))),
      blank(), {==}, {==},
      lows()))
