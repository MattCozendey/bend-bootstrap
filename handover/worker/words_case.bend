# The checked counterexample to Words.law of lanes_more_whole.bend (./words_false.txt): no(s, w) gives Empty from the law.
# ONE, no. A helper (l = 1) at the depth 1 takes one turn: `move` of a constant to the local 20 of the frame 1. So it writes the words 42 and 43, where its old space starts, and every premise holds
# TWO, pages. The first lane (l = 0) sets the register 17: the word 34, how many pages the memory has. Guarded asks nothing of it
# THREE, count. The first lane stores with Op.store at an address that is no multiple of 8: the low half of the value goes to the high half of the word that counts the watched frames
# FOUR, end. The first lane sets the end of the memory to an address that is no multiple of 8. Ends.up asks for a word of 64 bits there

import Base
import ../../src/Shared/proofs/kit.bend as K
import ../../src/Shared/proofs/u32_group.bend as Gr
import ../../src/Compiler/Native/proofs/checked.bend as Ck
import ../../src/Compiler/Native/impl.bend as Nt
import ../../src/Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../src/Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../src/Targets/Spirv/Code/impl.bend as Cd
import ../../src/Targets/Spirv/Model/shared/lane.bend as Ln
import ../../src/Targets/Spirv/Link/proofs/turn.bend as Lt
import ../../src/Targets/Spirv/Build/proofs/lanes_clean_code.bend as Cc
import ../../src/Targets/Spirv/Model/shared/memory.bend as Mm
import ../../src/Targets/Spirv/Model/shared/shared/tree.bend as Tr
import ../../src/Targets/Spirv/Machine/impl.bend as Ma
import ../../src/Targets/Spirv/Shader/proofs/meaning.bend as Me
import ../../src/Targets/Spirv/Build/proofs/lanes_state.bend as S
import ../../src/Targets/Spirv/Build/proofs/lanes_now.bend as N
import ../../src/Targets/Spirv/Build/proofs/lanes_says.bend as Lss
import ../../src/Targets/Spirv/Build/proofs/lanes_track.bend as Trk
import ../../src/Targets/Spirv/Build/proofs/lanes_more_whole.bend as Wh

def Vs() -> Data:
  List<&2, U32>

def Filled(xs: Vs(), +i: U32, b: Mm.Buffer) -> Mm.Buffer:
  match xs:
    case Nil{}:
      b
    case Con{x, rest}:
      Filled(rest, U32.inc(i), Mm.Buffer.with_word(b, i, Me.Word.of(x)))

def Of(n: U32, xs: Vs()) -> Mm.Buffer:
  Filled(xs, 0, Mm.Buffer{n, Tr.Tree.none{}, Tr.Tree.none{}})

# 1286: the operation 6 (move), both operands constants. They are 4 words after it, and d is 20
def Code() -> Vs():
  [1286, 4, 4, 20, 7, 0]

def W() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 0, Of(512, Nil{})), 3, Of(6, Code()))

# 1 at Run, 5 at Left, 0 at Pc, 1 at Fp, 4 at Alt, 1 at Sp, 8 at Two
def V() -> Vs():
  [1, 5, 0, 0, 1, 4, 1, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Vars(m: Maybe<&2, Me.St>) -> Vs():
  match m:
    case Some{Me.St{vs, _}}:
      vs
    case None{}:
      Nil{}

def Bufs(m: Maybe<&2, Me.St>) -> Mm.Buffers:
  match m:
    case Some{Me.St{_, u}}:
      u
    case None{}:
      Mm.Buffers{Tr.Tree.none{}}

def Run() -> Maybe<&2, Me.St>:
  Me.Code.run(Ma.Turn(), 0, 0, 0, V(), W())

def Z() -> S.Cpu:
  S.Cpu{0, 1, 4, 1, 0}

def Z1() -> S.Cpu:
  S.Cpu{4, 1, 4, 1, 0}

def zeros() -> Wh.Blank(1n, W()):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))

def read(+s: S.Space, h: Wh.Still(1n, 8n, s, V(), W(), Vars(Run()), Bufs(Run()))) -> {Some{7} == Some{0} : Maybe<&2, U32>}:
  ((_, ((_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (e, _))))))))))), _)), _) = h
  e

def from() -> Trk.From(8n, V(), Z()):
  ({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==}))

def turned() -> N.Turned(8n, V(), W(), Vars(Run()), Bufs(Run())):
  (({==}, Inl{(0, (1286, ({==}, ({==}, {==}))))}), {==})

def behind() -> S.Vars.cpu(Vars(Run()), Z1()):
  ({==}, ({==}, ({==}, ({==}, {==}))))

def says() -> Lss.Step.says(Trk.Act.turn{}, False{}, True{}, False{}, Ck.Rule.all(), 8n, Z(), W(), Z1(), Bufs(Run())):
  ({==}, (V(), (from(), ({==}, ({==}, {==})))))

def guarded(+s: S.Space) -> Wh.Guarded(1n, s, Ck.Rule.all(), V(), W(), Vars(Run())):
  ({==}, (1, ({==}, {==})))

def unlike(e: {Some{7} == Some{0} : Maybe<&2, U32>}) -> Empty:
  K.ft(Empty, Equal.cong(U32, Bool, x => U32.is_eq(x, 7), 7, 0, K.some.inj(U32, 7, 0, e)))

def no(+s: S.Space, w: Wh.Words.law()) -> Empty:
  unlike(read(s, w(1n)(8n)(Ck.Rule.all())(s)(True{})(False{})(Z())(Z1())(V())(Vars(Run()))(W())(Bufs(Run()))(from())(turned())(behind())(says())(zeros())(guarded(s))))

# TWO
# ---

# 1338: the operation 58 (set), both operands constants. d is 17
def W2() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 0, Of(512, Nil{})), 3, Of(6, [1338, 4, 4, 17, 7, 0]))

def Run2() -> Maybe<&2, Me.St>:
  Me.Code.run(Ma.Turn(), 0, 0, 0, V(), W2())

def turned2() -> N.Turned(8n, V(), W2(), Vars(Run2()), Bufs(Run2())):
  (({==}, Inl{(0, (1338, ({==}, ({==}, {==}))))}), {==})

def behind2() -> S.Vars.cpu(Vars(Run2()), Z1()):
  ({==}, ({==}, ({==}, ({==}, {==}))))

def says2() -> Lss.Step.says(Trk.Act.turn{}, False{}, True{}, False{}, Ck.Rule.all(), 8n, Z(), W2(), Z1(), Bufs(Run2())):
  ({==}, (V(), (from(), ({==}, ({==}, {==})))))

def guarded2(+s: S.Space) -> Wh.Guarded(0n, s, Ck.Rule.all(), V(), W2(), Vars(Run2())):
  ({==}, (1, ({==}, {==})))

def read2(+s: S.Space, h: Wh.Still(0n, 8n, s, V(), W2(), Vars(Run2()), Bufs(Run2()))) -> {Some{7} == Some{0} : Maybe<&2, U32>}:
  (_, (e, _)) = h
  e

def pages(+s: S.Space, w: Wh.Words.law()) -> Empty:
  unlike(read2(s, w(0n)(8n)(Ck.Rule.all())(s)(True{})(False{})(Z())(Z1())(V())(Vars(Run2()))(W2())(Bufs(Run2()))(from())(turned2())(behind2())(says2())(Unit{})(guarded2(s))))

# THREE
# -----

# 1335: the operation 55 (store). The address is 4, the value is 7, d is 0: so it stores the halves 1 and 2 of the memory, and 1 is the high half of the word that counts the watched frames
def W3() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 0, Of(512, Nil{})), 1, Of(16, Nil{})), 3, Of(8, [1335, 4, 6, 0, 4, 0, 7, 0]))

def S3() -> S.Space:
  S.Space{0n, 0n, 960n, 0n, Gc.Regs{0n, 0n, Nt.Wd.num{0n}, Nt.Wd.num{0n}, 0n, 0n, 0n, Nt.Wd.num{0n}}, S.Lay{Nil{}, Nil{}}}

def Run3() -> Maybe<&2, Me.St>:
  Me.Code.run(Ma.Turn(), 0, 0, 0, V(), W3())

def turned3() -> N.Turned(8n, V(), W3(), Vars(Run3()), Bufs(Run3())):
  (({==}, Inl{(0, (1335, ({==}, ({==}, {==}))))}), {==})

def behind3() -> S.Vars.cpu(Vars(Run3()), Z1()):
  ({==}, ({==}, ({==}, ({==}, {==}))))

def says3() -> Lss.Step.says(Trk.Act.turn{}, False{}, True{}, False{}, Ck.Rule.all(), 8n, Z(), W3(), Z1(), Bufs(Run3())):
  ({==}, (V(), (from(), ({==}, ({==}, {==})))))

def guarded3() -> Wh.Guarded(0n, S3(), Ck.Rule.all(), V(), W3(), Vars(Run3())):
  ({==}, (1, ({==}, {==})))

def either(h: Gc.Alt({Some{7} == Some{0} : Maybe<&2, U32>}, {Some{7} == Some{0} : Maybe<&2, U32>})) -> {Some{7} == Some{0} : Maybe<&2, U32>}:
  match h:
    case Inl{e}:
      e
    case Inr{e}:
      e

def read3(h: Wh.Still(0n, 8n, S3(), V(), W3(), Vars(Run3()), Bufs(Run3()))) -> {Some{7} == Some{0} : Maybe<&2, U32>}:
  ((_, (_, (_, e))), _) = h
  either(e)

def count(w: Wh.Words.law()) -> Empty:
  unlike(read3(w(0n)(8n)(Ck.Rule.all())(S3())(True{})(False{})(Z())(Z1())(V())(Vars(Run3()))(W3())(Bufs(Run3()))(from())(turned3())(behind3())(says3())(Unit{})(guarded3())))

# FOUR
# ----

# 1338: the operation 58 (set). The register 14, the end of the memory, gets 2. No word of 64 bits starts there
def W4() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 0, Of(512, Nil{})), 3, Of(6, [1338, 4, 4, 14, 2, 0]))

def Run4() -> Maybe<&2, Me.St>:
  Me.Code.run(Ma.Turn(), 0, 0, 0, V(), W4())

def turned4() -> N.Turned(8n, V(), W4(), Vars(Run4()), Bufs(Run4())):
  (({==}, Inl{(0, (1338, ({==}, ({==}, {==}))))}), {==})

def behind4() -> S.Vars.cpu(Vars(Run4()), Z1()):
  ({==}, ({==}, ({==}, ({==}, {==}))))

def says4() -> Lss.Step.says(Trk.Act.turn{}, False{}, True{}, False{}, Ck.Rule.all(), 8n, Z(), W4(), Z1(), Bufs(Run4())):
  ({==}, (V(), (from(), ({==}, ({==}, {==})))))

def guarded4(+s: S.Space) -> Wh.Guarded(0n, s, Ck.Rule.all(), V(), W4(), Vars(Run4())):
  ({==}, (1, ({==}, {==})))

def two(+x: U32, +e: {2 == x : U32}, h: {Ln.U32.fits(x, 3) == True{} : Bool}) -> {Ln.U32.fits(2, 3) == True{} : Bool}:
  %Equal.sym(U32, 2, x, e) : {Ln.U32.fits(_, 3) == True{} : Bool}
  h

def odd(+f: Nat, e: {Some{2} == Some{Cd.Low8(f)} : Maybe<&2, U32>}) -> Empty:
  K.ff(Empty, two(Cd.Low8(f), K.some.inj(U32, 2, Cd.Low8(f), e), Lt.fits.low8_3(f)))

def first4(h: Hp.Ex(Nat, f => Gc.And(Cc.Adr(Bufs(Run4()), 14n, f), Gc.And(Cc.Low(f), Gc.Le(0n, f))))) -> Empty:
  (+f, ((e, _), _)) = h
  odd(f, e)

def read4(+s: S.Space, h: Wh.Still(0n, 8n, s, V(), W4(), Vars(Run4()), Bufs(Run4()))) -> Empty:
  (_, (_, up)) = h
  first4(up(0n)(({==}, {==}))(({==}, {==})))

def end(+s: S.Space, w: Wh.Words.law()) -> Empty:
  read4(s, w(0n)(8n)(Ck.Rule.all())(s)(True{})(False{})(Z())(Z1())(V())(Vars(Run4()))(W4())(Bufs(Run4()))(from())(turned4())(behind4())(says4())(Unit{})(guarded4(s)))
