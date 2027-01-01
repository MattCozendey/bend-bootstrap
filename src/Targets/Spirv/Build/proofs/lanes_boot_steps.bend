# The start of a program, step by step
# ====================================
#
# For Boot.law of ./lanes_done_boot.bend. The program is at a Place of its start. Here says what is there. Each turn and each answer of the host goes from one place to the next one, and a dispatch may end between any two of them.
import Base
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/boot.bend as Bt
import ../../Link/proofs/boot_line.bend as Ln
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/state.bend as Sl
import ../group.bend as Bg
import ./lanes_boot.bend as Lb
import ./lanes_boots.bend as B
import ./lanes_control_zero.bend as Ze
import ./lanes_done_parts.bend as Dp
import ./lanes_now.bend as N
import ./lanes_solo.bend as So
import ./lanes_state.bend as S
import ./lanes_x2.bend as X
import ./lanes_x2_one.bend as O

def Dos() -> Data:
  List<&2, Ln.Do>

def Two(+z: X.Fixed) -> Nat:
  N.Prog.two(X.Fixed.g(z))

def Prog.top(g: N.Prog) -> Nat:
  match g:
    case N.Prog{_, _, _, top, _, _}:
      top

def Top(+z: X.Fixed) -> Nat:
  Prog.top(X.Fixed.g(z))

def Env(+z: X.Fixed) -> I.Env:
  Dp.Env(X.Fixed.g(z), X.Fixed.x(z), Nil{})

# the numbers of the link, as in Turn.out
def Nums(+z: X.Fixed) -> Re.Nums:
  I.Env.n(I.Env.at(Env(z), Lk.Fn.turn()))

def Free(+z: X.Fixed) -> Bool:
  B.Driver.free(X.Fixed.driver(z))

# The places
# ----------

# Skip: the first instruction, which goes over the table of the collector. Line: the steps ds come next, and s is known. Asked: the host has the question, and ds come behind it. Short: the end without memory comes next. Out: it is there
type Place is Data:
  Skip{}
  Line{ds: List<&2, Ln.Do>, s: Ln.State}
  Asked{b: Ln.Buf, req: U32, ds: List<&2, Ln.Do>, s: Ln.State}
  Short{}
  Out{}

def Steps(+z: X.Fixed) -> Dos():
  Lb.Steps(Lb.On(), Bg.Slice.pages(U32.from_nat(Top(z))), Bg.Slices.pages(U32.from_nat(Top(z))), True{})

# control has one page, and the registers are 0: also those that Count.zero of ./lanes_boots.bend reads, which the steps write later
def Start() -> Ln.State:
  Ln.State{1, 0, 0, 0, [Ln.Reg{26n, 0, 0}, Ln.Reg{22n, 0, 0}, Ln.Reg{23n, 0, 0}, Ln.Reg{24n, 0, 0}, Ln.Reg{20n, 0, 0}, Ln.Reg{27n, 0, 0}]}

def Place.status(p: Place) -> U32:
  match p:
    case Asked{_, _, _, _}:
      4
    case Out{}:
      5
    case _:
      0

# after the answer x
def Answered(+z: X.Fixed, +b: Ln.Buf, +req: U32, +s: Ln.State, +x: Maybe<&2, Nat>) -> Ln.State:
  Ln.State.grow(s, b, Sv.Spirv.grown(x, Ln.State.has(s, b), req, X.Fixed.most(z)))

def Line.next(+z: X.Fixed, ds: Dos(), +s: Ln.State) -> Place:
  match ds:
    case Nil{}:
      Line{Nil{}, s}
    case Con{Ln.Do.ask{b, req}, rest}:
      Asked{b, req, rest, s}
    case Con{Ln.Do.less{k, on}, rest}:
      Bool.pick(Place, U32.is_lt(Ln.State.ans(s), k), Bool.pick(Place, on, Line{Nil{}, s}, Short{}), Line{rest, s})
    case Con{Ln.Do.set{i, +x}, rest}:
      Line{rest, Ln.State.put(s, i, Re.Lo(Nums(z), x), Re.Hi(Nums(z), x))}
    case Con{Ln.Do.said{i}, rest}:
      Line{rest, Ln.State.put(s, i, Ln.State.ans(s), 0)}

def Place.next(+z: X.Fixed, p: Place) -> Place:
  match p:
    case Skip{}:
      Line{Steps(z), Start()}
    case Line{ds, +s}:
      Line.next(z, ds, s)
    case Asked{b, req, ds, s}:
      Asked{b, req, ds, s}
    case Short{}:
      Out{}
    case Out{}:
      Out{}

# What is there
# -------------

# n words of the buffer b are 0
def Blank.words(n: Nat, +v: Mm.Buffers, +b: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And({Me.Read(v, b, U32.from_nat(p)) == Some{0} : Maybe<&2, U32>}, Blank.words(p, v, b))

def Blank(+v: Mm.Buffers, +b: U32) -> Data:
  Gc.And(Ze.Whole(Mm.Buffers.at(v, b)), Hp.Ex(U32, n => Gc.And({W.Size(v, b) == Some{n} : Maybe<&2, U32>}, Blank.words(U32.to_nat(n), v, b))))

# the words 46 to 49, of the registers 23 and 24, may change between two dispatches (So.Near)
def Is.loose(+i: Nat) -> Bool:
  Nat.is_eq(i, 23n) || Nat.is_eq(i, 24n)

# as Held of ../../Link/proofs/boot_line.bend, but for those
def Regs(rs: List<&2, Ln.Reg>, +v: Mm.Buffers) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Ln.Reg{+i, +lo, +hi}, rest}:
      Gc.And(Gc.And({Nm.fits(Nu.n31(), i) == True{} : Bool}, Gc.And(Gc.Le(6n, i), Bool.pick(Data, Is.loose(i), Unit, W.Holds(v, 0, Sl.At(i), lo, hi)))), Regs(rest, v))

def Means(+s: Ln.State, +v: Mm.Buffers) -> Data:
  Gc.And(Ln.Sizes(s, v), Regs(Ln.State.rs(s), v))

# the steps end here
def Halts(+ds: Dos(), +s: Ln.State, +xs: Ln.Grants(), +ds2: Dos(), +s2: Ln.State) -> Data:
  Gc.And({xs == Nil{} : Ln.Grants()}, Gc.And({ds2 == ds : Dos()}, {s2 == s : Ln.State}))

# the steps from ds and s on come to ds2 and s2, with the answers xs as the driver gives them
def Goes(ds: Dos(), +z: X.Fixed, +s: Ln.State, +xs: Ln.Grants(), +ds2: Dos(), +s2: Ln.State) -> Data:
  match ds:
    case Nil{}:
      Halts(Nil{}, s, xs, ds2, s2)
    case Con{Ln.Do.ask{+b, +req}, +rest}:
      Gc.Alt(Halts(Con{Ln.Do.ask{b, req}, rest}, s, xs, ds2, s2), Hp.Ex(Maybe<&2, Nat>, x => Hp.Ex(Ln.Grants(), ys => Gc.And(Gc.And({xs == Con{x, ys} : Ln.Grants()}, B.Driver.gives(X.Fixed.driver(z), x)), Goes(rest, z, Answered(z, b, req, s, x), ys, ds2, s2)))))
    case Con{Ln.Do.less{+k, +on}, +rest}:
      Gc.Alt(Halts(Con{Ln.Do.less{k, on}, rest}, s, xs, ds2, s2),
        Gc.Alt(Gc.And(Gc.And({U32.is_lt(Ln.State.ans(s), k) == True{} : Bool}, {on == True{} : Bool}), Halts(Nil{}, s, xs, ds2, s2)),
          Gc.And({U32.is_lt(Ln.State.ans(s), k) == False{} : Bool}, Goes(rest, z, s, xs, ds2, s2))))
    case Con{Ln.Do.set{+i, +x}, +rest}:
      Gc.Alt(Halts(Con{Ln.Do.set{i, x}, rest}, s, xs, ds2, s2), Goes(rest, z, Ln.State.put(s, i, Re.Lo(Nums(z), x), Re.Hi(Nums(z), x)), xs, ds2, s2))
    case Con{Ln.Do.said{+i}, +rest}:
      Gc.Alt(Halts(Con{Ln.Do.said{i}, rest}, s, xs, ds2, s2), Goes(rest, z, Ln.State.put(s, i, Ln.State.ans(s), 0), xs, ds2, s2))

def Reached(+z: X.Fixed, +ds: Dos(), +s: Ln.State) -> Data:
  Hp.Ex(Ln.Grants(), xs => Goes(Steps(z), z, Start(), xs, ds, s))

# the lane is before the instructions js
def At(+z: X.Fixed, +js: List<&2, Cd.Instr>, +zc: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, pc => Hp.Ex(U32, kc => Gc.And({zc == S.Cpu{pc, 64, U32.from_nat(Fr.Alt(0n, Top(z), False{})), 0, 4294967295} : S.Cpu}, Bl.Block(js, Nums(z), v, pc, kc))))

def Narrow(+v: Mm.Buffers) -> Data:
  S.Control.is(v, G.Wait.wide(), 0)

# only behind the last step the word of the slices may be 1
def Line.narrow(ds: Dos(), +v: Mm.Buffers) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{_, _}:
      Narrow(v)

def Is.more(ds: Dos()) -> Data:
  match ds:
    case Nil{}:
      Empty
    case Con{_, _}:
      Unit

def Spot(+z: X.Fixed, p: Place, +zc: S.Cpu, +v: Mm.Buffers) -> Data:
  match p:
    case Skip{}:
      Gc.And({zc == S.Cpu{0, 64, U32.from_nat(Fr.Alt(0n, Top(z), False{})), 0, 4294967295} : S.Cpu}, Gc.And(Narrow(v), Gc.And(S.Control.is(v, 4, 0), Means(Start(), v))))
    case Line{+ds, +s}:
      Gc.And(At(z, Ln.Lines(ds), zc, v), Gc.And(Line.narrow(ds, v), Gc.And(Gc.And(S.Control.is(v, 4, Ln.State.ans(s)), Means(s, v)), Reached(z, ds, s))))
    case Asked{+b, +req, +ds, +s}:
      Gc.And(At(z, Ln.Lines(ds), zc, v), Gc.And(Gc.And(Narrow(v), Is.more(ds)), Gc.And(Gc.And(B.Asked(v, Ln.Buf.number(b), req), Means(s, v)), Reached(z, Con{Ln.Do.ask{b, req}, ds}, s))))
    case Short{}:
      Gc.And(At(z, [Bt.Stop5Instr()], zc, v), Gc.And(Narrow(v), {Free(z) == False{} : Bool}))
    case Out{}:
      Gc.And(Narrow(v), {Free(z) == False{} : Bool})

# control may be shorter than one slice, so the word i behind the machine need not be there. When it is there, it is 0
def Nought(x: Maybe<&2, U32>) -> Data:
  match x:
    case None{}:
      Unit
    case Some{y}:
      {y == 0 : U32}

def Clear(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(Nought(S.Link(v, two, G.At.mode())), Gc.And(Nought(S.Link(v, two, G.At.follow())), Nought(S.Link(v, two, G.At.copy()))))

# at each place: the program, and buffers that nobody has written yet
def Common(+z: X.Fixed, +q: U32, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Control.is(v, 0, q), Gc.And(S.Control.is(v, 1, 0), S.Control.is(v, 5, 0))), Gc.And(Gc.And({Mm.Buffers.at(v, 3) == Mm.Buffers.at(Sv.Spirv.first(O.Fixed.code(z)), 3) : Maybe<&2, Mm.Buffer>}, Gc.And(Blank(v, 1), Blank(v, 2))),
    Gc.And(Gc.And(Clear(Two(z), v), Gc.And(Ze.Zeros(v), Lo.Big(v))), So.Early.count(v))))

def Here(+z: X.Fixed, +p: Place, +zc: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Common(z, Place.status(p), v), S.Placed(zc)), Spot(z, p, zc, v))
