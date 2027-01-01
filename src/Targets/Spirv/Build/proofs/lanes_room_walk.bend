# The room of a lane stays over the turns since its call
# ======================================================
#
# Room.law of ./lanes_room.bend from top to bottom. A turn of a lane that stays in its call, a turn with a mark and an answer of the host leave the registers that say where the space of the lane is. The end of the memory of the first lane may grow,
# and then it is the end of whole pages that the memory has. The two words that count the watched frames stay numbers.
#
#   Keeps       what one step of the walk leaves, from the buffers v to u
#   Star        so over j steps
#   Walk.law    PREMISE (STATE): each step of N.Since keeps. N.Within.go has to say Keeps of each of its steps, then this is an induction
#   Begin.law   PREMISE (MINE): at the call the lane has its space, and what the state adds behind the walk (notes, the other words of the slice) keeps it
#   Step.law    PREMISE (MINE): the lane has its space behind such steps (an induction over one step)
#   Done.law    PREMISE (MINE): and so it is Moved

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_room.bend as Ro

# One step
# --------

def Same(+b: U32, +i: U32, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  {Me.Read(u, b, i) == Me.Read(v, b, i) : Maybe<&2, U32>}

def Same.all(ps: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{+p, rest}:
      Gc.And(Same(0, p, v, u), Same.all(rest, v, u))

# it stays, or it is 0
def Zero(+b: U32, +i: U32, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.Alt(Same(b, i, v, u), {Me.Read(u, b, i) == Some{0} : Maybe<&2, U32>})

def Zero.all(ps: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{+p, rest}:
      Gc.And(Zero(0, p, v, u), Zero.all(rest, v, u))

# where the nursery and the old space start, the end of the room in the nursery, and where the first nursery starts
def Fixed() -> List<&2, U32>:
  [40, 41, 42, 43, 50, 51, 54, 55]

# the high halves of four registers, and the count of the gaps
def Zeros() -> List<&2, U32>:
  [17, 19, 21, 25, 44, 45]

# the end is that of p pages, which the memory has
def Paged(+u: Mm.Buffers) -> Data:
  Hp.Ex(U32, p => Hp.Ex(U32, n => Gc.And(Gc.And(S.Control.is(u, 28, U32.mul(p, 65536)), S.Control.is(u, 29, 0)), Gc.And(Gc.And(S.Yes(U32.is_lt(p, 65536)), Gc.Le(U32.to_nat(p), N.Pages.most())), Gc.And({W.Size(u, 1) == Some{n} : Maybe<&2, U32>}, S.Yes(U32.is_le(U32.mul(p, 16384), n)))))))

def Up(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, a => Hp.Ex(U32, b => Gc.And(S.Control.is(v, 28, a), Gc.And(S.Control.is(u, 28, b), S.Yes(U32.is_le(a, b))))))

def Sizes(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, a => Hp.Ex(U32, b => Gc.And({W.Size(v, 1) == Some{a} : Maybe<&2, U32>}, Gc.And({W.Size(u, 1) == Some{b} : Maybe<&2, U32>}, S.Yes(U32.is_le(a, b))))))

# the end of the memory, and where a result goes. Only the first lane gets memory. Only the program sets where a result goes, and it is a word of it
def Ends(l: Nat, +n: Lr.Nums, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Gc.And(Gc.And(Sizes(v, u), Gc.Alt(Gc.And(Same(0, 28, v, u), Same(0, 29, v, u)), Gc.And(Up(v, u), Paged(u)))), Gc.Alt(Gc.And(Same(0, 30, v, u), Same(0, 31, v, u)), Hp.Ex(Nt.Wd, x => Ls.Has(n, x, u, 0, 15n))))
    case 1n+_:
      Same.all([28, 29, 30, 31], v, u)

# a word of the memory is there as long as it was, and its high half stays or is 0
def Count(+i: U32, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Hp.Ex(U32, x => {Me.Read(u, 1, i) == Some{x} : Maybe<&2, U32>}), Zero(1, U32.add(i, 1), v, u))

# the two words that count, by the register of the first nursery: the word before the watched frames, and the last of those
def Counts(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, b => Gc.And(S.Control.is(v, 54, b), Gc.And(Count(U32.sub(U32.shrn(b, 2n), 1920), v, u), Count(U32.sub(U32.shrn(b, 2n), 2), v, u))))

# WHAT A STEP KEEPS
def Keeps(+l: Nat, +n: Lr.Nums, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Same.all(Fixed(), v, u), Zero.all(Zeros(), v, u)), Gc.And(Ends(l, n, v, u), Counts(v, u)))

def Star(j: Nat, +l: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match j:
    case 0n:
      {w == v : Mm.Buffers}
    case 1n+k:
      Hp.Ex(Mm.Buffers, u => Gc.And(Keeps(l, n, v, u), Star(k, l, n, u, w)))

# The space on the way
# --------------------

# as Ro.Moved. That the memory of the first lane has the end is known only when the end is new: the state says it of the last end, and of the memory of now
def On(+g: N.Prog, +l: Nat, +s: S.Space, +v: Mm.Buffers) -> Data:
  Hp.Ex(Nat, e => Hp.Ex(Nt.Wd, nx => Gc.And(Gc.And(Ro.Ends(l, s, e), Gc.Alt({e == N.Space.last(s) : Nat}, Paged(v))), Gc.And(N.Space.idle(N.Prog.nums(g), v, Ro.Grown(s, e, nx)), Ro.Counts(N.Prog.nums(g), v, s)))))

# a walk from the call to w, where the lane has its space at the call, and the words of v are those of w for it
def Walked(+g: N.Prog, +l: Nat, +s: S.Space, +v: Mm.Buffers) -> Data:
  Hp.Ex(Nat, j => Hp.Ex(S.Cpu, x => Hp.Ex(Mm.Buffers, u => Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, w => Hp.Ex(Bool, last => Hp.Ex(N.Halfs(), hs =>
    Gc.And(N.Since(j, l, g, x, u, z, w, last, hs), Gc.And(On(g, l, s, u), Keeps(l, N.Prog.nums(g), w, v))))))))))

# The premises
# ------------

# STATE: N.Within.go says Keeps of each step
def Walk.law() -> Type:
  @+j: Nat -> @+l: Nat -> @+g: N.Prog -> @+x: S.Cpu -> @+u: Mm.Buffers -> @+z: S.Cpu -> @+w: Mm.Buffers -> @+last: Bool -> @+hs: N.Halfs() -> N.Since(j, l, g, x, u, z, w, last, hs) -> Star(j, l, N.Prog.nums(g), u, w)

# MINE
def Begin.law() -> Type:
  @+g: N.Prog -> @+i: Maybe<&2, N.Far> -> @+l: Nat -> @+o: S.Own -> @+c: Ss.Call -> @+es: List<&2, S.Entry> -> @+cs: S.Cells -> @+s: S.Space -> @+v: Mm.Buffers -> S.Cells.fine(N.Prog.layout(g), cs) -> N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)) -> Ap.Of(N.Cells.lanes(cs), l, s) -> N.Lane.goes.far(i, g, l, Some{o}, c, es, cs, s, v) -> Walked(g, l, s, v)

# MINE
def Step.law() -> Type:
  @+j: Nat -> @+g: N.Prog -> @+l: Nat -> @+s: S.Space -> @+v: Mm.Buffers -> @+u: Mm.Buffers -> On(g, l, s, v) -> Star(j, l, N.Prog.nums(g), v, u) -> On(g, l, s, u)

# MINE
def Done.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+l: Nat -> @+cs: S.Cells -> @+s: S.Space -> @+bs: Mm.Buffers -> @+v: Mm.Buffers -> @+mo: U32 -> @+ck: Maybe<&2, Ss.Call> ->
    S.Cells.fine(N.Prog.layout(g), cs) -> N.Cells.real(N.Prog.layout(g), bs, cs) -> Ro.First.has(l, N.Memory.now(g, q, cs, bs, mo, ck)) -> S.View.of(bs, l, N.Prog.two(g), v) -> Ap.Of(N.Cells.lanes(cs), l, s) -> On(g, l, s, v) -> Ro.Moved(g, l, s, v)

# The law
# -------

def walked(walk: Walk.law(), step: Step.law(), step2: Step.law(), +g: N.Prog, +l: Nat, +s: S.Space, +v: Mm.Buffers, h: Walked(g, l, s, v)) -> On(g, l, s, v):
  (+j, (+x, (+u, (+z, (+w, (+last, (+hs, (+sn, (+o, +k))))))))) = h
  step2(1n)(g)(l)(s)(w)(v)(step(j)(g)(l)(s)(u)(w)(o)(walk(j)(l)(g)(x)(u)(z)(w)(last)(hs)(sn)))((v, (k, {==})))

def room(walk: Walk.law(), begin: Begin.law(), step: Step.law(), step2: Step.law(), done: Done.law()) -> Ro.Room.law():
  +g => +q => +i => +l => +o => +c => +es => +cs => +s => +bs => +v => +mo => +ck => +fi => +od => +re => +me => +vw => +of => +la =>
    done(g)(q)(l)(cs)(s)(bs)(v)(mo)(ck)(fi)(re)(me)(vw)(of)(walked(walk, step, step2, g, l, s, v, begin(g)(i)(l)(o)(c)(es)(cs)(s)(v)(fi)(od)(of)(la)))
