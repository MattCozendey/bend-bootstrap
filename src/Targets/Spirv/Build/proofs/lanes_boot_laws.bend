# The laws of the steps of the start
# ==================================
#
# What Boot.law of ./lanes_done_boot.bend needs of each place of ./lanes_boot_steps.bend. All are open
import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/boot_line.bend as Ln
import ./lanes_boot_steps.bend as Bs
import ./lanes_boots.bend as B
import ./lanes_control_zero.bend as Ze
import ./lanes_done_boot.bend as Db
import ./lanes_solo.bend as So
import ./lanes_state.bend as S
import ./lanes_x2.bend as X
import ./lanes_x2_one.bend as O

def Two(+z: X.Fixed) -> Nat:
  Bs.Two(z)

# Between two dispatches
# ----------------------

# So.Early.near for buffers that have nothing behind the end of control
def Near(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(So.Near(True{}, two, v, u), Gc.And(Ze.Zeros(u), Ze.Whole(Mm.Buffers.at(u, 1)))), {Me.Read(v, 0, 1) == Me.Read(u, 0, 1) : Maybe<&2, U32>})

# MINE: the place stays
# STATE: GAP 2 of handover/gaps/BOOT.txt. Early.near is to say it, as it does of control
def Behind.law() -> Type:
  @+two: Nat -> @+v: Mm.Buffers -> @+u: Mm.Buffers -> So.Early.near(two, v, u) -> Ze.Zeros(v) -> Ze.Whole(Mm.Buffers.at(v, 1)) -> Near(two, v, u)

def behind.of(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, en: So.Early.near(two, v, u), +z: Ze.Zeros(v), +w: Ze.Whole(Mm.Buffers.at(v, 1))) -> Near(two, v, u):
  (Tuple{+ne, +e1}, (f, g)) = en
  ((ne, (f(z), g(w))), e1)

# LAW: Behind.law
def behind() -> Behind.law():
  +two => +v => +u => en => z => w => behind.of(two, v, u, en, z, w)

def Move.law() -> Type:
  @+z: X.Fixed -> X.Fixed.fine(z) -> @+p: Bs.Place -> @+zc: S.Cpu -> @+v: Mm.Buffers -> @+u: Mm.Buffers -> Bs.Here(z, p, zc, v) -> Near(Two(z), v, u) -> Bs.Here(z, p, zc, u)

# A turn
# ------

# a turn from p comes to the next place
def Turned(+z: X.Fixed, +q: Bs.Place, +vs: B.Vars(), +i: U32, +u: Mm.Buffers) -> Data:
  Hp.Ex(B.Vars(), ws => Hp.Ex(S.Cpu, y => Hp.Ex(Mm.Buffers, w => Gc.And(Gc.And({Me.Code.run(Ma.Turn(), 0, 0, 0, vs, u) == Some{Me.St{ws, w}} : Maybe<&2, Me.St>}, B.Ran(ws, Two(z), y, i, Bs.Place.status(q))),
    Gc.And(Gc.And(So.Behind.same(Two(z), u, w), So.Five(u, w)), Bs.Here(z, q, y, w))))))

def Turns(+z: X.Fixed, +p: Bs.Place) -> Type:
  X.Fixed.fine(z) -> @+zc: S.Cpu -> @+u: Mm.Buffers -> Bs.Here(z, p, zc, u) -> @+i: U32 -> @+vs: B.Vars() -> B.Runs(vs, Two(z), zc, i) -> Turned(z, Bs.Place.next(z, p), vs, i, u)

# MINE
def Skip.law() -> Type:
  @+z: X.Fixed -> Turns(z, Bs.Skip{})

# MINE: each step of the line is a turn
def Line.law() -> Type:
  @+z: X.Fixed -> @+d: Ln.Do -> @+ds: Bs.Dos() -> @+s: Ln.State -> Turns(z, Bs.Line{Con{d, ds}, s})

# MINE: the end without memory
def Short.law() -> Type:
  @+z: X.Fixed -> Turns(z, Bs.Short{})

# An answer
# ---------

# MINE: the host gives pages or refuses, and the line goes on with what it says
def Answer.law() -> Type:
  @+z: X.Fixed -> X.Fixed.fine(z) -> @+b: Ln.Buf -> @+req: U32 -> @+ds: Bs.Dos() -> @+s: Ln.State -> @+zc: S.Cpu -> @+u: Mm.Buffers -> Bs.Here(z, Bs.Asked{b, req, ds, s}, zc, u) -> @+x: Maybe<&2, Nat> -> B.Driver.gives(X.Fixed.driver(z), x) ->
    Hp.Ex(U32, a => Hp.Ex(U32, n => Hp.Ex(Mm.Buffers, w => Gc.And(Gc.And(Gc.And({U32.is_lt(a, 3) == True{} : Bool}, B.Asked(u, a, n)), Gc.And({Sv.Spirv.grow(u, a, n, x, X.Fixed.most(z)) == Some{w} : Maybe<&2, Mm.Buffers>}, B.Count.zero(w))), Bs.Here(z, Bs.Line{ds, Bs.Answered(z, b, req, s, x)}, zc, B.Served(w))))))

# The ends
# --------

# what Begins of ./lanes_solo.bend asks of the buffers
def Ready(+z: X.Fixed, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(B.Count.zero(v), So.Sliced(Two(z), v)), B.Memory(v))

# MINE: behind the last step the heap is there, and control has the slices of all lanes or the word says no
def Ends.law() -> Type:
  @+z: X.Fixed -> X.Fixed.fine(z) -> @+s: Ln.State -> @+zc: S.Cpu -> @+v: Mm.Buffers -> Bs.Here(z, Bs.Line{Nil{}, s}, zc, v) ->
    Either<Db.Alone(z, zc, v), (Ready(z, v) & (@+w: Mm.Buffers -> S.View.of(v, 0n, Two(z), w) -> Db.Begun(z, zc, w, w)))>

# MINE: the first buffers, in the round of the first dispatch
def First.law() -> Type:
  @+z: X.Fixed -> X.Fixed.fine(z) -> @+n: Nat -> Hp.Ex(S.Cpu, zc => Gc.And(Bs.Here(z, Bs.Skip{}, zc, Md.Ready(Sv.Spirv.first(O.Fixed.code(z)), n)),
    Gc.And(X.Wakes(True{}, zc, Two(z), Md.Ready(Sv.Spirv.first(O.Fixed.code(z)), n)), X.Blanks(True{}, X.Fixed.g(z), Md.Ready(Sv.Spirv.first(O.Fixed.code(z)), n)))))
