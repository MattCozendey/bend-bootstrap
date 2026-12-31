import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T
import ./decide_text.bend as D
import ./decides_text.bend as De
import ./work_start_text.bend as Ws
import ./work_start.bend as Wp
import ./board_text.bend as Bt
import ./still.bend as St

# The first lane at its place, after Owner.start, when its board gives it nothing
# ==============================================================================
#
# De.Rest of ./decides_text.bend. w: its own board; d: the word 17, what it does.

# STATEMENT. Work.start does nothing then: what the last entry is stays to see
def Rests() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+w: U32 -> @+d: U32 -> {V.Num(G.Board(G.V(G.Me()), G.K(0)), n, vs, bs) == Some{w} : Maybe<&2, U32>} -> {U32.and(w, 29) == 0 : U32} -> A.Areas.fine(Ws.Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Ws.Facts(s, 0, 0), Ws.Areas(links)), vs) ->
    V.All([V.Cell{1n, 17, A.Num{d}}], Ws.Areas(links), s, bs) -> {T.Code(De.Rest(), n, vs, bs) == T.Code(De.Last(), n, vs, bs) : Maybe<&2, Me.St>}

def rests() -> Rests():
  +vs => +bs => +links => +s => +n => +w => +d => +e => +z => +fi => +r => +ha => +al =>
    Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, De.Last(), n), T.Code(G.Work.start(), n, vs, bs), Some{Me.St{vs, bs}},
      Equal.trans(Maybe<&2, Me.St>, T.Code(G.Work.start(), n, vs, bs), T.Code(Ws.Second(), n, vs, bs), Some{Me.St{vs, bs}}, Wp.skips()(vs)(bs)(n)(w)(e)(z), Wp.owner()(vs)(bs)(links)(s)(n)(0)(0)(d)({==})(fi)(r)(ha)(al)))

# STATEMENT. A lane that waits for the host again has no turn: it is done. st: the stage
def Waits() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+n: U32 -> @+st: U32 -> Bt.Vars.has(vs, G.Stage(), st) -> Bt.Vars.has(vs, Ma.Run(), 0) -> Hp.Ex(U32, x => {V.Num(G.Reg(G.Reg.start()), n, vs, bs) == Some{x} : Maybe<&2, U32>}) -> {T.Code(De.Last(), n, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}

def Busy() -> Sh.Exp:
  Ma.And(Ma.Eq(G.V(G.Stage()), G.K(0)), Ma.And(G.V(Ma.Run()), Ma.Ne(G.Reg(G.Reg.start()), G.K(0))))

def Rest(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, a, _, _}:
      a
    case d:
      d

def last.is() -> {De.Last() == G.When(Busy(), Rest(De.Last())) : Sh.Code}:
  {==}

# no bit of 0
def nought(a: Bool, b: Bool) -> {U32.is_ne(U32.and(Me.Bit(a), U32.and(0, Me.Bit(b))), 0) == False{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def waits.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +st: U32, +hs: Bt.Vars.has(vs, G.Stage(), st), +hr: Bt.Vars.has(vs, Ma.Run(), 0), h: Hp.Ex(U32, x => {V.Num(G.Reg(G.Reg.start()), n, vs, bs) == Some{x} : Maybe<&2, U32>})) -> {T.Code(De.Last(), n, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}:
  match h:
    case (+x, +hx):
      %Equal.sym(Sh.Code, De.Last(), G.When(Busy(), Rest(De.Last())), last.is()) : {T.Code(_, n, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}
      Wp.when(Busy(), Rest(De.Last()), n, vs, bs, U32.and(Me.Bit(U32.is_eq(st, 0)), U32.and(0, Me.Bit(U32.is_ne(x, 0)))), False{},
        St.two(Sh.Bin.and{}, Ma.Eq(G.V(G.Stage()), G.K(0)), Ma.And(G.V(Ma.Run()), Ma.Ne(G.Reg(G.Reg.start()), G.K(0))), n, vs, bs, Me.Bit(U32.is_eq(st, 0)), U32.and(0, Me.Bit(U32.is_ne(x, 0))), St.two(Sh.Bin.eq{}, G.V(G.Stage()), G.K(0), n, vs, bs, st, 0, hs, {==}),
          St.two(Sh.Bin.and{}, G.V(Ma.Run()), Ma.Ne(G.Reg(G.Reg.start()), G.K(0)), n, vs, bs, 0, Me.Bit(U32.is_ne(x, 0)), hr, St.two(Sh.Bin.ne{}, G.Reg(G.Reg.start()), G.K(0), n, vs, bs, x, 0, hx, {==}))),
        nought(U32.is_eq(st, 0), U32.is_ne(x, 0)))

def waits() -> Waits():
  +vs => +bs => +n => +st => +hs => +hr => h => waits.of(vs, bs, n, st, hs, hr, h)
