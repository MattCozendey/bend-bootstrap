# The pass goes on from the state behind the operation
# ====================================================
#
# The first half of Behind.law of ./lanes_lane_call.bend, for each jump: when the parts of the turn have an end (the head, the operation with its mark, Before, the operation again), the whole pass is After.code from the state Behind.
# It is about the code alone: nothing is asked of the memory or of the program. All runs are those of the slice, for any lane n.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/passes.bend as Pa
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_state.bend as S
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_turn_last.bend as Tl
import ./lanes_value_met.bend as Vm

def End() -> Data:
  Maybe<&2, Me.St>

def Vs() -> Data:
  List<&2, U32>

def Run(c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> End():
  Me.Code.run(c, n, 0, 0, vs, bs)

def Then(m: End(), +d: Sh.Code, +n: U32) -> End():
  Me.St.then(m, vs => bs => Me.Code.run(d, n, 0, 0, vs, bs))

def Slice(c: Sh.Code) -> Sh.Code:
  G.Group.slice(c)

def Two(a: Sh.Code, b: Sh.Code) -> Sh.Code:
  Sh.Code.if{Sh.Exp.k{1}, a, Sh.Code.end{}, b}

# Parts of a run
# --------------

def then.end(m: End(), +n: U32) -> {Then(m, Sh.Code.end{}, n) == m : End()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{+vs, +bs}}:
      {==}

def two(m: End(), +a: Sh.Code, +b: Sh.Code, +n: U32) -> {Then(m, Two(a, b), n) == Then(Then(m, a, n), b, n) : End()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{+vs, +bs}}:
      {==}

def asked(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +z: U32, +e: {Me.Exp.eval(t, n, vs, bs) == Some{z} : Maybe<&2, U32>}, +y: {U32.is_ne(z, 0) == True{} : Bool}) -> {Run(Sh.Code.if{t, a, b, d}, n, vs, bs) == Then(Run(a, n, vs, bs), d, n) : End()}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, bs), Some{z}, e) : {Maybe.bind(&2, U32, Me.St, _, x => Then(Bool.pick(End(), U32.is_ne(x, 0), Run(a, n, vs, bs), Run(b, n, vs, bs)), d, n)) == Then(Run(a, n, vs, bs), d, n) : End()}
  %Equal.sym(Bool, U32.is_ne(z, 0), True{}, y) : {Then(Bool.pick(End(), _, Run(a, n, vs, bs), Run(b, n, vs, bs)), d, n) == Then(Run(a, n, vs, bs), d, n) : End()}
  {==}

def other(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +z: U32, +e: {Me.Exp.eval(t, n, vs, bs) == Some{z} : Maybe<&2, U32>}, +y: {U32.is_ne(z, 0) == False{} : Bool}) -> {Run(Sh.Code.if{t, a, b, d}, n, vs, bs) == Then(Run(b, n, vs, bs), d, n) : End()}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, bs), Some{z}, e) : {Maybe.bind(&2, U32, Me.St, _, x => Then(Bool.pick(End(), U32.is_ne(x, 0), Run(a, n, vs, bs), Run(b, n, vs, bs)), d, n)) == Then(Run(b, n, vs, bs), d, n) : End()}
  %Equal.sym(Bool, U32.is_ne(z, 0), False{}, y) : {Then(Bool.pick(End(), _, Run(a, n, vs, bs), Run(b, n, vs, bs)), d, n) == Then(Run(b, n, vs, bs), d, n) : End()}
  {==}

# a line of sets and tests
def is_line(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      is_line(d)
    case Sh.Code.if{_, _, _, d}:
      is_line(d)
    case Sh.Code.put{_, _, _, _}:
      False{}
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

def Joins(+c: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  {Run(Ks.Seq(c, d), n, vs, bs) == Then(Run(c, n, vs, bs), d, n) : End()}

def line.set(m: Maybe<&2, U32>, +w: U32, +c: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, r: @+x: U32 -> Joins(c, d, n, Me.With(U32, vs, w, 0, x), bs)) ->
  {Maybe.bind(&2, U32, Me.St, m, x => Run(Ks.Seq(c, d), n, Me.With(U32, vs, w, 0, x), bs)) == Then(Maybe.bind(&2, U32, Me.St, m, x => Run(c, n, Me.With(U32, vs, w, 0, x), bs)), d, n) : End()}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      r(x)

def line.then(m: End(), +c: Sh.Code, +d: Sh.Code, +n: U32, r: @+vs: Vs() -> @+bs: Mm.Buffers -> Joins(c, d, n, vs, bs)) -> {Then(m, Ks.Seq(c, d), n) == Then(Then(m, c, n), d, n) : End()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{+vs, +bs}}:
      r(vs)(bs)

def line.if(m: Maybe<&2, U32>, +a: Sh.Code, +b: Sh.Code, +c: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, r: @+us: Vs() -> @+cs: Mm.Buffers -> Joins(c, d, n, us, cs)) ->
  {Maybe.bind(&2, U32, Me.St, m, x => Then(Bool.pick(End(), U32.is_ne(x, 0), Run(a, n, vs, bs), Run(b, n, vs, bs)), Ks.Seq(c, d), n)) == Then(Maybe.bind(&2, U32, Me.St, m, x => Then(Bool.pick(End(), U32.is_ne(x, 0), Run(a, n, vs, bs), Run(b, n, vs, bs)), c, n)), d, n) : End()}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      line.then(Bool.pick(End(), U32.is_ne(x, 0), Run(a, n, vs, bs), Run(b, n, vs, bs)), c, d, n, r)

def line(c: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ok: {is_line(c) == True{} : Bool}) -> Joins(c, d, n, vs, bs):
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+w, +e, +c2}:
      line.set(Me.Exp.eval(e, n, vs, bs), w, c2, d, n, vs, bs, x => line(c2, d, n, Me.With(U32, vs, w, 0, x), bs, ok))
    case Sh.Code.if{+t, +a, +b, +c2}:
      line.if(Me.Exp.eval(t, n, vs, bs), a, b, c2, d, n, vs, bs, us => cs => line(c2, d, n, us, cs, ok))
    case Sh.Code.put{+b, +at, +e, +c2}:
      K.ff(Joins(Sh.Code.put{b, at, e, c2}, d, n, vs, bs), ok)
    case Sh.Code.switch{+e, +a, +c2}:
      K.ff(Joins(Sh.Code.switch{e, a, c2}, d, n, vs, bs), ok)
    case Sh.Code.case{+a, +c2}:
      K.ff(Joins(Sh.Code.case{a, c2}, d, n, vs, bs), ok)

# The parts of the turn
# ---------------------

def Ends() -> Sh.Code:
  Ma.Tested(Ks.Turn.tail())

def Late() -> Sh.Code:
  G.Top.late()

def Jumps() -> Sh.Code:
  G.Jumps()

def Rest() -> Sh.Code:
  G.Seq(G.When(Ma.Join(G.V(G.Goes()), G.V(G.Again())), G.Seq(G.When(G.V(G.Goes()), Jumps()), Late())), Ends())

def Switch() -> Sh.Code:
  Sh.Code.switch{Ma.And(G.V(Ma.Code()), G.K(127)), G.Group.cases(Ma.Ops.all()), Rest()}

def turn.parts() -> {Slice(G.Group.turn()) == Ks.Seq(Slice(L.Fetch.code()), Slice(Switch())) : Sh.Code}:
  {==}

# a pass with a turn
def pass.turn(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +st: S.Vars.has(vs, G.Stage(), 0)) -> {Run(Pa.Pass(), n, vs, bs) == Run(Slice(G.Group.turn()), n, vs, bs) : End()}:
  Equal.trans(End(), Run(Pa.Pass(), n, vs, bs), Then(Run(Slice(G.Group.turn()), n, vs, bs), Sh.Code.end{}, n), Run(Slice(G.Group.turn()), n, vs, bs),
    other(G.V(G.Stage()), Slice(Sh.Code.if{Ma.Lt(G.V(G.Stage()), G.K(9)), G.Board.pass(), Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(9)), G.Group.decide(), Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(12)), G.Learn.pass(), G.Park.pass(), Ma.End()}, Ma.End()}, Ma.End()}), Slice(G.Group.turn()), Sh.Code.end{}, n, vs, bs, 0, st, {==}),
    then.end(Run(Slice(G.Group.turn()), n, vs, bs), n))

# the three operations
type Jump is Data:
  Jump.one{}
  Jump.two{}
  Jump.goto{}

def Jump.op(o: Jump) -> Ma.Op:
  match o:
    case Jump.one{}:
      Ma.Op.jump_one{}
    case Jump.two{}:
      Ma.Op.jump_two{}
    case Jump.goto{}:
      Ma.Op.goto_one{}

def Op(+o: Jump) -> Sh.Code:
  G.Group.op(Jump.op(o))

def Number(+o: Jump) -> U32:
  Ma.Op.number(Jump.op(o))

# the switch comes to it
def cases(o: Jump, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> {Me.Code.run(Slice(G.Group.cases(Ma.Ops.all())), n, Number(o), 0, vs, bs) == Run(Slice(Op(o)), n, vs, bs) : End()}:
  match o:
    case Jump.one{}:
      {==}
    case Jump.two{}:
      {==}
    case Jump.goto{}:
      {==}

def Which() -> Sh.Exp:
  Ma.And(G.V(Ma.Code()), G.K(127))

def switched(+o: Jump, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +e: {Me.Exp.eval(Which(), n, vs, bs) == Some{Number(o)} : Maybe<&2, U32>}) -> {Run(Slice(Switch()), n, vs, bs) == Then(Run(Slice(Op(o)), n, vs, bs), Slice(Rest()), n) : End()}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Which(), n, vs, bs), Some{Number(o)}, e) :
    {Maybe.bind(&2, U32, Me.St, _, x => Then(Me.Code.run(Slice(G.Group.cases(Ma.Ops.all())), n, x, 0, vs, bs), Slice(Rest()), n)) == Then(Run(Slice(Op(o)), n, vs, bs), Slice(Rest()), n) : End()}
  %Equal.sym(End(), Me.Code.run(Slice(G.Group.cases(Ma.Ops.all())), n, Number(o), 0, vs, bs), Run(Slice(Op(o)), n, vs, bs), cases(o, n, vs, bs)) : {Then(_, Slice(Rest()), n) == Then(Run(Slice(Op(o)), n, vs, bs), Slice(Rest()), n) : End()}
  {==}

# Jumps
# -----

def Quiet() -> Sh.Exp:
  Ma.Eq(G.Changed(), G.K(0))

def Does.op() -> Sh.Code:
  Sh.Code.if{G.Op.is(Ma.Op.goto_one{}), Ma.Op.code(Ma.Op.goto_one{}), Sh.Code.if{L.Op.exp(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_two{}), Ma.End()}, Ma.End()}

def Due() -> Sh.Code:
  Lc.Due.code()

def Clear() -> Sh.Code:
  Lc.Clear.code()

# behind Before
def Middle() -> Sh.Code:
  G.Seq(G.When(Quiet(), G.Seq(Does.op(), Due())), Clear())

def jumps(+n: U32, +vs: Vs(), +bs: Mm.Buffers) -> {Run(Slice(Jumps()), n, vs, bs) == Then(Run(Slice(L.Before.code()), n, vs, bs), Slice(Middle()), n) : End()}:
  {==}

# the operation, which has an end
def op.ends(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +z: U32, +x: Me.St, +e: {Me.Exp.eval(Quiet(), n, vs, bs) == Some{z} : Maybe<&2, U32>}, +y: {U32.is_ne(z, 0) == True{} : Bool}, +h: {Run(Slice(L.Op.code()), n, vs, bs) == Some{x} : End()}) -> {Run(Slice(Does.op()), n, vs, bs) == Some{x} : End()}:
  Equal.trans(End(), Run(Slice(Does.op()), n, vs, bs), Then(Run(Slice(Does.op()), n, vs, bs), Sh.Code.end{}, n), Some{x}, Equal.sym(End(), Then(Run(Slice(Does.op()), n, vs, bs), Sh.Code.end{}, n), Run(Slice(Does.op()), n, vs, bs), then.end(Run(Slice(Does.op()), n, vs, bs), n)),
    Equal.trans(End(), Then(Run(Slice(Does.op()), n, vs, bs), Sh.Code.end{}, n), Run(Slice(L.Op.code()), n, vs, bs), Some{x}, Equal.sym(End(), Run(Slice(L.Op.code()), n, vs, bs), Then(Run(Slice(Does.op()), n, vs, bs), Sh.Code.end{}, n), asked(Quiet(), Slice(Does.op()), Sh.Code.end{}, Sh.Code.end{}, n, vs, bs, z, e, y)), h))

def Ran(c: Sh.Code, +n: U32, +x: Me.St) -> End():
  Run(Slice(c), n, C.St.vs(x), C.St.bs(x))

def middle(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +z: U32, us: Vs(), cs: Mm.Buffers, +e: {Me.Exp.eval(Quiet(), n, vs, bs) == Some{z} : Maybe<&2, U32>}, +y: {U32.is_ne(z, 0) == True{} : Bool}, +h: {Run(Slice(L.Op.code()), n, vs, bs) == Some{Me.St{us, cs}} : End()}) ->
  {Run(Slice(Middle()), n, vs, bs) == Then(Then(Run(Slice(Due()), n, us, cs), Sh.Code.end{}, n), Slice(Clear()), n) : End()}:
  %Equal.sym(End(), Run(Slice(G.When(Quiet(), G.Seq(Does.op(), Due()))), n, vs, bs), Then(Run(Slice(G.Seq(Does.op(), Due())), n, vs, bs), Sh.Code.end{}, n), asked(Quiet(), Slice(G.Seq(Does.op(), Due())), Sh.Code.end{}, Sh.Code.end{}, n, vs, bs, z, e, y)) :
    {Then(_, Slice(Clear()), n) == Then(Then(Run(Slice(Due()), n, us, cs), Sh.Code.end{}, n), Slice(Clear()), n) : End()}
  %Equal.sym(End(), Run(Slice(Does.op()), n, vs, bs), Some{Me.St{us, cs}}, op.ends(n, vs, bs, z, Me.St{us, cs}, e, y, h)) :
    {Then(Then(Then(_, Slice(Due()), n), Sh.Code.end{}, n), Slice(Clear()), n) == Then(Then(Run(Slice(Due()), n, us, cs), Sh.Code.end{}, n), Slice(Clear()), n) : End()}
  {==}

# The whole pass
# --------------

# what is left after Jumps
def tail.last(m: End(), +n: U32) -> {Then(Then(m, Sh.Code.end{}, n), Slice(Ends()), n) == Then(m, Slice(Ends()), n) : End()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{+vs, +bs}}:
      {==}

def tail.clear(m: End(), +n: U32) -> {Then(Then(Then(Then(m, Sh.Code.end{}, n), Slice(Late()), n), Sh.Code.end{}, n), Slice(Ends()), n) == Then(m, Slice(Lc.Tail.code()), n) : End()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{+vs, +bs}}:
      tail.last(Run(Slice(Late()), n, vs, bs), n)

def tail.due(m: End(), +n: U32) -> {Then(Then(Then(Then(Then(Then(m, Sh.Code.end{}, n), Slice(Clear()), n), Sh.Code.end{}, n), Slice(Late()), n), Sh.Code.end{}, n), Slice(Ends()), n) == Then(m, Slice(Lc.Quiet.code()), n) : End()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{+vs, +bs}}:
      tail.clear(Run(Slice(Clear()), n, vs, bs), n)

def both(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +g: U32, +a: U32, +hg: S.Vars.has(vs, G.Goes(), g), +ha: S.Vars.has(vs, G.Again(), a)) -> {Me.Exp.eval(Ma.Join(G.V(G.Goes()), G.V(G.Again())), n, vs, bs) == Some{U32.or(g, a)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Goes(), 0), Some{g}, hg) : {Maybe.bind(&2, U32, U32, _, x => Maybe.bind(&2, U32, U32, Me.At(U32, vs, G.Again(), 0), y => Me.Bin.eval(Sh.Bin.or{}, x, y))) == Some{U32.or(g, a)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Again(), 0), Some{a}, ha) : {Maybe.bind(&2, U32, U32, _, y => Me.Bin.eval(Sh.Bin.or{}, g, y)) == Some{U32.or(g, a)} : Maybe<&2, U32>}
  {==}

# after the operation, with its mark g
def rest(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +g: U32, +a: U32, +m: End(), +hg: S.Vars.has(vs, G.Goes(), g), +ha: S.Vars.has(vs, G.Again(), a), +y1: {U32.is_ne(g, 0) == True{} : Bool}, +y2: {U32.is_ne(U32.or(g, a), 0) == True{} : Bool}, +j: {Run(Slice(Jumps()), n, vs, bs) == m : End()}) ->
  {Run(Slice(Rest()), n, vs, bs) == Then(Then(Then(Then(m, Sh.Code.end{}, n), Slice(Late()), n), Sh.Code.end{}, n), Slice(Ends()), n) : End()}:
  +t1 = {Ma.Join(G.V(G.Goes()), G.V(G.Again())) : Sh.Exp}
  +body = {G.Seq(G.When(G.V(G.Goes()), Jumps()), Late()) : Sh.Code}
  %Equal.sym(End(), Run(Slice(G.When(t1, body)), n, vs, bs), Then(Run(Slice(body), n, vs, bs), Sh.Code.end{}, n), asked(t1, Slice(body), Sh.Code.end{}, Sh.Code.end{}, n, vs, bs, U32.or(g, a), both(n, vs, bs, g, a, hg, ha), y2)) :
    {Then(_, Slice(Ends()), n) == Then(Then(Then(Then(m, Sh.Code.end{}, n), Slice(Late()), n), Sh.Code.end{}, n), Slice(Ends()), n) : End()}
  %Equal.sym(End(), Run(Slice(G.When(G.V(G.Goes()), Jumps())), n, vs, bs), Then(Run(Slice(Jumps()), n, vs, bs), Sh.Code.end{}, n), asked(G.V(G.Goes()), Slice(Jumps()), Sh.Code.end{}, Sh.Code.end{}, n, vs, bs, g, hg, y1)) :
    {Then(Then(Then(_, Slice(Late()), n), Sh.Code.end{}, n), Slice(Ends()), n) == Then(Then(Then(Then(m, Sh.Code.end{}, n), Slice(Late()), n), Sh.Code.end{}, n), Slice(Ends()), n) : End()}
  %Equal.sym(End(), Run(Slice(Jumps()), n, vs, bs), m, j) : {Then(Then(Then(Then(_, Sh.Code.end{}, n), Slice(Late()), n), Sh.Code.end{}, n), Slice(Ends()), n) == Then(Then(Then(Then(m, Sh.Code.end{}, n), Slice(Late()), n), Sh.Code.end{}, n), Slice(Ends()), n) : End()}
  {==}

# WHAT THE OWNER OF A JUMP SHOWS OF THE CODE: x where the pass begins, x1 behind the head, x2 behind the operation with its mark, x3 behind Before, x4 behind the operation again
def Steps(+o: Jump, +n: U32, +x: Me.St, +x1: Me.St, +x2: Me.St, +x3: Me.St, +x4: Me.St) -> Data:
  Gc.And(Gc.And({L.Does(L.Fetch.code(), n, x) == Some{x1} : End()}, Gc.And({L.Does(Op(o), n, x1) == Some{x2} : End()}, Gc.And({L.Does(L.Before.code(), n, x2) == Some{x3} : End()}, {L.Does(L.Op.code(), n, x3) == Some{x4} : End()}))),
    Gc.And(Gc.And(L.Var(x, G.Stage(), 0), {Me.Exp.eval(Which(), n, C.St.vs(x1), C.St.bs(x1)) == Some{Number(o)} : Maybe<&2, U32>}),
      Gc.And(Hp.Ex(U32, g => Gc.And(L.Var(x2, G.Goes(), g), {U32.is_ne(g, 0) == True{} : Bool})), Gc.And(Hp.Ex(U32, a => L.Var(x2, G.Again(), a)), {Me.Exp.eval(Quiet(), n, C.St.vs(x3), C.St.bs(x3)) == Some{1} : Maybe<&2, U32>}))))

def not.false(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def or.not(+g: U32, +a: U32, +y: {U32.is_ne(g, 0) == True{} : Bool}) -> {U32.is_ne(U32.or(g, a), 0) == True{} : Bool}:
  Equal.cong(Bool, Bool, b => Bool.not(b), U32.is_eq(U32.or(g, a), 0), False{}, Vm.some.x(g, a, not.false(U32.is_eq(g, 0), y)))

def st(x: Me.St) -> {Me.St{C.St.vs(x), C.St.bs(x)} == x : Me.St}:
  match x:
    case Me.St{_, _}:
      {==}

def chain(+o: Jump, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +vs1: Vs(), +b1: Mm.Buffers, +vs2: Vs(), +b2: Mm.Buffers, +vs3: Vs(), +b3: Mm.Buffers, +vs4: Vs(), +b4: Mm.Buffers, +g: U32, +a: U32,
  +r1: {Run(Slice(L.Fetch.code()), n, vs, bs) == Some{Me.St{vs1, b1}} : End()}, +r2: {Run(Slice(Op(o)), n, vs1, b1) == Some{Me.St{vs2, b2}} : End()}, +r3: {Run(Slice(L.Before.code()), n, vs2, b2) == Some{Me.St{vs3, b3}} : End()}, +r4: {Run(Slice(L.Op.code()), n, vs3, b3) == Some{Me.St{vs4, b4}} : End()},
  +s0: S.Vars.has(vs, G.Stage(), 0), +kd: {Me.Exp.eval(Which(), n, vs1, b1) == Some{Number(o)} : Maybe<&2, U32>}, +hg: S.Vars.has(vs2, G.Goes(), g), +yg: {U32.is_ne(g, 0) == True{} : Bool}, +ha: S.Vars.has(vs2, G.Again(), a), +q: {Me.Exp.eval(Quiet(), n, vs3, b3) == Some{1} : Maybe<&2, U32>}) ->
  {Run(Pa.Pass(), n, vs, bs) == Run(Slice(Lc.After.code()), n, vs4, b4) : End()}:
  +m4 = {Run(Slice(Due()), n, vs4, b4) : End()}
  +m = {Then(Then(m4, Sh.Code.end{}, n), Slice(Clear()), n) : End()}
  +jm = {Equal.trans(End(), Run(Slice(Jumps()), n, vs2, b2), Run(Slice(Middle()), n, vs3, b3), m, (%Equal.sym(End(), Run(Slice(L.Before.code()), n, vs2, b2), Some{Me.St{vs3, b3}}, r3) : {Then(_, Slice(Middle()), n) == Run(Slice(Middle()), n, vs3, b3) : End()}; {==}),
    middle(n, vs3, b3, 1, vs4, b4, q, {==}, r4)) : {Run(Slice(Jumps()), n, vs2, b2) == m : End()}}
  +t1 = {Equal.trans(End(), Run(Slice(G.Group.turn()), n, vs, bs), Then(Run(Slice(L.Fetch.code()), n, vs, bs), Slice(Switch()), n), Run(Slice(Switch()), n, vs1, b1),
    (%Equal.sym(Sh.Code, Slice(G.Group.turn()), Ks.Seq(Slice(L.Fetch.code()), Slice(Switch())), turn.parts()) : {Run(_, n, vs, bs) == Then(Run(Slice(L.Fetch.code()), n, vs, bs), Slice(Switch()), n) : End()}; line(Slice(L.Fetch.code()), Slice(Switch()), n, vs, bs, {==})),
    (%Equal.sym(End(), Run(Slice(L.Fetch.code()), n, vs, bs), Some{Me.St{vs1, b1}}, r1) : {Then(_, Slice(Switch()), n) == Run(Slice(Switch()), n, vs1, b1) : End()}; {==})) : {Run(Slice(G.Group.turn()), n, vs, bs) == Run(Slice(Switch()), n, vs1, b1) : End()}}
  +t2 = {Equal.trans(End(), Run(Slice(Switch()), n, vs1, b1), Then(Run(Slice(Op(o)), n, vs1, b1), Slice(Rest()), n), Run(Slice(Rest()), n, vs2, b2), switched(o, n, vs1, b1, kd),
    (%Equal.sym(End(), Run(Slice(Op(o)), n, vs1, b1), Some{Me.St{vs2, b2}}, r2) : {Then(_, Slice(Rest()), n) == Run(Slice(Rest()), n, vs2, b2) : End()}; {==})) : {Run(Slice(Switch()), n, vs1, b1) == Run(Slice(Rest()), n, vs2, b2) : End()}}
  Equal.trans(End(), Run(Pa.Pass(), n, vs, bs), Run(Slice(G.Group.turn()), n, vs, bs), Run(Slice(Lc.After.code()), n, vs4, b4), pass.turn(n, vs, bs, s0),
    Equal.trans(End(), Run(Slice(G.Group.turn()), n, vs, bs), Run(Slice(Switch()), n, vs1, b1), Run(Slice(Lc.After.code()), n, vs4, b4), t1,
      Equal.trans(End(), Run(Slice(Switch()), n, vs1, b1), Run(Slice(Rest()), n, vs2, b2), Run(Slice(Lc.After.code()), n, vs4, b4), t2,
        Equal.trans(End(), Run(Slice(Rest()), n, vs2, b2), Then(Then(Then(Then(m, Sh.Code.end{}, n), Slice(Late()), n), Sh.Code.end{}, n), Slice(Ends()), n), Run(Slice(Lc.After.code()), n, vs4, b4), rest(n, vs2, b2, g, a, m, hg, ha, yg, or.not(g, a, yg), jm), tail.due(m4, n)))))

# LEMMA
def goes.on(+o: Jump, +n: U32, x: Me.St, x1: Me.St, x2: Me.St, x3: Me.St, x4: Me.St, h: Steps(o, n, x, x1, x2, x3, x4)) -> {L.Run(Pa.Pass(), n, x) == L.Does(Lc.After.code(), n, x4) : End()}:
  match x x1 x2 x3 x4 h:
    case Me.St{+vs, +bs} Me.St{+v1, +b1} Me.St{+v2, +b2} Me.St{+v3, +b3} Me.St{+v4, +b4} Tuple{Tuple{r1, Tuple{r2, Tuple{r3, r4}}}, Tuple{Tuple{s0, kd}, Tuple{Tuple{+g, Tuple{hg, yg}}, Tuple{Tuple{+a, ha}, q}}}}:
      chain(o, n, vs, bs, v1, b1, v2, b2, v3, b3, v4, b4, g, a, r1, r2, r3, r4, s0, kd, hg, yg, ha, q)

# x4 is the state Behind
# ----------------------

def from(+m: End(), +x: Me.St, +y: Me.St, +e: {m == Some{y} : End()}) -> {L.From(m, x) == y : Me.St}:
  Equal.cong(End(), Me.St, z => L.From(z, x), m, Some{y}, e)

# a test on the slice, when its value is known
def Has(+e: Sh.Exp, +n: U32, +x: Me.St, +a: U32) -> Data:
  {Me.Exp.eval(Ma.Lane.exp(~(b => i => G.Group.index(b, i)), e), n, C.St.vs(x), C.St.bs(x)) == Some{a} : Maybe<&2, U32>}

def is.of(+e: Sh.Exp, +n: U32, +x: Me.St, +a: U32, +l: Tl.Long(x), +h: Has(e, n, x, a)) -> {L.Is(e, n, x) == U32.is_ne(a, 0) : Bool}:
  Equal.cong(U32, Bool, z => U32.is_ne(z, 0), L.Ask(e, n, x), a, Tl.ask.is(e, n, x, a, l, h))

def op.is(+p: Ma.Op, +n: U32, +x: Me.St, +k: U32, +l: Tl.Long(x), +h: Has(Which(), n, x, k)) -> {L.Is(L.Op.exp(p), n, x) == U32.is_ne(Me.Bit(U32.is_eq(k, Ma.Op.number(p))), 0) : Bool}:
  is.of(L.Op.exp(p), n, x, Me.Bit(U32.is_eq(k, Ma.Op.number(p))), l,
    (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Which(), n, C.St.vs(x), C.St.bs(x)), Some{k}, h) : {Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.eq{}, a, Ma.Op.number(p))) == Some{Me.Bit(U32.is_eq(k, Ma.Op.number(p)))} : Maybe<&2, U32>}; {==}))

def pick(+b: Bool, +c: Bool, +x: Me.St, +y: Me.St, +z: Me.St, +e: {b == c : Bool}, h: {Bool.pick(Me.St, c, x, y) == z : Me.St}) -> {Bool.pick(Me.St, b, x, y) == z : Me.St}:
  %Equal.sym(Bool, b, c, e) : {Bool.pick(Me.St, _, x, y) == z : Me.St}
  h

def After(+p: Ma.Op, +n: U32, +x: Me.St) -> Me.St:
  L.From(L.Does(G.Group.op(p), n, x), x)

def marked(o: Jump, +n: U32, +x: Me.St, +y: Me.St, +l: Tl.Long(x), +k: Has(Which(), n, x, Number(o)), +e: {L.Does(Op(o), n, x) == Some{y} : End()}) -> {Lc.Marked(n, x) == y : Me.St}:
  match o:
    case Jump.one{}:
      pick(L.Is(L.Op.exp(Ma.Op.jump_one{}), n, x), True{}, After(Ma.Op.jump_one{}, n, x), Bool.pick(Me.St, L.Is(L.Op.exp(Ma.Op.jump_two{}), n, x), After(Ma.Op.jump_two{}, n, x), After(Ma.Op.goto_one{}, n, x)), y, op.is(Ma.Op.jump_one{}, n, x, Number(Jump.one{}), l, k), from(L.Does(G.Group.op(Ma.Op.jump_one{}), n, x), x, y, e))
    case Jump.two{}:
      pick(L.Is(L.Op.exp(Ma.Op.jump_one{}), n, x), False{}, After(Ma.Op.jump_one{}, n, x), Bool.pick(Me.St, L.Is(L.Op.exp(Ma.Op.jump_two{}), n, x), After(Ma.Op.jump_two{}, n, x), After(Ma.Op.goto_one{}, n, x)), y, op.is(Ma.Op.jump_one{}, n, x, Number(Jump.two{}), l, k), pick(L.Is(L.Op.exp(Ma.Op.jump_two{}), n, x), True{}, After(Ma.Op.jump_two{}, n, x), After(Ma.Op.goto_one{}, n, x), y, op.is(Ma.Op.jump_two{}, n, x, Number(Jump.two{}), l, k), from(L.Does(G.Group.op(Ma.Op.jump_two{}), n, x), x, y, e)))
    case Jump.goto{}:
      pick(L.Is(L.Op.exp(Ma.Op.jump_one{}), n, x), False{}, After(Ma.Op.jump_one{}, n, x), Bool.pick(Me.St, L.Is(L.Op.exp(Ma.Op.jump_two{}), n, x), After(Ma.Op.jump_two{}, n, x), After(Ma.Op.goto_one{}, n, x)), y, op.is(Ma.Op.jump_one{}, n, x, Number(Jump.goto{}), l, k), pick(L.Is(L.Op.exp(Ma.Op.jump_two{}), n, x), False{}, After(Ma.Op.jump_two{}, n, x), After(Ma.Op.goto_one{}, n, x), y, op.is(Ma.Op.jump_two{}, n, x, Number(Jump.goto{}), l, k), from(L.Does(G.Group.op(Ma.Op.goto_one{}), n, x), x, y, e)))

# LEMMA
def is.behind(+o: Jump, +n: U32, +x: Me.St, +x1: Me.St, +x2: Me.St, +x3: Me.St, +x4: Me.St, +l: Tl.Long(x1), h: Steps(o, n, x, x1, x2, x3, x4)) -> {Lc.Behind(n, x) == x4 : Me.St}:
  match h:
    case Tuple{Tuple{+r1, Tuple{+r2, Tuple{+r3, +r4}}}, Tuple{Tuple{_, +kd}, _}}:
      %Equal.sym(Me.St, L.From(L.Does(L.Fetch.code(), n, x), x), x1, from(L.Does(L.Fetch.code(), n, x), x, x1, r1)) : {Lc.Op.done(n, Lc.Keyed(n, Lc.Marked(n, _))) == x4 : Me.St}
      %Equal.sym(Me.St, Lc.Marked(n, x1), x2, marked(o, n, x1, x2, l, kd, r2)) : {Lc.Op.done(n, Lc.Keyed(n, _)) == x4 : Me.St}
      %Equal.sym(Me.St, Lc.Keyed(n, x2), x3, from(L.Does(L.Before.code(), n, x2), x2, x3, r3)) : {Lc.Op.done(n, _) == x4 : Me.St}
      from(L.Does(L.Op.code(), n, x3), x3, x4, r4)

# THE FIRST HALF OF Behind.law, for a jump whose steps are known
def behind(+o: Jump, +n: U32, +x: Me.St, +x1: Me.St, +x2: Me.St, +x3: Me.St, +x4: Me.St, +l: Tl.Long(x1), +h: Steps(o, n, x, x1, x2, x3, x4)) -> {L.Run(Pa.Pass(), n, x) == L.Does(Lc.After.code(), n, Lc.Behind(n, x)) : End()}:
  %Equal.sym(Me.St, Lc.Behind(n, x), x4, is.behind(o, n, x, x1, x2, x3, x4, l, h)) : {L.Run(Pa.Pass(), n, x) == L.Does(Lc.After.code(), n, _) : End()}
  goes.on(o, n, x, x1, x2, x3, x4, h)
