# A turn at an instruction of the collector in bulk, for the state of a lane
# ==========================================================================
#
# For Turn.law(Deed.bulk{}) of ./lanes_lane.bend. LEMMA pass: such a turn on the view of a lane is a pass of the lane on its slice. LEMMA walk: the walk of the plain machine (N.Since.go, which stays in its call) gets this turn as one step N.Bulk,
# whatever the variables are with which the walk came there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/lane_same.bend as La
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_steps.bend as St
import ./lanes_walk_more.bend as Wm
import ./lanes_scan_view.bend as Sv
import ../../Machine/proofs/together.bend as T

def Vars() -> Data:
  List<&2, U32>

# The variables of the machine, and the own ones of the lane
# ----------------------------------------------------------

def Front(n: Nat, zs: Vars()) -> Vars():
  match n zs:
    case 1n+p Con{x, rest}:
      Con{x, Front(p, rest)}
    case _ _:
      Nil{}

def Back(n: Nat, zs: Vars()) -> Vars():
  match n zs:
    case 1n+p Con{_, rest}:
      Back(p, rest)
    case _ zs:
      zs

def Of.machine(+zs: Vars()) -> Vars():
  Front(28n, zs)

def Of.lane(+zs: Vars()) -> Vars():
  Back(28n, zs)

def All() -> Vars():
  List.append(&2, U32, Gt.First(), Wm.Z(La.More()))

# zs has as many variables as the shader
def Sized(+zs: Vars()) -> Data:
  {Gt.Shape(zs) == All() : Vars()}

def join(n: Nat, zs: Vars()) -> {List.append(&2, U32, Front(n, zs), Back(n, zs)) == zs : Vars()}:
  match n zs:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+p Con{+x, +rest}:
      Equal.cong(Vars(), Vars(), l => Con{x, l}, List.append(&2, U32, Front(p, rest), Back(p, rest)), rest, join(p, rest))

def shape.front(n: Nat, zs: Vars()) -> {Gt.Shape(Front(n, zs)) == Front(n, Gt.Shape(zs)) : Vars()}:
  match n zs:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+(+p) Con{_, +rest}:
      Equal.cong(Vars(), Vars(), l => Con{0, l}, Gt.Shape(Front(p, rest)), Front(p, Gt.Shape(rest)), shape.front(p, rest))

def shape.app(xs: Vars(), +ys: Vars()) -> {Gt.Shape(List.append(&2, U32, xs, ys)) == List.append(&2, U32, Gt.Shape(xs), Gt.Shape(ys)) : Vars()}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Vars(), Vars(), l => Con{0, l}, Gt.Shape(List.append(&2, U32, rest, ys)), List.append(&2, U32, Gt.Shape(rest), Gt.Shape(ys)), shape.app(rest, ys))

def shape.back(n: Nat, zs: Vars()) -> {Gt.Shape(Back(n, zs)) == Back(n, Gt.Shape(zs)) : Vars()}:
  match n zs:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+p Con{_, rest}:
      shape.back(p, rest)

def len.shape(vs: Vars()) -> {List.length(&2, U32, Gt.Shape(vs)) == List.length(&2, U32, vs) : Nat}:
  match vs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, U32, Gt.Shape(rest)), List.length(&2, U32, rest), len.shape(rest))

def len.full(+vs: Vars(), +ws: Vars(), +fv: Gt.Full(vs), +fw: Gt.Full(ws)) -> {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}:
  K.trans3(Nat, List.length(&2, U32, ws), List.length(&2, U32, Gt.Shape(ws)), List.length(&2, U32, Gt.Shape(vs)), List.length(&2, U32, vs), Equal.sym(Nat, List.length(&2, U32, Gt.Shape(ws)), List.length(&2, U32, ws), len.shape(ws)),
    Equal.cong(Vars(), Nat, l => List.length(&2, U32, l), Gt.Shape(ws), Gt.Shape(vs), Equal.trans(Vars(), Gt.Shape(ws), Gt.First(), Gt.Shape(vs), fw, Equal.sym(Vars(), Gt.Shape(vs), Gt.First(), fv))), len.shape(vs))

def full.front(+zs: Vars(), z: Sized(zs)) -> Gt.Full(Of.machine(zs)):
  Equal.trans(Vars(), Gt.Shape(Front(28n, zs)), Front(28n, Gt.Shape(zs)), Gt.First(), shape.front(28n, zs), (%Equal.sym(Vars(), Gt.Shape(zs), All(), z) : {Front(28n, _) == Gt.First() : Vars()}; {==}))

def shape.lane(+zs: Vars(), z: Sized(zs)) -> {Gt.Shape(Of.lane(zs)) == Wm.Z(La.More()) : Vars()}:
  Equal.trans(Vars(), Gt.Shape(Back(28n, zs)), Back(28n, Gt.Shape(zs)), Wm.Z(La.More()), shape.back(28n, zs), (%Equal.sym(Vars(), Gt.Shape(zs), All(), z) : {Back(28n, _) == Wm.Z(La.More()) : Vars()}; {==}))

def sized.app(+vs: Vars(), +xs: Vars(), +fv: Gt.Full(vs), +fx: {Gt.Shape(xs) == Wm.Z(La.More()) : Vars()}) -> Sized(List.append(&2, U32, vs, xs)):
  %Equal.sym(Vars(), Gt.Shape(List.append(&2, U32, vs, xs)), List.append(&2, U32, Gt.Shape(vs), Gt.Shape(xs)), shape.app(vs, xs)) : {_ == All() : Vars()}
  %Equal.sym(Vars(), Gt.Shape(vs), Gt.First(), fv) : {List.append(&2, U32, _, Gt.Shape(xs)) == All() : Vars()}
  %Equal.sym(Vars(), Gt.Shape(xs), Wm.Z(La.More()), fx) : {List.append(&2, U32, Gt.First(), _) == All() : Vars()}
  {==}

def fits(+zs: Vars(), z: Sized(zs)) -> La.Fits(zs):
  (Wm.Z(La.More()), z)

# a run changes no number of variables
def sized.run(+zs: Vars(), +v: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, +z: Sized(zs), +run: Gt.Runs(G.Group.turn(), 0, 0, zs, v, ws, u)) -> Sized(ws):
  Equal.trans(Vars(), Gt.Shape(ws), Gt.Shape(zs), All(), Wm.full.len(ws, zs, (%run : St.Same(zs, _); St.same(G.Group.turn(), 0, 0, 0, zs, v))), z)

# an own variable of the lane
def more.has(+vs: Vars(), +xs: Vars(), +i: U32, +x: U32, +fv: Gt.Full(vs), +n: {Gt.Has(Gt.First(), i, 0) == False{} : Bool}, h: S.Vars.has(List.append(&2, U32, vs, xs), i, x)) -> N.More.has(xs, i, x):
  %Gt.past.full(vs, fv) : {Me.At(U32, xs, i, _) == Some{x} : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Me.At(U32, xs, i, Gt.Past(vs, 0)), Me.At(U32, List.append(&2, U32, vs, xs), i, 0), Some{x}, Equal.sym(Maybe<&2, U32>, Me.At(U32, List.append(&2, U32, vs, xs), i, 0), Me.At(U32, xs, i, Gt.Past(vs, 0)), Gt.at.past(vs, xs, i, 0, Gt.has.full(vs, i, fv, n))), h)

# What the lane has at such an instruction
# ----------------------------------------

# the own variables: it is one of many lanes, and the turn before it left nothing to do
def Own(+two: Nat, +xs: Vars()) -> Data:
  Gc.And(N.More.has(xs, G.On(), 1), Gc.And(N.More.has(xs, G.Rel(), Gr.U(Sl.Slice.links(two))), Gc.And(N.More.has(xs, G.Goes(), 0), N.More.has(xs, G.Again(), 0))))

# the instruction, and no question is open
def Here(+pc: U32, +v: Mm.Buffers) -> Data:
  Gc.And(S.Control.is(v, 0, 0), {Me.Read(v, 3, pc) == Some{189} : Maybe<&2, U32>})

def marked(+vs: Vars(), +v: Mm.Buffers, +pc: U32, h: S.Vars.has(vs, Ma.Pc(), pc), r: {Me.Read(v, 3, pc) == Some{189} : Maybe<&2, U32>}) -> N.Marked(vs, v):
  (pc, (189, (h, (r, ({==}, {==})))))

# LEMMA: the turn is a step of the walk
def bulk(+two: Nat, +vs: Vars(), +xs: Vars(), +v: Mm.Buffers, +zs: Vars(), +u: Mm.Buffers, +pc: U32, +fv: Gt.Full(vs), +fx: {Gt.Shape(xs) == Wm.Z(La.More()) : Vars()}, +hp: S.Vars.has(vs, Ma.Pc(), pc), +o: Own(two, xs), h: Here(pc, v), +run: Gt.Runs(G.Group.turn(), 0, 0, List.append(&2, U32, vs, xs), v, zs, u)) ->
  N.Bulk(two, vs, v, Of.machine(zs), u):
  (q, r) = h
  (xs, (Of.lane(zs), ((q, marked(vs, v, pc, hp, r)), (o, (len.full(vs, Of.machine(zs), fv, full.front(zs, sized.run(List.append(&2, U32, vs, xs), v, zs, u, sized.app(vs, xs, fv, fx), run))),
    (%Equal.sym(Vars(), List.append(&2, U32, Of.machine(zs), Of.lane(zs)), zs, join(28n, zs)) : Gt.Runs(G.Group.turn(), 0, 0, List.append(&2, U32, vs, xs), v, _, u); run))))))

# From other variables of the machine
# -----------------------------------

def only.app(vs: Vars(), m: Ts.Mask(), +xs: Vars(), +n: Ts.Mask(), e: {List.length(&2, U32, vs) == List.length(&2, Bool, m) : Nat}) -> {Ts.Only(List.append(&2, U32, vs, xs), List.append(&2, Bool, m, n)) == List.append(&2, U32, Ts.Only(vs, m), Ts.Only(xs, n)) : Vars()}:
  match vs m e:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{+b, +ms} e:
      K.ff({Ts.Only(List.append(&2, U32, Nil{}, xs), List.append(&2, Bool, Con{b, ms}, n)) == List.append(&2, U32, Ts.Only(Nil{}, Con{b, ms}), Ts.Only(xs, n)) : Vars()}, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 0n), 1n+List.length(&2, Bool, ms), 0n, Equal.sym(Nat, 0n, 1n+List.length(&2, Bool, ms), e)))
    case Con{+x, +rest} Nil{} e:
      K.ff({Ts.Only(List.append(&2, U32, Con{x, rest}, xs), List.append(&2, Bool, Nil{}, n)) == List.append(&2, U32, Ts.Only(Con{x, rest}, Nil{}), Ts.Only(xs, n)) : Vars()}, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 0n), 1n+List.length(&2, U32, rest), 0n, e))
    case Con{+x, +rest} Con{+b, +ms} e:
      Equal.cong(Vars(), Vars(), l => Con{Bool.pick(U32, b, x, 0), l}, Ts.Only(List.append(&2, U32, rest, xs), List.append(&2, Bool, ms, n)), List.append(&2, U32, Ts.Only(rest, ms), Ts.Only(xs, n)),
        only.app(rest, ms, xs, n, Equal.cong(Nat, Nat, k => Wm.Less(k), 1n+List.length(&2, U32, rest), 1n+List.length(&2, Bool, ms), e)))

def len.kept(+vs: Vars(), +fv: Gt.Full(vs)) -> {List.length(&2, U32, vs) == List.length(&2, Bool, Ts.Kept()) : Nat}:
  Equal.trans(Nat, List.length(&2, U32, vs), List.length(&2, U32, Gt.Shape(vs)), List.length(&2, Bool, Ts.Kept()), Equal.sym(Nat, List.length(&2, U32, Gt.Shape(vs)), List.length(&2, U32, vs), len.shape(vs)),
    (%Equal.sym(Vars(), Gt.Shape(vs), Gt.First(), fv) : {List.length(&2, U32, _) == List.length(&2, Bool, Ts.Kept()) : Nat}; {==}))

# with the same own variables of the lane
def agree(+vs: Vars(), +us: Vars(), +xs: Vars(), +fv: Gt.Full(vs), +fu: Gt.Full(us), q: {Ts.Only(vs, Ts.Kept()) == Ts.Only(us, Ts.Kept()) : Vars()}) -> {Ts.Only(List.append(&2, U32, vs, xs), La.Kept()) == Ts.Only(List.append(&2, U32, us, xs), La.Kept()) : Vars()}:
  +t = Ts.Only(xs, La.Trues(La.More()))
  K.trans3(Vars(), Ts.Only(List.append(&2, U32, vs, xs), La.Kept()), List.append(&2, U32, Ts.Only(vs, Ts.Kept()), t), List.append(&2, U32, Ts.Only(us, Ts.Kept()), t), Ts.Only(List.append(&2, U32, us, xs), La.Kept()),
    only.app(vs, Ts.Kept(), xs, La.Trues(La.More()), len.kept(vs, fv)), Equal.cong(Vars(), Vars(), l => List.append(&2, U32, l, t), Ts.Only(vs, Ts.Kept()), Ts.Only(us, Ts.Kept()), q),
    Equal.sym(Vars(), Ts.Only(List.append(&2, U32, us, xs), La.Kept()), List.append(&2, U32, Ts.Only(us, Ts.Kept()), t), only.app(us, Ts.Kept(), xs, La.Trues(La.More()), len.kept(us, fu))))

# a register of the machine has the same value in both
def same.at(+vs: Vars(), +us: Vars(), +i: U32, +x: U32, +q: {Ts.Only(vs, La.Kept()) == Ts.Only(us, La.Kept()) : Vars()}, +h: Ts.Yes(Ts.Mask.has(La.Kept(), i, 0)), a: S.Vars.has(vs, i, x)) -> S.Vars.has(us, i, x):
  K.trans3(Maybe<&2, U32>, Me.At(U32, us, i, 0), Me.At(U32, Ts.Only(us, La.Kept()), i, 0), Me.At(U32, vs, i, 0), Some{x}, Equal.sym(Maybe<&2, U32>, Me.At(U32, Ts.Only(us, La.Kept()), i, 0), Me.At(U32, us, i, 0), Ts.at(us, La.Kept(), i, 0, h)),
    (%q : {Me.At(U32, _, i, 0) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}; Ts.at(vs, La.Kept(), i, 0, h)), a)

def same.cpu(+vs: Vars(), +us: Vars(), d: S.Cpu, +q: {Ts.Only(vs, La.Kept()) == Ts.Only(us, La.Kept()) : Vars()}, c: S.Vars.cpu(vs, d)) -> S.Vars.cpu(us, d):
  match d c:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{a, Tuple{b, Tuple{e, Tuple{f, g}}}}:
      (same.at(vs, us, Ma.Pc(), pc, q, {==}, a), (same.at(vs, us, Ma.Fp(), fp, q, {==}, b), (same.at(vs, us, Ma.Alt(), alt, q, {==}, e), (same.at(vs, us, Ma.Sp(), sp, q, {==}, f), same.at(vs, us, Ma.Acc(), acc, q, {==}, g)))))

# the first 28 variables of a list are its variables
def front.at.of(+vs: Vars(), +xs: Vars(), +i: U32, +x: U32, e: S.Vars.has(List.append(&2, U32, vs, xs), i, x), s: Sigma<&2, &2, U32, y => {Me.At(U32, vs, i, 0) == Some{y} : Maybe<&2, U32>}>) -> S.Vars.has(vs, i, x):
  (+y, +a) = s
  %K.some.inj(U32, y, x, Equal.trans(Maybe<&2, U32>, Some{y}, Me.At(U32, List.append(&2, U32, vs, xs), i, 0), Some{x}, Equal.sym(Maybe<&2, U32>, Me.At(U32, List.append(&2, U32, vs, xs), i, 0), Some{y}, Gt.at.app(vs, xs, i, 0, y, a)), e)) : S.Vars.has(vs, i, _)
  a

def front.at(+zs: Vars(), +i: U32, +x: U32, +fv: Gt.Full(Of.machine(zs)), +h: Ts.Yes(Gt.Has(Gt.First(), i, 0)), a: S.Vars.has(zs, i, x)) -> S.Vars.has(Of.machine(zs), i, x):
  front.at.of(Of.machine(zs), Of.lane(zs), i, x, (%Equal.sym(Vars(), List.append(&2, U32, Of.machine(zs), Of.lane(zs)), zs, join(28n, zs)) : S.Vars.has(_, i, x); a), Ts.some(Of.machine(zs), i, 0, (%Equal.sym(Vars(), Gt.Shape(Of.machine(zs)), Gt.First(), fv) : Ts.Yes(Gt.Has(_, i, 0)); h)))

def front.cpu(+zs: Vars(), d: S.Cpu, +fv: Gt.Full(Of.machine(zs)), c: S.Vars.cpu(zs, d)) -> S.Vars.cpu(Of.machine(zs), d):
  match d c:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{a, Tuple{b, Tuple{e, Tuple{f, g}}}}:
      (front.at(zs, Ma.Pc(), pc, fv, {==}, a), (front.at(zs, Ma.Fp(), fp, fv, {==}, b), (front.at(zs, Ma.Alt(), alt, fv, {==}, e), (front.at(zs, Ma.Sp(), sp, fv, {==}, f), front.at(zs, Ma.Acc(), acc, fv, {==}, g)))))

# The walk
# --------

def Pc.of(d: S.Cpu) -> U32:
  match d:
    case S.Cpu{pc, _, _, _, _}:
      pc

def pc.cpu(+vs: Vars(), d: S.Cpu, c: S.Vars.cpu(vs, d)) -> S.Vars.has(vs, Ma.Pc(), Pc.of(d)):
  match d c:
    case S.Cpu{+pc, _, _, _, _} Tuple{a, _}:
      a

def own.goes(+two: Nat, +vs: Vars(), +xs: Vars(), +fv: Gt.Full(vs), o: Own(two, xs)) -> S.Vars.has(List.append(&2, U32, vs, xs), G.Goes(), 0):
  (_, o1) = o
  (_, o2) = o1
  (g, _) = o2
  Gt.own(vs, xs, G.Goes(), 0, fv, {==}, g)

def own.again(+two: Nat, +vs: Vars(), +xs: Vars(), +fv: Gt.Full(vs), o: Own(two, xs)) -> S.Vars.has(List.append(&2, U32, vs, xs), G.Again(), 0):
  (_, o1) = o
  (_, o2) = o1
  (_, a) = o2
  Gt.own(vs, xs, G.Again(), 0, fv, {==}, a)

# one such turn, from the variables us, with which the machine then is at d2
def One(+two: Nat, +us: Vars(), +v: Mm.Buffers, +d2: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(Vars(), ws => Gc.And(Gc.And(N.Bulk(two, us, v, ws, u), N.Bulk.stays(us, v, ws)), S.Vars.cpu(ws, d2)))

# the same from any variables with which the machine is at d
def Step(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +u: Mm.Buffers) -> Type:
  @+us: Vars() -> Gt.Full(us) -> S.Vars.cpu(us, d) -> Wm.Two.is(us, Gr.U(two)) -> One(two, us, v, d2, u)

def step.end(+two: Nat, +us: Vars(), +v: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, +d: S.Cpu, +d2: S.Cpu, +c: S.Vars.cpu(us, d), +sy: N.Stays(v, Pc.of(d), Pc.of(d2)), b: N.Bulk(two, us, v, ws, u), +c2: S.Vars.cpu(ws, d2)) -> One(two, us, v, d2, u):
  (ws, ((b, (Pc.of(d), (Pc.of(d2), (pc.cpu(us, d, c), (pc.cpu(ws, d2, c2), sy))))), c2))

# one step, when the other variables ended with ys
def step.of(+two: Nat, +us: Vars(), +xs: Vars(), +v: Mm.Buffers, +zs: Vars(), +u: Mm.Buffers, +d: S.Cpu, +d2: S.Cpu, +fu: Gt.Full(us), +fx: {Gt.Shape(xs) == Wm.Z(La.More()) : Vars()}, +c: S.Vars.cpu(us, d), +o: Own(two, xs), +h: Here(Pc.of(d), v), +sy: N.Stays(v, Pc.of(d), Pc.of(d2)), +c2: S.Vars.cpu(zs, d2),
  s: La.Same(La.Kept(), R.Run(G.Group.turn(), 0, 0, List.append(&2, U32, us, xs), v), Me.St{zs, u})) -> One(two, us, v, d2, u):
  match s:
    case Tuple{+ys, Tuple{+r, Tuple{+q, _}}}:
      step.end(two, us, v, Of.machine(ys), u, d, d2, c, sy, bulk(two, us, xs, v, ys, u, Pc.of(d), fu, fx, pc.cpu(us, d, c), o, h, r), front.cpu(ys, d2, full.front(ys, sized.run(List.append(&2, U32, us, xs), v, ys, u, sized.app(us, xs, fu, fx), r)), same.cpu(zs, ys, d2, q, c2)))

# the lane has vs and xs, and its turn ends with zs. The walk came to the same place with any variables
def step(+two: Nat, +vs: Vars(), +xs: Vars(), +v: Mm.Buffers, +zs: Vars(), +u: Mm.Buffers, +d: S.Cpu, +d2: S.Cpu, +fv: Gt.Full(vs), +fx: {Gt.Shape(xs) == Wm.Z(La.More()) : Vars()}, +c: S.Vars.cpu(vs, d), +t: Wm.Two.is(vs, Gr.U(two)), +o: Own(two, xs), +h: Here(Pc.of(d), v), +sy: N.Stays(v, Pc.of(d), Pc.of(d2)), +c2: S.Vars.cpu(zs, d2),
  +run: Gt.Runs(G.Group.turn(), 0, 0, List.append(&2, U32, vs, xs), v, zs, u)) -> Step(two, d, v, d2, u):
  +us => +fu => +cu => +tu => step.of(two, us, xs, v, zs, u, d, d2, fu, fx, cu, o, h, sy, c2,
    La.turn(List.append(&2, U32, vs, xs), List.append(&2, U32, us, xs), v, Me.St{zs, u}, Pc.of(d), agree(vs, us, xs, fv, fu, Wm.agree(vs, us, d, Gr.U(two), fv, fu, c, cu, t, tu)), fits(List.append(&2, U32, vs, xs), sized.app(vs, xs, fv, fx)), fits(List.append(&2, U32, us, xs), sized.app(us, xs, fu, fx)),
      Gt.at.app(vs, xs, Ma.Pc(), 0, Pc.of(d), pc.cpu(vs, d, c)), K.p2.snd(S.Control.is(v, 0, 0), {Me.Read(v, 3, Pc.of(d)) == Some{189} : Maybe<&2, U32>}, h), own.goes(two, vs, xs, fv, o), own.again(two, vs, xs, fv, o), run))

def one.within(+a: Bool, +l: Nat, +g: N.Prog, +us: Vars(), +v: Mm.Buffers, +d2: S.Cpu, +u: Mm.Buffers, h: One(N.Prog.two(g), us, v, d2, u)) -> N.Within.go(1n, a, False{}, l, g, us, v, d2, u, Nil{}):
  match h:
    case Tuple{+ws, Tuple{b, c}}:
      Inr{Inl{(ws, (u, (b, ({==}, ({==}, (c, {==}))))))}}

def within(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +us: Vars(), +y: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +u: Mm.Buffers, +fu: Gt.Full(us), +tu: Wm.Two.is(us, Gr.U(N.Prog.two(g))), h: N.Within.go(j, a, la, l, g, us, y, d, v, hs), f: Step(N.Prog.two(g), d, v, d2, u)) ->
  N.Within.go(1n+j, a, False{}, l, g, us, y, d2, u, hs):
  match j h:
    case 0n Tuple{+e, Tuple{+e2, Tuple{c, _}}}:
      %Equal.sym(N.Halfs(), hs, Nil{}, e) : N.Within.go(1n, a, False{}, l, g, us, y, d2, u, _)
      %e2 : N.Within.go(1n, a, False{}, l, g, us, _, d2, u, Nil{})
      one.within(a, l, g, us, v, d2, u, f(us)(fu)(c)(tu))
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+w, Tuple{+gs, Tuple{Tuple{Tuple{o, +r}, i}, Tuple{+e, rest}}}}}}:
      Inl{(ws, (w, (gs, (((o, r), i), (e, within(k, False{}, la, l, g, ws, w, d, v, gs, d2, u, Gt.turn.full(us, y, ws, w, fu, r), Wm.two.turn(us, y, ws, w, Gr.U(N.Prog.two(g)), tu, r), rest, f))))))}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+w, Tuple{Tuple{+b, +sy}, rest}}}}}:
      +fw = Wm.full.bulk(N.Prog.two(g), us, y, ws, w, fu, b)
      Inr{Inl{(ws, (w, ((b, sy), within(k, False{}, la, l, g, ws, w, d, v, hs, d2, u, fw, Wm.two.marked(N.Prog.two(g), us, y, ws, w, Gr.U(N.Prog.two(g)), tu, fw, b), rest, f))))}}
    case 1n+(+k) Inr{Inr{Tuple{+w, Tuple{+a2, Tuple{b, rest}}}}}:
      Inr{Inr{(w, (a2, (b, within(k, a2, la, l, g, us, w, d, v, hs, d2, u, fu, tu, rest, f))))}}

def since(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +us: Vars(), +y: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +u: Mm.Buffers, +fu: Gt.Full(us), +tu: Wm.Two.is(us, Gr.U(N.Prog.two(g))), h: N.Since.go(j, a, la, l, g, us, y, d, v, hs), f: Step(N.Prog.two(g), d, v, d2, u)) ->
  N.Since.go(1n+j, a, False{}, l, g, us, y, d2, u, hs):
  match j h:
    case 0n h0:
      Inl{within(0n, a, la, l, g, us, y, d, v, hs, d2, u, fu, tu, h0, f)}
    case 1n+(+k) Inl{h0}:
      Inl{within(1n+k, a, la, l, g, us, y, d, v, hs, d2, u, fu, tu, h0, f)}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+w, Tuple{Tuple{Tuple{o, +r}, e}, rest}}}}}:
      Inr{Inl{(ws, (w, (((o, r), e), since(k, False{}, la, l, g, ws, w, d, v, hs, d2, u, Gt.turn.full(us, y, ws, w, fu, r), Wm.two.turn(us, y, ws, w, Gr.U(N.Prog.two(g)), tu, r), rest, f))))}}
    case 1n+(+k) Inr{Inr{Inl{Tuple{+ws, Tuple{+w, Tuple{Tuple{+b, +sy}, rest}}}}}}:
      +fw = Wm.full.bulk(N.Prog.two(g), us, y, ws, w, fu, b)
      Inr{Inr{Inl{(ws, (w, ((b, sy), since(k, False{}, la, l, g, ws, w, d, v, hs, d2, u, fw, Wm.two.marked(N.Prog.two(g), us, y, ws, w, Gr.U(N.Prog.two(g)), tu, fw, b), rest, f))))}}}
    case 1n+(+k) Inr{Inr{Inr{Tuple{+w, Tuple{+a2, Tuple{b, rest}}}}}}:
      Inr{Inr{Inr{(w, (a2, (b, since(k, a2, la, l, g, us, w, d, v, hs, d2, u, fu, tu, rest, f))))}}}

# LEMMA: from the lane's own variables zs. The walk came from the last call to this turn, and now is one step longer. No half of a note is new, and no answer waits after it
def walk(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +us: Vars(), +y: Mm.Buffers, +zs: Vars(), +v: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, +d: S.Cpu, +d2: S.Cpu, +hs: N.Halfs(), +z: Sized(zs), +c: S.Vars.cpu(zs, d), +t: Wm.Two.is(zs, Gr.U(N.Prog.two(g))), +o: Own(N.Prog.two(g), Of.lane(zs)), +h: Here(Pc.of(d), v), +sy: N.Stays(v, Pc.of(d), Pc.of(d2)), +c2: S.Vars.cpu(ws, d2),
  +run: Gt.Runs(G.Group.turn(), 0, 0, zs, v, ws, u), +fu: Gt.Full(us), +tu: Wm.Two.is(us, Gr.U(N.Prog.two(g))), w: N.Since.go(j, a, la, l, g, us, y, d, v, hs)) -> N.Since.go(1n+j, a, False{}, l, g, us, y, d2, u, hs):
  +two = N.Prog.two(g)
  +fv = full.front(zs, z)
  since(j, a, la, l, g, us, y, d, v, hs, d2, u, fu, tu, w, step(two, Of.machine(zs), Of.lane(zs), v, ws, u, d, d2, fv, shape.lane(zs, z), front.cpu(zs, d, fv, c), front.at(zs, Ma.Two(), Gr.U(two), fv, {==}, t), o, h, sy, c2,
    (%Equal.sym(Vars(), List.append(&2, U32, Of.machine(zs), Of.lane(zs)), zs, join(28n, zs)) : Gt.Runs(G.Group.turn(), 0, 0, _, v, ws, u); run)))

# The pass on the slice
# ---------------------

# LEMMA: a turn on the view of the lane, of any kind, is a pass of the lane l on its slice. q: a word of control, which stays when it is not in the slice
def pass(+l: U32, +zs: Vars(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +ws: Vars(), +u: Mm.Buffers, +q: U32, +fits: Sc.Yes(Nm.fits(Nu.n32(), size)), +stage: S.Vars.has(zs, G.Stage(), 0), +base: S.Vars.has(zs, G.Base(), start), +view: Sc.View(v, bs, start, size),
  run: Gt.Runs(G.Group.turn(), 0, 0, zs, v, ws, u)) -> Sc.Ends(Me.Code.run(G.Group.slice(G.Group.pass()), l, 0, 0, zs, bs), start, size, bs, ws, u, q):
  Sc.slice(G.Group.pass(), l, 0, 0, 0, zs, v, bs, start, size, ws, u, q, fits, Gt.pass.local(), base, view, Gt.skip(Ma.V(G.Stage()), Gt.Group.boards(), G.Group.turn(), 0, 0, zs, v, ws, u, stage, run))

# All at once
# -----------

# The lane l has the variables zs and the buffers bs, of which it sees v. The walk is at d on the buffers w. After the turn: cs, v2, d2 and w2
def Turned(+l: Nat, +g: N.Prog, +a: Bool, +j: Nat, +us: Vars(), +y: Mm.Buffers, +hs: N.Halfs(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +zs: Vars(), +bs: Mm.Buffers, +ws: Vars(), +w2: Mm.Buffers, +d2: S.Cpu, +q: U32) -> Data:
  Hp.Ex(Mm.Buffers, v2 => Gc.And(Gc.And(Sv.Sees(l, N.Prog.two(g), ys, n, s, w2, v2), N.Since.go(1n+j, a, False{}, l, g, us, y, d2, w2, hs)),
    Sc.Ends(Me.Code.run(G.Group.slice(G.Group.pass()), Gr.U(l), 0, 0, zs, bs), Gr.U(Nat.mul(l, Sl.Slice.size(N.Prog.two(g)))), Sl.Slice.size(N.Prog.two(g)), bs, ws, v2, q)))

def turned.of(+l: Nat, +g: N.Prog, +a: Bool, +j: Nat, +us: Vars(), +y: Mm.Buffers, +hs: N.Halfs(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +zs: Vars(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Vars(), +w2: Mm.Buffers, +d2: S.Cpu, +q: U32, +fits: Sc.Yes(Nm.fits(Nu.n32(), Sl.Slice.size(N.Prog.two(g)))),
  +stage: S.Vars.has(zs, G.Stage(), 0), +base: S.Vars.has(zs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(N.Prog.two(g))))), +view: S.View.of(bs, l, N.Prog.two(g), v), walk: N.Since.go(1n+j, a, False{}, l, g, us, y, d2, w2, hs), h: Sv.After.sees(l, N.Prog.two(g), ys, n, s, ws, w2, R.Run(G.Group.turn(), 0, 0, zs, v))) -> Turned(l, g, a, j, us, y, hs, ys, n, s, zs, bs, ws, w2, d2, q):
  match h:
    case Tuple{+v2, Tuple{+r, sees}}:
      (v2, ((sees, walk), pass(Gr.U(l), zs, v, bs, Gr.U(Nat.mul(l, Sl.Slice.size(N.Prog.two(g)))), Sl.Slice.size(N.Prog.two(g)), ws, v2, q, fits, stage, base, view, r)))

# LEMMA: the walk has one turn more, the lane does this turn on its slice, and what it sees fits with the walk as before. run: the turn on the buffers of the walk, from Scan.next, Slide.next and Turn.early
def turned(+l: Nat, +g: N.Prog, +a: Bool, +la: Bool, +j: Nat, +us: Vars(), +y: Mm.Buffers, +hs: N.Halfs(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +zs: Vars(), +bs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +ws: Vars(), +w2: Mm.Buffers, +d: S.Cpu, +d2: S.Cpu, +q: U32, +fits: Sc.Yes(Nm.fits(Nu.n32(), Sl.Slice.size(N.Prog.two(g)))),
  +z: Sized(zs), +stage: S.Vars.has(zs, G.Stage(), 0), +base: S.Vars.has(zs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(N.Prog.two(g))))), +t: Wm.Two.is(zs, Gr.U(N.Prog.two(g))), +o: Own(N.Prog.two(g), Of.lane(zs)), +c: S.Vars.cpu(zs, d), +view: S.View.of(bs, l, N.Prog.two(g), v), +sees: Sv.Sees(l, N.Prog.two(g), ys, n, s, w, v),
  +h: Here(Pc.of(d), w), +sy: N.Stays(w, Pc.of(d), Pc.of(d2)), +run: Gt.Runs(G.Group.turn(), 0, 0, zs, w, ws, w2), +c2: S.Vars.cpu(ws, d2), +fine: Sv.Fine(N.Prog.two(g), ys, n, s, T.Code.touches(G.Group.turn(), 0, 0, 0, zs, w)), +fu: Gt.Full(us), +tu: Wm.Two.is(us, Gr.U(N.Prog.two(g))), q0: N.Since.go(j, a, la, l, g, us, y, d, w, hs)) ->
  Turned(l, g, a, j, us, y, hs, ys, n, s, zs, bs, ws, w2, d2, q):
  turned.of(l, g, a, j, us, y, hs, ys, n, s, zs, bs, v, ws, w2, d2, q, fits, stage, base, view, walk(j, a, la, l, g, us, y, zs, w, ws, w2, d, d2, hs, z, c, t, o, h, sy, c2, run, fu, tu, q0), Sv.turn(l, N.Prog.two(g), ys, n, s, G.Group.turn(), zs, ws, w, v, w2, sees, run, fine))
