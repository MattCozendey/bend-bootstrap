# A jump with a wrong number of words, in the slice of the lane
# =============================================================
#
# The jumps goto and goto_one ask whether the function takes as many words as they bring (Test of ./lanes_plain_goto.bend). Here it does not. LEMMA pass: the pass of the lane, on its slice, writes the 6 over its status and no other word, and sets variables only.
# The steps of ../../Machine/proofs/run.bend are for the lane 0; LEMMA code of ./lanes_any_lane.bend gives them for each lane, as the code of a slice does not name the lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_on_view.bend as V
import ./lanes_jumps.bend as J
import ./lanes_only_lets.bend as Ol
import ./lanes_pops_turn.bend as Pt
import ./lanes_turn_last.bend as Tl
import ./lanes_lane.bend as L
import ./lanes_any_lane.bend as Any
import ./lanes_plain_goto.bend as Pg

def Vs() -> Data:
  List<&2, U32>

def Num() -> Sh.Exp:
  Ma.And(Ma.V(Ma.Code()), Ma.K(127))

def Sl(e: Sh.Exp) -> Sh.Exp:
  Sc.Exp.slice(e)

# the view and the slice, seen from any variables with the same base
def On(+v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat) -> Data:
  Gc.And({N.fits(Nu.n32(), size) == True{} : Bool}, Sc.View(v, bs, start, size))

def lift(+e: Sh.Exp, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +x: U32, +ok: V.Local(e), +b: Sc.Based(vs, start), sight: On(v, bs, start, size), h: R.Is(e, vs, v, x)) -> R.Is(Sl(e), vs, bs, x):
  (+f, +w) = sight
  Sc.exp(e, 0, 0, vs, v, bs, start, size, x, f, ok, b, w, h)

def on.of(+vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, se: V.Sees(vs, v, bs, start, size)) -> On(v, bs, start, size):
  (+f, s1) = se
  (_, +w) = s1
  (f, w)

# The operation
# -------------

def Brings(+n: U32) -> Sh.Code:
  Ma.Goto(Ma.K(n))

def Good(+n: U32) -> Sh.Code:
  Ma.Let(Ma.RL(), Ma.Y(), Ma.Let(Ma.RH(), Ma.YH(), Ma.Jump(Ma.X(), Ma.K(n))))

def Stops() -> Sh.Code:
  Ma.Stop(Ma.K(6))

# the variables after Stop
def Off(+xs: Vs()) -> Vs():
  Me.With(U32, xs, Ma.Run(), 0, 0)

def stops(+k: U32, +xs: Vs(), +bs: Mm.Buffers, +start: U32, +cs: Mm.Buffers, +b: Sc.Based(xs, start), +w: {Me.Write(bs, 0, start, 6) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> Gt.Runs(G.Group.slice(Stops()), k, k, xs, bs, Off(xs), cs):
  R.put(q => {q == Some{Me.St{Off(xs), cs}} : R.End()}, 0, G.Group.index(0, Ma.K(0)), Ma.K(6), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), k, k, xs, bs, start, 6, cs,
    (%Hf.u32.add.zero(start) : R.Is(G.Group.index(0, Ma.K(0)), xs, bs, _); Sc.index(0, Ma.K(0), 0, xs, bs, start, 0, {==}, b, {==})), {==}, w, {==})

def brings(+n: U32, +k: U32, +xs: Vs(), +bs: Mm.Buffers, +start: U32, +cs: Mm.Buffers, +b: Sc.Based(xs, start), +w: {Me.Write(bs, 0, start, 6) == Some{cs} : Maybe<&2, Mm.Buffers>}, +t: R.Is(Sl(Pg.Test()), xs, bs, 0)) -> Gt.Runs(G.Group.slice(Brings(n)), k, k, xs, bs, Off(xs), cs):
  R.if.no(q => {q == Some{Me.St{Off(xs), cs}} : R.End()}, Sl(Pg.Test()), G.Group.slice(Good(n)), G.Group.slice(Stops()), Ma.End(), k, k, xs, bs, 0, t, {==},
    R.then(q => {q == Some{Me.St{Off(xs), cs}} : R.End()}, R.Run(G.Group.slice(Stops()), k, k, xs, bs), Ma.End(), k, k, Off(xs), cs, stops(k, xs, bs, start, cs, b, w), {==}))

# what the turn of the machine is at: the operation k, and no function for it
def Jump.kind(+k: U32, +xs: Vs(), +v: Mm.Buffers) -> Data:
  Gc.Alt({k == 65 : U32}, Gc.And({k == 66 : U32}, Gt.Marked.quiet(Ma.Y(), Ma.YH(), Gt.Goto.also(), xs, v)))

def Trap(+k: U32, +xs: Vs(), +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(R.Is(Num(), xs, v, k), R.Is(Pg.Test(), xs, v, 0)), Gc.And(Gc.And(S.Vars.has(xs, G.Goes(), 0), Gc.And(S.Vars.has(xs, G.Again(), 0), S.Vars.has(xs, Ma.Many.var(), 0))), Jump.kind(k, xs, v)))

def frame.if(b: Bool, +xs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +b0: Sc.Based(xs, start), +sight: On(v, bs, start, size), h: Gt.Only(b, Gt.Zero(Ma.And(G.Flags(Ma.Y()), Ma.K(1)), xs, v))) -> Gt.Only(b, Gt.Zero(Ma.And(G.Flags(Sl(Ma.Y())), Ma.K(1)), xs, bs)):
  match b:
    case True{}:
      lift(Ma.And(G.Flags(Ma.Y()), Ma.K(1)), xs, v, bs, start, size, 0, {==}, b0, sight, h)
    case False{}:
      Unit{}

def quiet(+xs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +b: Sc.Based(xs, start), +sight: On(v, bs, start, size), h: Gt.Marked.quiet(Ma.Y(), Ma.YH(), Gt.Goto.also(), xs, v)) -> Gt.Marked.quiet(Sl(Ma.Y()), Sl(Ma.YH()), Sl(Gt.Goto.also()), xs, bs):
  (z, h1) = h
  (+f, h2) = h1
  (a, o) = h2
  (lift(Gt.Marked.goes(Gt.Goto.also()), xs, v, bs, start, size, 0, {==}, b, sight, z), (f, (lift(G.IsFrame(Ma.YH()), xs, v, bs, start, size, f, {==}, b, sight, a), frame.if(U32.is_ne(U32.and(f, 1), 0), xs, v, bs, start, size, b, sight, o))))

# the cases of the switch
def cases(+k: U32, +xs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +cs: Mm.Buffers, +b: Sc.Based(xs, start), +sight: On(v, bs, start, size), +w: {Me.Write(bs, 0, start, 6) == Some{cs} : Maybe<&2, Mm.Buffers>}, +t: R.Is(Pg.Test(), xs, v, 0), +g: S.Vars.has(xs, G.Goes(), 0), h: Jump.kind(k, xs, v)) -> Gt.Runs(G.Group.slice(G.Group.cases(Ma.Ops.all())), k, 0, xs, bs, Off(xs), cs):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, k, 65, e) : Gt.Runs(G.Group.slice(G.Group.cases(Ma.Ops.all())), _, 0, xs, bs, Off(xs), cs)
      brings(0, 65, xs, bs, start, cs, b, w, lift(Pg.Test(), xs, v, bs, start, size, 0, {==}, b, sight, t))
    case Inr{Tuple{+e, q}}:
      %Equal.sym(U32, k, 66, e) : Gt.Runs(G.Group.slice(G.Group.cases(Ma.Ops.all())), _, 0, xs, bs, Off(xs), cs)
      Gt.marked(G.Group.slice(Brings(1)), Sl(Ma.Y()), Sl(Ma.YH()), Sl(Gt.Goto.also()), 66, 66, xs, bs, Off(xs), cs, g, quiet(xs, v, bs, start, size, b, sight, q), brings(1, 66, xs, bs, start, cs, b, w, lift(Pg.Test(), xs, v, bs, start, size, 0, {==}, b, sight, t)))

# The end of the turn
# -------------------

def lows(+k: U32, +xs: Vs(), +v: Mm.Buffers, h: Jump.kind(k, xs, v)) -> Gc.And({U32.is_lt(k, 6) == False{} : Bool}, {U32.is_lt(k, 71) == True{} : Bool}):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, k, 65, e) : Gc.And({U32.is_lt(_, 6) == False{} : Bool}, {U32.is_lt(_, 71) == True{} : Bool})
      ({==}, {==})
    case Inr{Tuple{+e, _}}:
      %Equal.sym(U32, k, 66, e) : Gc.And({U32.is_lt(_, 6) == False{} : Bool}, {U32.is_lt(_, 71) == True{} : Bool})
      ({==}, {==})

def Rest() -> Sh.Code:
  G.Group.slice(Ma.Tested(Ks.Turn.tail()))

def Front() -> Sh.Code:
  G.Group.slice(G.When(Ma.Join(Ma.V(G.Goes()), Ma.V(G.Again())), G.Seq(G.When(Ma.V(G.Goes()), G.Jumps()), G.Top.late())))

# no value is given when Many is 0
def rests(+k: U32, +ys: Vs(), +z: Mm.Buffers, +a: R.Is(Num(), ys, z, k), +l6: {U32.is_lt(k, 6) == False{} : Bool}, +l7: {U32.is_lt(k, 71) == True{} : Bool}, +hm: S.Vars.has(ys, Ma.Many.var(), 0)) -> {R.Run(Rest(), 0, 0, ys, z) == R.Run(Ks.Turn.tail(), 0, 0, ys, z) : R.End()}:
  +b = {Sh.Code.if{Ks.Tested.e2(), Ma.End(), G.Group.slice(Ma.Floats()), G.Group.slice(Ma.Given())} : Sh.Code}
  +fin = {R.Run(Ks.Turn.tail(), 0, 0, ys, z) : R.End()}
  +two = {G.Group.slice(Ma.Let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.To()), Ma.V(Ma.PD())), 1), Ma.Put(0, Ma.V(Ma.U()), Ma.V(Ma.RL()), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()), Sh.Code.if{Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End())), Ma.End(), Ma.End()})))) : Sh.Code}
  +gi = {R.if.no(q => {q == Some{Me.St{ys, z}} : R.End()}, Ma.V(Ma.Many.var()), two, Ma.End(), Ma.End(), 0, 0, ys, z, 0, hm, {==}, {==}) : {R.Run(G.Group.slice(Ma.Given()), 0, 0, ys, z) == Some{Me.St{ys, z}} : R.End()}}
  +rb = {R.if.yes(q => {q == Some{Me.St{ys, z}} : R.End()}, Ks.Tested.e2(), Ma.End(), G.Group.slice(Ma.Floats()), G.Group.slice(Ma.Given()), 0, 0, ys, z, 1,
    R.bin(Sh.Bin.lt{}, Num(), Ma.K(71), ys, z, k, 71, 1, a, {==}, (%Equal.sym(Bool, U32.is_lt(k, 71), True{}, l7) : {Some{Me.Bit(_)} == Some{1} : Maybe<&2, U32>}; {==})), {==}, gi) : {R.Run(b, 0, 0, ys, z) == Some{Me.St{ys, z}} : R.End()}}
  R.if.no(q => {q == fin : R.End()}, Ks.Tested.e1(), G.Group.slice(Ks.Tested.b1()), b, Ks.Turn.tail(), 0, 0, ys, z, 0,
    R.bin(Sh.Bin.lt{}, Num(), Ma.K(6), ys, z, k, 6, 0, a, {==}, (%Equal.sym(Bool, U32.is_lt(k, 6), False{}, l6) : {Some{Me.Bit(_)} == Some{0} : Maybe<&2, U32>}; {==})), {==},
    R.then(q => {q == fin : R.End()}, R.Run(b, 0, 0, ys, z), Ks.Turn.tail(), 0, 0, ys, z, rb, {==}))

# the turn ends, as it does on the machine: Next is the next word of the program, and the lane runs no more
def Ended(+ys: Vs(), +z: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), ws => Gc.And(Gt.Runs(Ks.Turn.tail(), 0, 0, ys, z, ws, z), S.Vars.has(ws, Ma.Run(), 0)))

def Left.code() -> Sh.Code:
  Sh.Code.if{Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End()}

def left(b: Bool, +ys: Vs(), +z: Mm.Buffers, +n: U32, +x: U32, +hn: R.Is(Ma.V(Ma.Next()), ys, z, n), +hl: R.Is(Ma.V(Ma.Left()), Me.With(U32, ys, Ma.Pc(), 0, n), z, x), +r: Le.Room(ys), +hr: S.Vars.has(ys, Ma.Run(), 0), +c: {U32.is_ne(x, 0) == b : Bool}) -> Ended(ys, z):
  match b:
    case True{}:
      +zs = {Me.With(U32, ys, Ma.Pc(), 0, n) : Vs()}
      +ws = {Me.With(U32, zs, Ma.Left(), 0, U32.sub(x, 1)) : Vs()}
      (ws, (R.set(q => {q == Some{Me.St{ws, z}} : R.End()}, Ma.Pc(), Ma.V(Ma.Next()), Left.code(), 0, 0, ys, z, n, hn,
        R.if.yes(q => {q == Some{Me.St{ws, z}} : R.End()}, Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End(), 0, 0, zs, z, x, hl, c,
          R.then(q => {q == Some{Me.St{ws, z}} : R.End()}, R.Run(Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), 0, 0, zs, z), Ma.End(), 0, 0, ws, z,
            R.set(q => {q == Some{Me.St{ws, z}} : R.End()}, Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End(), 0, 0, zs, z, U32.sub(x, 1), R.bin(Sh.Bin.sub{}, Ma.V(Ma.Left()), Ma.K(1), zs, z, x, 1, U32.sub(x, 1), hl, {==}, {==}), {==}), {==}))),
        Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, Ma.Run(), 0), Me.At(U32, zs, Ma.Run(), 0), Some{0}, Le.with.other(zs, Ma.Left(), Ma.Run(), 0, U32.sub(x, 1), {==}), Equal.trans(Maybe<&2, U32>, Me.At(U32, zs, Ma.Run(), 0), Me.At(U32, ys, Ma.Run(), 0), Some{0}, Le.with.other(ys, Ma.Pc(), Ma.Run(), 0, n, {==}), hr))))
    case False{}:
      +zs = {Me.With(U32, ys, Ma.Pc(), 0, n) : Vs()}
      +ws = {Me.With(U32, zs, Ma.Run(), 0, 0) : Vs()}
      (ws, (R.set(q => {q == Some{Me.St{ws, z}} : R.End()}, Ma.Pc(), Ma.V(Ma.Next()), Left.code(), 0, 0, ys, z, n, hn,
        R.if.no(q => {q == Some{Me.St{ws, z}} : R.End()}, Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End(), 0, 0, zs, z, x, hl, c, {==})),
        Le.with.same(zs, Ma.Run(), 0, 0, Le.there.with(ys, Ma.Pc(), n, Ma.Run(), Le.there(ys, Ma.Run(), r, {==})))))

def ended(+ys: Vs(), +z: Mm.Buffers, +r: Le.Room(ys), +hr: S.Vars.has(ys, Ma.Run(), 0)) -> Ended(ys, z):
  +n = T.D(ys, Ma.Next())
  +x = T.D(ys, Ma.Left())
  left(U32.is_ne(x, 0), ys, z, n, x, T.held(ys, Ma.Next(), r, {==}), Equal.trans(Maybe<&2, U32>, Me.At(U32, Me.With(U32, ys, Ma.Pc(), 0, n), Ma.Left(), 0), Me.At(U32, ys, Ma.Left(), 0), Some{x}, Le.with.other(ys, Ma.Pc(), Ma.Left(), 0, n, {==}), T.held(ys, Ma.Left(), r, {==})), r, hr, {==})

# The turn
# --------

# the turn on the slice, from vs and bs: it sets variables and writes the 6 over the status
def Stopped(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +start: U32, +xs: Vs(), +cs: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), ws => Gc.And({Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, bs) == Some{Me.St{ws, cs}} : R.End()}, Gc.And(Gc.And({Me.Write(bs, 0, start, 6) == Some{cs} : Maybe<&2, Mm.Buffers>}, S.Vars.has(ws, Ma.Run(), 0)), Gc.And(J.Sets(vs, xs, Pt.Head.vars()), J.Sets(Off(xs), ws, [Ma.Pc(), Ma.Left(), Ma.Run()])))))

def kept(+xs: Vs(), +i: U32, +x: U32, +no: {U32.is_eq(Ma.Run(), i) == False{} : Bool}, +h: S.Vars.has(xs, i, x)) -> S.Vars.has(Off(xs), i, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, Off(xs), i, 0), Me.At(U32, xs, i, 0), Some{x}, Le.with.other(xs, Ma.Run(), i, 0, 0, no), h)

def num(+k: U32, +xs: Vs(), +v: Mm.Buffers, +cs: Mm.Buffers, +r: Le.Room(xs), +a: R.Is(Num(), xs, v, k)) -> R.Is(Num(), Off(xs), cs, k):
  Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Num(), 0, Off(xs), cs), Me.Exp.eval(Num(), 0, xs, v), Some{k},
    Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => Maybe.bind(&2, U32, U32, m, +a => Maybe.bind(&2, U32, U32, Some{127}, b => Me.Bin.eval(Sh.Bin.and{}, a, b))), Me.At(U32, Off(xs), Ma.Code(), 0), Me.At(U32, xs, Ma.Code(), 0), Le.with.other(xs, Ma.Run(), Ma.Code(), 0, 0, {==})), a)

def last(+n: U32, +k: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xs: Vs(), +cs: Mm.Buffers, +r: Le.Room(xs), +b: Sc.Based(xs, start), +sight: On(v, bs, start, size), +w: {Me.Write(bs, 0, start, 6) == Some{cs} : Maybe<&2, Mm.Buffers>}, +h: Gt.Runs(G.Group.slice(Ks.Turn.head()), 0, 0, vs, bs, xs, bs), +se: J.Sets(vs, xs, Pt.Head.vars()),
  +a: R.Is(Num(), xs, v, k), +t: R.Is(Pg.Test(), xs, v, 0), +g: S.Vars.has(xs, G.Goes(), 0), +ag: S.Vars.has(xs, G.Again(), 0), +m: S.Vars.has(xs, Ma.Many.var(), 0), +ki: Jump.kind(k, xs, v), e: Ended(Off(xs), cs)) -> Stopped(n, vs, bs, start, xs, cs):
  (+ws, e1) = e
  (+ta, +hr) = e1
  +ys = {Off(xs) : Vs()}
  +sl = {G.Group.slice(G.Group.turn()) : Sh.Code}
  +sw = {G.Group.slice(Gt.Group.sw()) : Sh.Code}
  +ll = lows(k, xs, v, ki)
  +a2 = {num(k, xs, v, cs, r, a) : R.Is(Num(), ys, cs, k)}
  +g2 = {kept(xs, G.Goes(), 0, {==}, g) : S.Vars.has(ys, G.Goes(), 0)}
  +q2 = {kept(xs, G.Again(), 0, {==}, ag) : S.Vars.has(ys, G.Again(), 0)}
  +m2 = {kept(xs, Ma.Many.var(), 0, {==}, m) : S.Vars.has(ys, Ma.Many.var(), 0)}
  +re = {Equal.trans(R.End(), R.Run(Rest(), 0, 0, ys, cs), R.Run(Ks.Turn.tail(), 0, 0, ys, cs), Some{Me.St{ws, cs}}, rests(k, ys, cs, a2, K.p2.fst({U32.is_lt(k, 6) == False{} : Bool}, {U32.is_lt(k, 71) == True{} : Bool}, ll), K.p2.snd({U32.is_lt(k, 6) == False{} : Bool}, {U32.is_lt(k, 71) == True{} : Bool}, ll), m2), ta) : Gt.Runs(Rest(), 0, 0, ys, cs, ws, cs)}
  +fr = {Gt.leave(Ma.Join(Ma.V(G.Goes()), Ma.V(G.Again())), G.Group.slice(G.Seq(G.When(Ma.V(G.Goes()), G.Jumps()), G.Top.late())), 0, 0, ys, cs, 0, R.bin(Sh.Bin.or{}, Ma.V(G.Goes()), Ma.V(G.Again()), ys, cs, 0, 0, 0, g2, q2, {==}), {==}) : Gt.Runs(Front(), 0, 0, ys, cs, ys, cs)}
  +tl = {Gt.both(Front(), Rest(), 0, 0, ys, cs, ys, cs, ws, cs, fr, re) : Gt.Runs(G.Group.slice(Gt.Group.tail()), 0, 0, ys, cs, ws, cs)}
  +sr = {Equal.trans(R.End(), R.Run(sw, 0, 0, xs, bs), R.Run(G.Group.slice(Gt.Group.tail()), 0, 0, ys, cs), Some{Me.St{ws, cs}},
    Gt.chosen(G.Group.slice(G.Group.cases(Ma.Ops.all())), G.Group.slice(Gt.Group.tail()), k, xs, bs, ys, cs, lift(Num(), xs, v, bs, start, size, k, {==}, b, sight, a), cases(k, xs, v, bs, start, size, cs, b, sight, w, t, g, ki)), tl) : Gt.Runs(sw, 0, 0, xs, bs, ws, cs)}
  +tu = {Equal.trans(R.End(), R.Run(Ks.Seq(G.Group.slice(Ks.Turn.head()), sw), 0, 0, vs, bs), R.Then(R.Run(G.Group.slice(Ks.Turn.head()), 0, 0, vs, bs), sw, 0, 0), Some{Me.St{ws, cs}}, Gt.seq(G.Group.slice(Ks.Turn.head()), sw, 0, 0, vs, bs, {==}),
    R.then(q => {q == Some{Me.St{ws, cs}} : R.End()}, R.Run(G.Group.slice(Ks.Turn.head()), 0, 0, vs, bs), sw, 0, 0, xs, bs, h, sr)) : Gt.Runs(sl, 0, 0, vs, bs, ws, cs)}
  (ws, (Equal.trans(R.End(), Me.Code.run(sl, n, 0, 0, vs, bs), R.Run(sl, 0, 0, vs, bs), Some{Me.St{ws, cs}}, Any.code(sl, n, 0, 0, vs, bs, {==}), tu),
    ((w, hr), (se, K.p2.snd({cs == cs : Mm.Buffers}, J.Sets(ys, ws, [Ma.Pc(), Ma.Left(), Ma.Run()]), Ol.run(Ks.Turn.tail(), [Ma.Pc(), Ma.Left(), Ma.Run()], 0, 0, ys, cs, ws, cs, {==}, {==}, ta))))))

# the status is there, and can be written
def writes(+v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, sight: On(v, bs, start, size), +z: {Me.Read(v, 0, 0) == Some{0} : Maybe<&2, U32>}) -> Gc.And({Me.Read(bs, 0, start) == Some{0} : Maybe<&2, U32>}, W.Can(bs, 0, start, 6)):
  (+f, +w) = sight
  +a = {(%Hf.u32.add.zero(start) : {Me.Read(bs, 0, _) == Some{0} : Maybe<&2, U32>}; Sc.read.zero(v, bs, start, size, 0, 0, f, w, z)) : {Me.Read(bs, 0, start) == Some{0} : Maybe<&2, U32>}}
  (a, W.can.of(bs, 0, start, 6, Sc.read.has(Mm.Buffers.at(bs, 0), start, 0, a)))

def Passes(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +start: U32, +xs: Vs()) -> Data:
  Gc.And({Me.Read(bs, 0, start) == Some{0} : Maybe<&2, U32>}, Hp.Ex(Mm.Buffers, cs => Stopped(n, vs, bs, start, xs, cs)))

def headed(+n: U32, +k: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xs: Vs(), +l: Tl.Long(Me.St{vs, bs}), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v), +sight: On(v, bs, start, size), tr: Trap(k, xs, v), e: V.Ended(Ks.Turn.head(), 0, vs, bs, xs, v, start, size), wr: Gc.And({Me.Read(bs, 0, start) == Some{0} : Maybe<&2, U32>}, W.Can(bs, 0, start, 6))) -> Passes(n, vs, bs, start, xs):
  match tr e wr:
    case Tuple{Tuple{+a, +t}, Tuple{Tuple{+g, Tuple{+ag, +m}}, +ki}} Tuple{+c0, Tuple{+e1, Tuple{_, Tuple{+b, _}}}} Tuple{+rd, Tuple{+cs, +w}}:
      +ol = {Ol.run(G.Group.slice(Ks.Turn.head()), Pt.Head.vars(), 0, 0, vs, bs, xs, c0, {==}, {==}, e1) : Ol.Res(Pt.Head.vars(), vs, bs, xs, c0)}
      +eq = {K.p2.fst({c0 == bs : Mm.Buffers}, J.Sets(vs, xs, Pt.Head.vars()), ol) : {c0 == bs : Mm.Buffers}}
      +h1 = {(%eq : Gt.Runs(G.Group.slice(Ks.Turn.head()), 0, 0, vs, bs, xs, _); e1) : Gt.Runs(G.Group.slice(Ks.Turn.head()), 0, 0, vs, bs, xs, bs)}
      +r = {T.room.run(Ks.Turn.head(), vs, v, xs, v, h, l) : Le.Room(xs)}
      +r2 = {Le.room.puts([Le.Known{Ma.Run(), 0}], xs, r) : Le.Room(Off(xs))}
      (rd, (cs, last(n, k, vs, v, bs, start, size, xs, cs, r, b, sight, w, h1, K.p2.snd({c0 == bs : Mm.Buffers}, J.Sets(vs, xs, Pt.Head.vars()), ol), a, t, g, ag, m, ki, ended(Off(xs), cs, r2, Le.with.same(xs, Ma.Run(), 0, 0, Le.there(xs, Ma.Run(), r, {==}))))))

# LEMMA
def pass(+n: U32, +k: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xs: Vs(), +l: Tl.Long(Me.St{vs, bs}), +se: V.Sees(vs, v, bs, start, size), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v), +tr: Trap(k, xs, v), +z: {Me.Read(v, 0, 0) == Some{0} : Maybe<&2, U32>}) -> Passes(n, vs, bs, start, xs):
  +sight = {on.of(vs, v, bs, start, size, se) : On(v, bs, start, size)}
  headed(n, k, vs, v, bs, start, size, xs, l, h, sight, tr, V.does(Ks.Turn.head(), 0, vs, v, bs, xs, v, start, size, {==}, se, h), writes(v, bs, start, size, sight, z))
