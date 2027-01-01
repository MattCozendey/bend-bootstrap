# What one turn of a hop is for the state
# =======================================
#
# ./lanes_hops.bend says of each turn of a way that it is inside a function, or the jump to the next one. The state asks (./lanes_turns.bend): was the turn a return from a collection, and was it a jump that is sure.
#
#   inside   a turn inside a function, which begins with turns left (Alive): it was no return from a collection, or it trapped. And it was no jump that is sure (Unsure)
#   jump     a turn with a jump by the number of its function: no return from a collection. By a word: it is one just when this word is the header of a function (1920)
#
# Alive is needed: without turns left each jump stops the machine, so Hop.halts of ../../Machine/proofs/host/rule.bend lets each of them be.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U32p
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_over_run.bend as Ov

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Same(+w: U32, +ws: Vs(), +vs: Vs()) -> Data:
  {Me.At(U32, ws, w, 0) == Me.At(U32, vs, w, 0) : Mu()}

# The end of a turn
# -----------------

def Less() -> Sh.Code:
  Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End())

def Halt() -> Sh.Code:
  Ma.Let(Ma.Run(), Ma.K(0), Ma.End())

def nothing(m: R.End(), +k: U32, +i: U32) -> {R.Then(m, Ma.End(), k, i) == m : R.End()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{_, _}}:
      {==}

# with turns left, the end of a turn leaves Run
def left.run(+xs: Vs(), +v: Bs(), +ws: Vs(), +u: Bs(), +k: U32, +h: La.V(xs, Ma.Left(), k), +n: {U32.is_ne(k, 0) == True{} : Bool}, +q: Gt.Runs(Sh.Code.if{Ma.V(Ma.Left()), Less(), Halt(), Ma.End()}, 0, 0, xs, v, ws, u)) -> Same(Ma.Run(), ws, xs):
  +e = {R.if.yes(o => {o == R.Run(Less(), 0, 0, xs, v) : R.End()}, Ma.V(Ma.Left()), Less(), Halt(), Ma.End(), 0, 0, xs, v, k, h, n, nothing(R.Run(Less(), 0, 0, xs, v), 0, 0)) : {R.Run(Sh.Code.if{Ma.V(Ma.Left()), Less(), Halt(), Ma.End()}, 0, 0, xs, v) == R.Run(Less(), 0, 0, xs, v) : R.End()}}
  Ts.stays(Less(), 0, 0, Ma.Run(), xs, v, Me.St{ws, u}, {==}, (%e : {_ == Some{Me.St{ws, u}} : R.End()}; q))

def tail.run(+vs: Vs(), +v: Bs(), +ws: Vs(), +u: Bs(), +k: U32, +h: La.V(vs, Ma.Left(), k), +n: {U32.is_ne(k, 0) == True{} : Bool}, +run: Gt.Runs(Ks.Turn.tail(), 0, 0, vs, v, ws, u)) -> Same(Ma.Run(), ws, vs):
  X.given(U32, Me.St, Same(Ma.Run(), ws, vs), Me.Exp.eval(Ma.V(Ma.Next()), 0, vs, v), y => R.Run(Sh.Code.if{Ma.V(Ma.Left()), Less(), Halt(), Ma.End()}, 0, 0, Me.With(U32, vs, Ma.Pc(), 0, y), v), Me.St{ws, u}, run,
    +y => +p => +q => Equal.trans(Mu(), Me.At(U32, ws, Ma.Run(), 0), Me.At(U32, Me.With(U32, vs, Ma.Pc(), 0, y), Ma.Run(), 0), Me.At(U32, vs, Ma.Run(), 0),
      left.run(Me.With(U32, vs, Ma.Pc(), 0, y), v, ws, u, k, Equal.trans(Mu(), Me.At(U32, Me.With(U32, vs, Ma.Pc(), 0, y), Ma.Left(), 0), Me.At(U32, vs, Ma.Left(), 0), Some{k}, Le.with.other(vs, Ma.Pc(), Ma.Left(), 0, y, {==}), h), n, q),
      Le.with.other(vs, Ma.Pc(), Ma.Run(), 0, y, {==})))

# a code with no store leaves the memory
def Quiet(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Quiet(d)
    case Sh.Code.if{_, a, b, d}:
      Quiet(a) && (Quiet(b) && Quiet(d))
    case _:
      False{}

def St.bs(s: Me.St) -> Bs():
  match s:
    case Me.St{_, bs}:
      bs

def quiet.fork(b: Bool, +v: Bs(), +A: R.End(), +B: R.End(), +s: Me.St, run: {Bool.pick(R.End(), b, A, B) == Some{s} : R.End()}, f: {A == Some{s} : R.End()} -> {St.bs(s) == v : Bs()}, g: {B == Some{s} : R.End()} -> {St.bs(s) == v : Bs()}) -> {St.bs(s) == v : Bs()}:
  match b:
    case True{}:
      f(run)
    case False{}:
      g(run)

def quiet(c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Bs(), +s: Me.St, +ok: {Quiet(c) == True{} : Bool}, +run: {R.Run(c, k, i, vs, v) == Some{s} : R.End()}) -> {St.bs(s) == v : Bs()}:
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{vs, v}, s, run) : {St.bs(_) == v : Bs()}
      {==}
    case Sh.Code.set{+x, +e, +d}:
      X.given(U32, Me.St, {St.bs(s) == v : Bs()}, Me.Exp.eval(e, 0, vs, v), y => R.Run(d, k, i, Me.With(U32, vs, x, 0, y), v), s, run, y => p => r => quiet(d, k, i, Me.With(U32, vs, x, 0, y), v, s, ok, r))
    case Sh.Code.if{+t, +a, +b, +d}:
      +ok2 = {K.and.r(Quiet(a), Quiet(b) && Quiet(d), ok) : {(Quiet(b) && Quiet(d)) == True{} : Bool}}
      X.given(U32, Me.St, {St.bs(s) == v : Bs()}, Me.Exp.eval(t, 0, vs, v), z => R.Then(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), d, k, i), s, run, z => p => r =>
        C.ran({St.bs(s) == v : Bs()}, Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => R.Run(d, k, i, ws, ds), s, r, +ws => +u => h => r2 =>
          Equal.trans(Bs(), St.bs(s), u, v, quiet(d, k, i, ws, u, s, K.and.r(Quiet(b), Quiet(d), ok2), r2),
            quiet.fork(U32.is_ne(z, 0), v, R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v), Me.St{ws, u}, h, ha => quiet(a, k, i, vs, v, Me.St{ws, u}, K.and.l(Quiet(a), Quiet(b) && Quiet(d), ok), ha), hb => quiet(b, k, i, vs, v, Me.St{ws, u}, K.and.l(Quiet(b), Quiet(d), ok2), hb)))))
    case Sh.Code.put{_, _, _, _}:
      K.ff({St.bs(s) == v : Bs()}, ok)
    case Sh.Code.switch{_, _, _}:
      K.ff({St.bs(s) == v : Bs()}, ok)
    case Sh.Code.case{_, _}:
      K.ff({St.bs(s) == v : Bs()}, ok)

# What a turn gives, it stores
# ----------------------------

def Gives() -> Sh.Code:
  Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()}

# with the number of a jump, and nothing to give, it stores nothing
def gives.none(+zs: Vs(), +w: Bs(), +k: U32, +a: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), zs, w, k), +l: {U32.is_lt(k, 71) == True{} : Bool}, +m: La.V(zs, Ma.Many.var(), 0)) -> {R.Run(Gives(), 0, 0, zs, w) == Some{Me.St{zs, w}} : R.End()}:
  R.if.yes(o => {o == Some{Me.St{zs, w}} : R.End()}, Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given(), 0, 0, zs, w, 1,
    R.bin(Sh.Bin.lt{}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71), zs, w, k, 71, 1, a, {==}, (%Equal.sym(Bool, U32.is_lt(k, 71), True{}, l) : {Some{Me.Bit(_)} == Some{1} : Mu()}; {==})), {==},
    (%Equal.sym(Mu(), Me.At(U32, zs, Ma.Many.var(), 0), Some{0}, m) : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(R.End(), U32.is_ne(x, 0),
        R.Run(Ma.Let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.To()), Ma.V(Ma.PD())), 1), Ma.Put(0, Ma.V(Ma.U()), Ma.V(Ma.RL()), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()),
          Sh.Code.if{Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End())), Ma.End(), Ma.End()}))), 0, 0, zs, w),
        R.Run(Ma.End(), 0, 0, zs, w)), ws => ds => R.Run(Ma.End(), 0, 0, ws, ds))) == Some{Me.St{zs, w}} : R.End()}; {==}))

# The five operations
# -------------------

# the operation leaves Run, or it says 6 and has nothing to give
def Left(+xs: Vs(), +zs: Vs(), +w: Bs()) -> Data:
  Gc.Alt(Same(Ma.Run(), zs, xs), Gc.And({Me.Read(w, 0, 0) == Some{6} : Mu()}, Same(Ma.Many.var(), zs, xs)))

def jump.ran(+j: U32, +k: U32, +i: U32, +xs: Vs(), +y: Bs(), +zs: Vs(), +w: Bs(), +run: Gt.Runs(Ma.Jump(Ma.V(Ma.PD()), Ma.K(j)), k, i, xs, y, zs, w)) -> Left(xs, zs, w):
  Inl{Ts.stays(Ma.Jump(Ma.V(Ma.PD()), Ma.K(j)), k, i, Ma.Run(), xs, y, Me.St{zs, w}, {==}, run)}

def Goes(+j: U32) -> Sh.Code:
  Ma.Let(Ma.RL(), Ma.Y(), Ma.Let(Ma.RH(), Ma.YH(), Ma.Jump(Ma.X(), Ma.K(j))))

def stop.said(+k: U32, +i: U32, +xs: Vs(), +y: Bs(), +zs: Vs(), +w: Bs(), +run: Gt.Runs(Ma.Stop(Ma.K(6)), k, i, xs, y, zs, w)) -> {Me.Read(w, 0, 0) == Some{6} : Mu()}:
  X.given(Bs(), Me.St, {Me.Read(w, 0, 0) == Some{6} : Mu()}, Me.Write(y, 0, 0, 6), cs => R.Run(Halt(), k, i, xs, cs), Me.St{zs, w}, run,
    +cs => +p => +q => (%Equal.sym(Bs(), w, cs, quiet(Halt(), k, i, xs, cs, Me.St{zs, w}, {==}, q)) : {Me.Read(_, 0, 0) == Some{6} : Mu()}; W.there(y, 0, 0, 6, cs, p)))

def goto.pick(b: Bool, +j: U32, +k: U32, +i: U32, +xs: Vs(), +y: Bs(), +zs: Vs(), +w: Bs(), +q: {Bool.pick(R.End(), b, R.Run(Goes(j), k, i, xs, y), R.Run(Ma.Stop(Ma.K(6)), k, i, xs, y)) == Some{Me.St{zs, w}} : R.End()}) -> Left(xs, zs, w):
  match b:
    case True{}:
      Inl{Ts.stays(Goes(j), k, i, Ma.Run(), xs, y, Me.St{zs, w}, {==}, q)}
    case False{}:
      Inr{(stop.said(k, i, xs, y, zs, w, q), Ts.stays(Ma.Stop(Ma.K(6)), k, i, Ma.Many.var(), xs, y, Me.St{zs, w}, {==}, q))}

def goto.ran(+j: U32, +k: U32, +i: U32, +xs: Vs(), +y: Bs(), +zs: Vs(), +w: Bs(), +run: Gt.Runs(Ma.Goto(Ma.K(j)), k, i, xs, y, zs, w)) -> Left(xs, zs, w):
  +t = {Ma.Eq(Sh.Exp.at{3, Ma.X()}, Ma.V(Ma.PD())) : Sh.Exp}
  X.given(U32, Me.St, Left(xs, zs, w), Me.Exp.eval(t, 0, xs, y), z => R.Then(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(Goes(j), k, i, xs, y), R.Run(Ma.Stop(Ma.K(6)), k, i, xs, y)), Ma.End(), k, i), Me.St{zs, w}, run,
    +z => +p => +r => goto.pick(U32.is_ne(z, 0), j, k, i, xs, y, zs, w, (%(nothing(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(Goes(j), k, i, xs, y), R.Run(Ma.Stop(Ma.K(6)), k, i, xs, y)), k, i)) : {_ == Some{Me.St{zs, w}} : R.End()}; r)))

# The turn behind its head
# ------------------------

# the machine has Run as before, or the turn trapped
def Went(+xs: Vs(), +ws: Vs(), +u: Bs()) -> Data:
  Gc.Alt(Same(Ma.Run(), ws, xs), {Me.Read(u, 0, 0) == Some{6} : Mu()})

def same.has(+w: U32, +ws: Vs(), +vs: Vs(), +x: U32, +e: Same(w, ws, vs), +h: La.V(vs, w, x)) -> La.V(ws, w, x):
  Equal.trans(Mu(), Me.At(U32, ws, w, 0), Me.At(U32, vs, w, 0), Some{x}, e, h)

# what is there before the end of the turn
def Here(+k: U32, +xs: Vs(), +zs: Vs(), +y: Bs(), +l: U32) -> Data:
  Gc.And(R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), zs, y, k), Gc.And(La.V(zs, Ma.Left(), l), La.V(xs, Ma.Many.var(), 0)))

def last.at(+k: U32, +l: U32, +xs: Vs(), +zs: Vs(), +w: Bs(), +as: Vs(), +b: Bs(), +ws: Vs(), +u: Bs(), +n: {U32.is_ne(l, 0) == True{} : Bool}, +l71: {U32.is_lt(k, 71) == True{} : Bool}, +he: Here(k, xs, zs, w, l), +p: {R.Run(Gives(), 0, 0, zs, w) == Some{Me.St{as, b}} : R.End()}, +q: Gt.Runs(Ks.Turn.tail(), 0, 0, as, b, ws, u), h: Left(xs, zs, w)) -> Went(xs, ws, u):
  match he h:
    case Tuple{_, Tuple{+hl, _}} Inl{+r}:
      +s1 = {Ts.stays(Gives(), 0, 0, Ma.Left(), zs, w, Me.St{as, b}, {==}, p) : Same(Ma.Left(), as, zs)}
      +s2 = {Ts.stays(Gives(), 0, 0, Ma.Run(), zs, w, Me.St{as, b}, {==}, p) : Same(Ma.Run(), as, zs)}
      Inl{Equal.trans(Mu(), Me.At(U32, ws, Ma.Run(), 0), Me.At(U32, as, Ma.Run(), 0), Me.At(U32, xs, Ma.Run(), 0), tail.run(as, b, ws, u, l, same.has(Ma.Left(), as, zs, l, s1, hl), n, q),
        Equal.trans(Mu(), Me.At(U32, as, Ma.Run(), 0), Me.At(U32, zs, Ma.Run(), 0), Me.At(U32, xs, Ma.Run(), 0), s2, r))}
    case Tuple{+a, Tuple{_, +hm}} Inr{Tuple{+six, +sm}}:
      +e = {Equal.trans(R.End(), Some{Me.St{zs, w}}, R.Run(Gives(), 0, 0, zs, w), Some{Me.St{as, b}}, Equal.sym(R.End(), R.Run(Gives(), 0, 0, zs, w), Some{Me.St{zs, w}}, gives.none(zs, w, k, a, l71, same.has(Ma.Many.var(), zs, xs, 0, sm, hm))), p) : {Some{Me.St{zs, w}} == Some{Me.St{as, b}} : R.End()}}
      +eb = {(%K.some.inj(Me.St, Me.St{zs, w}, Me.St{as, b}, e) : {w == St.bs(_) : Bs()}; {==}) : {w == b : Bs()}}
      Inr{(%Equal.sym(Bs(), u, b, quiet(Ks.Turn.tail(), 0, 0, as, b, Me.St{ws, u}, {==}, q)) : {Me.Read(_, 0, 0) == Some{6} : Mu()}; (%eb : {Me.Read(_, 0, 0) == Some{6} : Mu()}; six))}

def last(+k: U32, +l: U32, +xs: Vs(), +zs: Vs(), +w: Bs(), +ws: Vs(), +u: Bs(), +n: {U32.is_ne(l, 0) == True{} : Bool}, +l6: {U32.is_lt(k, 6) == False{} : Bool}, +l71: {U32.is_lt(k, 71) == True{} : Bool}, +he: Here(k, xs, zs, w, l), +q: Gt.Runs(Ma.Tested(Ks.Turn.tail()), 0, 0, zs, w, ws, u), +h: Left(xs, zs, w)) -> Went(xs, ws, u):
  C.ran(Went(xs, ws, u), R.Run(Gives(), 0, 0, zs, w), as => b => R.Run(Ks.Turn.tail(), 0, 0, as, b), Me.St{ws, u}, (%Ts.tested.no(zs, w, k, K.p2.fst(R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), zs, w, k), Gc.And(La.V(zs, Ma.Left(), l), La.V(xs, Ma.Many.var(), 0)), he), l6) : {_ == Some{Me.St{ws, u}} : R.End()}; q),
    +as => +b => +p => +r => last.at(k, l, xs, zs, w, as, b, ws, u, n, l71, he, p, r, h))

def code.low(+zs: Vs(), +w: Bs(), +c: U32, +k: U32, +hc: La.V(zs, Ma.Code(), c), +ek: {U32.and(c, 127) == k : U32}) -> R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), zs, w, k):
  %ek : R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), zs, w, _)
  Ov.code.is(zs, w, c, hc)

# the operation with the number k has the code body
def sw(+k: U32, +body: Sh.Code, +c: U32, +l: U32, +xs: Vs(), +y: Bs(), +ws: Vs(), +u: Bs(), +hc: La.V(xs, Ma.Code(), c), +ek: {U32.and(c, 127) == k : U32}, +hl: La.V(xs, Ma.Left(), l), +hm: La.V(xs, Ma.Many.var(), 0), +n: {U32.is_ne(l, 0) == True{} : Bool}, +l6: {U32.is_lt(k, 6) == False{} : Bool}, +l71: {U32.is_lt(k, 71) == True{} : Bool},
  +kc: Ts.Yes(Ts.Code.keeps(body, Ma.Code())), +kl: Ts.Yes(Ts.Code.keeps(body, Ma.Left())), +e: {R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y) == R.Run(body, k, k, xs, y) : R.End()}, f: @+zs: Vs() -> @+w: Bs() -> @+r: Gt.Runs(body, k, k, xs, y, zs, w) -> Left(xs, zs, w), +run: Gt.Runs(Ks.Turn.sw(), 0, 0, xs, y, ws, u)) -> Went(xs, ws, u):
  +s = {R.switch(o => {o == R.Then(R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y), Ma.Tested(Ks.Turn.tail()), 0, 0) : R.End()}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(Ks.Turn.tail()), 0, 0, xs, y, k, code.low(xs, y, c, k, hc, ek), {==}) : {R.Run(Ks.Turn.sw(), 0, 0, xs, y) == R.Then(R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y), Ma.Tested(Ks.Turn.tail()), 0, 0) : R.End()}}
  C.ran(Went(xs, ws, u), R.Run(body, k, k, xs, y), zs => w => R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, zs, w), Me.St{ws, u}, (%e : {R.Then(_, Ma.Tested(Ks.Turn.tail()), 0, 0) == Some{Me.St{ws, u}} : R.End()}; (%s : {_ == Some{Me.St{ws, u}} : R.End()}; run)),
    +zs => +w => +p => +q => last(k, l, xs, zs, w, ws, u, n, l6, l71,
      (code.low(zs, w, c, k, same.has(Ma.Code(), zs, xs, c, Ts.stays(body, k, k, Ma.Code(), xs, y, Me.St{zs, w}, kc, p), hc), ek), (same.has(Ma.Left(), zs, xs, l, Ts.stays(body, k, k, Ma.Left(), xs, y, Me.St{zs, w}, kl, p), hl), hm)), q, f(zs)(w)(p)))

# c goes to a function: by the number of it (jump, jump_one, jump_two), or by a word (goto, goto_one)
def Jumps(+c: U32) -> Data:
  Gc.Alt({U32.and(c, 127) == 62 : U32}, Gc.Alt({U32.and(c, 127) == 63 : U32}, {U32.and(c, 127) == 64 : U32}))

def Gotos(+c: U32) -> Data:
  Gc.Alt({U32.and(c, 127) == 65 : U32}, {U32.and(c, 127) == 66 : U32})

def goes(+c: U32, +l: U32, +xs: Vs(), +y: Bs(), +ws: Vs(), +u: Bs(), +hc: La.V(xs, Ma.Code(), c), +hl: La.V(xs, Ma.Left(), l), +hm: La.V(xs, Ma.Many.var(), 0), +n: {U32.is_ne(l, 0) == True{} : Bool}, +run: Gt.Runs(Ks.Turn.sw(), 0, 0, xs, y, ws, u), h: Gc.Alt(Jumps(c), Gotos(c))) -> Went(xs, ws, u):
  match h:
    case Inl{Inl{+e}}:
      sw(62, Ma.Jump(Ma.V(Ma.PD()), Ma.K(0)), c, l, xs, y, ws, u, hc, e, hl, hm, n, {==}, {==}, {==}, {==}, {==}, zs => w => r => jump.ran(0, 62, 62, xs, y, zs, w, r), run)
    case Inl{Inr{Inl{+e}}}:
      sw(63, Ma.Jump(Ma.V(Ma.PD()), Ma.K(1)), c, l, xs, y, ws, u, hc, e, hl, hm, n, {==}, {==}, {==}, {==}, {==}, zs => w => r => jump.ran(1, 63, 63, xs, y, zs, w, r), run)
    case Inl{Inr{Inr{+e}}}:
      sw(64, Ma.Jump(Ma.V(Ma.PD()), Ma.K(2)), c, l, xs, y, ws, u, hc, e, hl, hm, n, {==}, {==}, {==}, {==}, {==}, zs => w => r => jump.ran(2, 64, 64, xs, y, zs, w, r), run)
    case Inr{Inl{+e}}:
      sw(65, Ma.Goto(Ma.K(0)), c, l, xs, y, ws, u, hc, e, hl, hm, n, {==}, {==}, {==}, {==}, {==}, zs => w => r => goto.ran(0, 65, 65, xs, y, zs, w, r), run)
    case Inr{Inr{+e}}:
      sw(66, Ma.Goto(Ma.K(1)), c, l, xs, y, ws, u, hc, e, hl, hm, n, {==}, {==}, {==}, {==}, {==}, zs => w => r => goto.ran(1, 66, 66, xs, y, zs, w, r), run)
