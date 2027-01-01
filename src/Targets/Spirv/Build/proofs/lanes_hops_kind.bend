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
import ../../Machine/proofs/asks_turn.bend as At
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ./lanes_walk_more.bend as Wm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_turns.bend as Tu
import ./lanes_over_run.bend as Ov
import ./lanes_sprung.bend as Sp
import ./lanes_walks_view.bend as Wv
import ./lanes_steps.bend as Ls
import ./lanes_hops.bend as Ho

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

# The turn
# --------

def went.back(+vs: Vs(), +xs: Vs(), +ws: Vs(), +u: Bs(), +s: Same(Ma.Run(), xs, vs), h: Went(xs, ws, u)) -> Went(vs, ws, u):
  match h:
    case Inl{+r}:
      Inl{Equal.trans(Mu(), Me.At(U32, ws, Ma.Run(), 0), Me.At(U32, xs, Ma.Run(), 0), Me.At(U32, vs, Ma.Run(), 0), r, s)}
    case Inr{+r}:
      Inr{r}

def turn.by(+l: U32, +vs: Vs(), +v: Bs(), +xs: Vs(), +y: Bs(), +ws: Vs(), +u: Bs(), +full: Gt.Full(vs), +hl: La.V(vs, Ma.Left(), l), +n: {U32.is_ne(l, 0) == True{} : Bool}, +c: U32, +hc: La.V(ws, Ma.Code(), c), +h: Gc.Alt(Jumps(c), Gotos(c)), +p: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, y), +q: Gt.Runs(Ks.Turn.sw(), 0, 0, xs, y, ws, u), +ey: {y == v : Bs()}) -> Went(vs, ws, u):
  +cx = {Equal.trans(Mu(), Me.At(U32, xs, Ma.Code(), 0), Me.At(U32, ws, Ma.Code(), 0), Some{c}, Equal.sym(Mu(), Me.At(U32, ws, Ma.Code(), 0), Me.At(U32, xs, Ma.Code(), 0), Ts.stays(Ks.Turn.sw(), 0, 0, Ma.Code(), xs, y, Me.St{ws, u}, {==}, q)), hc) : La.V(xs, Ma.Code(), c)}
  +sr = {Ts.stays(Ks.Turn.head(), 0, 0, Ma.Run(), vs, v, Me.St{xs, y}, {==}, p) : Same(Ma.Run(), xs, vs)}
  went.back(vs, xs, ws, u, sr, goes(c, l, xs, y, ws, u, cx, same.has(Ma.Left(), xs, vs, l, Ts.stays(Ks.Turn.head(), 0, 0, Ma.Left(), vs, v, Me.St{xs, y}, {==}, p), hl), At.many(vs, v, xs, full, (%ey : Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, _); p)), n, q, h))

# LEMMA: a turn with such a jump, and with turns left, goes on as before, or it trapped
def turn(+l: U32, +vs: Vs(), +v: Bs(), +ws: Vs(), +u: Bs(), +full: Gt.Full(vs), +hl: La.V(vs, Ma.Left(), l), +n: {U32.is_ne(l, 0) == True{} : Bool}, +c: U32, +hc: La.V(ws, Ma.Code(), c), +h: Gc.Alt(Jumps(c), Gotos(c)), +run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> Went(vs, ws, u):
  C.ran(Went(vs, ws, u), R.Run(Ks.Turn.head(), 0, 0, vs, v), xs => ds => R.Run(Ks.Turn.sw(), 0, 0, xs, ds), Me.St{ws, u}, (%Ts.turn.split(vs, v) : {_ == Some{Me.St{ws, u}} : R.End()}; run),
    +xs => +y => +p => +q => turn.by(l, vs, v, xs, y, ws, u, full, hl, n, c, hc, h, p, q, quiet(Ks.Turn.head(), 0, 0, vs, v, Me.St{xs, y}, {==}, p)))

# such a jump by a number leaves the depth
def depth.at(+k: U32, +body: Sh.Code, +c: U32, +xs: Vs(), +y: Bs(), +ws: Vs(), +u: Bs(), +hc: La.V(xs, Ma.Code(), c), +ek: {U32.and(c, 127) == k : U32}, +ks: Ts.Yes(Ts.Code.keeps(body, Ma.Sp())), +e: {R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y) == R.Run(body, k, k, xs, y) : R.End()}, +run: Gt.Runs(Ks.Turn.sw(), 0, 0, xs, y, ws, u)) -> Same(Ma.Sp(), ws, xs):
  +s = {R.switch(o => {o == R.Then(R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y), Ma.Tested(Ks.Turn.tail()), 0, 0) : R.End()}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(Ks.Turn.tail()), 0, 0, xs, y, k, code.low(xs, y, c, k, hc, ek), {==}) : {R.Run(Ks.Turn.sw(), 0, 0, xs, y) == R.Then(R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y), Ma.Tested(Ks.Turn.tail()), 0, 0) : R.End()}}
  C.ran(Same(Ma.Sp(), ws, xs), R.Run(body, k, k, xs, y), zs => w => R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, zs, w), Me.St{ws, u}, (%e : {R.Then(_, Ma.Tested(Ks.Turn.tail()), 0, 0) == Some{Me.St{ws, u}} : R.End()}; (%s : {_ == Some{Me.St{ws, u}} : R.End()}; run)),
    +zs => +w => +p => +q => Equal.trans(Mu(), Me.At(U32, ws, Ma.Sp(), 0), Me.At(U32, zs, Ma.Sp(), 0), Me.At(U32, xs, Ma.Sp(), 0), Ts.stays(Ma.Tested(Ks.Turn.tail()), 0, 0, Ma.Sp(), zs, w, Me.St{ws, u}, {==}, q), Ts.stays(body, k, k, Ma.Sp(), xs, y, Me.St{zs, w}, ks, p)))

def depth.by(+c: U32, +xs: Vs(), +y: Bs(), +ws: Vs(), +u: Bs(), +hc: La.V(xs, Ma.Code(), c), +run: Gt.Runs(Ks.Turn.sw(), 0, 0, xs, y, ws, u), h: Jumps(c)) -> Same(Ma.Sp(), ws, xs):
  match h:
    case Inl{+e}:
      depth.at(62, Ma.Jump(Ma.V(Ma.PD()), Ma.K(0)), c, xs, y, ws, u, hc, e, {==}, {==}, run)
    case Inr{Inl{+e}}:
      depth.at(63, Ma.Jump(Ma.V(Ma.PD()), Ma.K(1)), c, xs, y, ws, u, hc, e, {==}, {==}, run)
    case Inr{Inr{+e}}:
      depth.at(64, Ma.Jump(Ma.V(Ma.PD()), Ma.K(2)), c, xs, y, ws, u, hc, e, {==}, {==}, run)

def depth(+vs: Vs(), +v: Bs(), +ws: Vs(), +u: Bs(), +c: U32, +hc: La.V(ws, Ma.Code(), c), +h: Jumps(c), +run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> Same(Ma.Sp(), ws, vs):
  C.ran(Same(Ma.Sp(), ws, vs), R.Run(Ks.Turn.head(), 0, 0, vs, v), xs => ds => R.Run(Ks.Turn.sw(), 0, 0, xs, ds), Me.St{ws, u}, (%Ts.turn.split(vs, v) : {_ == Some{Me.St{ws, u}} : R.End()}; run),
    +xs => +y => +p => +q => Equal.trans(Mu(), Me.At(U32, ws, Ma.Sp(), 0), Me.At(U32, xs, Ma.Sp(), 0), Me.At(U32, vs, Ma.Sp(), 0),
      depth.by(c, xs, y, ws, u, Equal.trans(Mu(), Me.At(U32, xs, Ma.Code(), 0), Me.At(U32, ws, Ma.Code(), 0), Some{c}, Equal.sym(Mu(), Me.At(U32, ws, Ma.Code(), 0), Me.At(U32, xs, Ma.Code(), 0), Ts.stays(Ks.Turn.sw(), 0, 0, Ma.Code(), xs, y, Me.St{ws, u}, {==}, q)), hc), q, h),
      Ts.stays(Ks.Turn.head(), 0, 0, Ma.Sp(), vs, v, Me.St{xs, y}, {==}, p)))

# The machine that goes on does not halt
# --------------------------------------

def Zero(+w: Bs(), +ws: Vs()) -> Type:
  {Me.At(U32, ws, 0, 0) == Some{1} : Mu()} -> {Qr.Hop.halts(Some{Me.St{ws, w}}) == False{} : Bool}

def zero(+w: Bs(), +ws: Vs(), +full: Gt.Full(ws), +h: La.V(ws, Ma.Run(), 1)) -> {Qr.Hop.halts(Some{Me.St{ws, w}}) == False{} : Bool}:
  Wv.peel(28n, vs => Zero(w, vs), ws, full, +x0 => +x1 => +x2 => +x3 => +x4 => +x5 => +x6 => +x7 => +x8 => +x9 => +x10 => +x11 => +x12 => +x13 => +x14 => +x15 => +x16 => +x17 => +x18 => +x19 => +x20 => +x21 => +x22 => +x23 => +x24 => +x25 => +x26 => +x27 =>
    +e => (%Equal.sym(U32, x0, 1, K.some.inj(U32, x0, 1, e)) : {U32.is_eq(_, 0) == False{} : Bool}; {==}))(h)

# The word at pc
# --------------

def at.is(+us: Vs(), +m: Bs(), +pc: U32, +sp: U32, +k: U32, +hp: La.V(us, Ma.Pc(), pc), +hs: La.V(us, Ma.Sp(), sp), +r: {Me.Read(m, 3, pc) == Some{k} : Mu()}) -> {Qr.Hop.at(Qr.Hop.one(Me.At(U32, us, Ma.Sp(), 0)), m, Me.At(U32, us, Ma.Pc(), 0)) == Qr.Hop.bad(U32.is_eq(sp, 1), U32.and(k, 255)) : Bool}:
  %Equal.sym(Mu(), Me.At(U32, us, Ma.Pc(), 0), Some{pc}, hp) : {Qr.Hop.at(Qr.Hop.one(Me.At(U32, us, Ma.Sp(), 0)), m, _) == Qr.Hop.bad(U32.is_eq(sp, 1), U32.and(k, 255)) : Bool}
  %Equal.sym(Mu(), Me.At(U32, us, Ma.Sp(), 0), Some{sp}, hs) : {Qr.Hop.word(Qr.Hop.one(_), Me.Read(m, 3, pc)) == Qr.Hop.bad(U32.is_eq(sp, 1), U32.and(k, 255)) : Bool}
  %Equal.sym(Mu(), Me.Read(m, 3, pc), Some{k}, r) : {Qr.Hop.word(U32.is_eq(sp, 1), _) == Qr.Hop.bad(U32.is_eq(sp, 1), U32.and(k, 255)) : Bool}
  {==}

def may.of(a: Bool, +x: Bool, +e: {(Bool.not(a) || x) == True{} : Bool}, +h: {a == True{} : Bool}) -> {x == True{} : Bool}:
  match a:
    case True{}:
      e
    case False{}:
      K.ff({x == True{} : Bool}, h)

def bad.goto(one: Bool, +c: U32, +e: {U32.is_eq(c, 66) == True{} : Bool}) -> {Qr.Hop.bad(one, c) == True{} : Bool}:
  match one:
    case True{}:
      %Equal.sym(U32, c, 66, U32p.u32.eq(c, 66, e)) : {Qr.Hop.bad(True{}, _) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(U32, c, 66, U32p.u32.eq(c, 66, e)) : {Qr.Hop.bad(False{}, _) == True{} : Bool}
      {==}

def bad.jump(+c: U32, +e: Gc.Alt({U32.and(c, 127) == 63 : U32}, {U32.and(c, 127) == 64 : U32})) -> {Qr.Hop.bad(True{}, c) == True{} : Bool}:
  match e:
    case Inl{+e}:
      %Equal.sym(U32, U32.and(c, 127), 63, e) : {(U32.is_lt(U32.sub(_, Ma.Op.number(Ma.Op.jump{})), 5) && True{}) == True{} : Bool}
      {==}
    case Inr{+e}:
      %Equal.sym(U32, U32.and(c, 127), 64, e) : {(U32.is_lt(U32.sub(_, Ma.Op.number(Ma.Op.jump{})), 5) && True{}) == True{} : Bool}
      {==}

# A turn inside a function
# ------------------------

# the turn begins with turns left
def Alive(+us: Vs()) -> Data:
  Gc.And(La.V(us, Ma.Run(), 1), Hp.Ex(U32, l => Gc.And(La.V(us, Ma.Left(), l), {U32.is_ne(l, 0) == True{} : Bool})))

# Inside of ./lanes_hops.bend, with turns left
def Inside(+q: Ck.Rule, +two: Nat, +d: S.Cpu, +v: Bs(), +d1: S.Cpu, +u: Bs()) -> Data:
  Hp.Ex(Vs(), us => Hp.Ex(Bs(), m => Hp.Ex(Vs(), ws => Gc.And(Gc.And(Ho.Both(q, two, us, m, ws, d, v, d1, u), Alive(us)), {Qr.Hop.may(Iq.Host(q), us, m) == True{} : Bool}))))

def Goal(+two: Nat, +d: S.Cpu, +v: Bs(), +d1: S.Cpu, +u: Bs()) -> Data:
  Gc.And(Gc.Alt(Tu.Turn.back(two, d, v, d1, u, 0), Tu.Traps(two, d, v)), Tu.Unsure(two, d, v, d1))

def back.none(+two: Nat, +d: S.Cpu, +v: Bs(), +d1: S.Cpu, +u: Bs(), +us: Vs(), +ws: Vs(), +f: Tr.From(two, us, d), +t: N.Turned(two, us, v, ws, u), +w: S.Vars.cpu(ws, d1), +c: U32, +hc: La.V(ws, Ma.Code(), c), +no: {U32.is_eq(c, 66) == False{} : Bool}, h: Sigma<&2, &2, U32, y => R.Is(N.Back(), ws, u, y)>) -> Tu.Turn.back(two, d, v, d1, u, 0):
  match h:
    case Tuple{+y, +e}:
      (us, (ws, (f, (t, (w, (%Sp.and.left(G.Op.is(Ma.Op.goto_one{}), Sp.Of(), ws, u, y, Sp.eq.no(Ma.V(Ma.Code()), 66, ws, u, c, hc, no), e) : {Me.Exp.eval(N.Back(), 0, ws, u) == Some{_} : Mu()}; e))))))

def back(+two: Nat, +d: S.Cpu, +v: Bs(), +d1: S.Cpu, +u: Bs(), +us: Vs(), +ws: Vs(), +f: Tr.From(two, us, d), +t: N.Turned(two, us, v, ws, u), +w: S.Vars.cpu(ws, d1), +c: U32, +hc: La.V(ws, Ma.Code(), c), +no: {U32.is_eq(c, 66) == False{} : Bool}) -> Tu.Turn.back(two, d, v, d1, u, 0):
  back.none(two, d, v, d1, u, us, ws, f, t, w, c, hc, no, Sp.back.value(ws, u, Sp.back.full(two, d, us, v, ws, u, f, t)))

def sure.value(+ws: Vs(), +u: Bs(), +c: U32, +hc: La.V(ws, Ma.Code(), c), +e1: {U32.is_eq(c, 66) == False{} : Bool}, +e2: {U32.is_eq(U32.and(c, 127), 63) == False{} : Bool}, +e3: {U32.is_eq(U32.and(c, 127), 64) == False{} : Bool}, h: Sigma<&2, &2, U32, z => R.Is(Ma.XH(), ws, u, z)>) -> Sigma<&2, &2, U32, x => R.Is(N.Sure(), ws, u, x)>:
  match h:
    case Tuple{+z, +hz}:
      +low = {Ov.code.is(ws, u, c, hc) : R.Is(Sp.Low(), ws, u, U32.and(c, 127))}
      +b = {Me.Bit(U32.is_ne(z, 1920)) : U32}
      +q = {U32.shrn(c, 7n) : U32}
      +first = {R.bin(Sh.Bin.and{}, G.Op.is(Ma.Op.goto_one{}), Ma.Ne(Ma.XH(), Ma.K(1920)), ws, u, 0, b, U32.and(0, b), Sp.eq.no(Ma.V(Ma.Code()), 66, ws, u, c, hc, e1), R.bin(Sh.Bin.ne{}, Ma.XH(), Ma.K(1920), ws, u, z, 1920, b, hz, {==}, {==}), {==}) : R.Is(Sp.First(), ws, u, U32.and(0, b))}
      +or = {R.bin(Sh.Bin.or{}, Sp.One(), Sp.Two(), ws, u, 0, 0, 0, Sp.eq.no(Sp.Low(), 63, ws, u, U32.and(c, 127), low, e2), Sp.eq.no(Sp.Low(), 64, ws, u, U32.and(c, 127), low, e3), {==}) : R.Is(Ma.Join(Sp.One(), Sp.Two()), ws, u, 0)}
      +second = {R.bin(Sh.Bin.and{}, Ma.Shr(Ma.V(Ma.Code()), 7), Ma.Join(Sp.One(), Sp.Two()), ws, u, q, 0, U32.and(q, 0), R.bin(Sh.Bin.shr{}, Ma.V(Ma.Code()), Ma.K(7), ws, u, c, 7, q, hc, {==}, Ls.shr7(c)), or, {==}) : R.Is(Sp.Second(), ws, u, U32.and(q, 0))}
      (U32.or(U32.and(0, b), U32.and(q, 0)), R.bin(Sh.Bin.or{}, Sp.First(), Sp.Second(), ws, u, U32.and(0, b), U32.and(q, 0), U32.or(U32.and(0, b), U32.and(q, 0)), first, second, {==}))

def sure.none(+two: Nat, +d: S.Cpu, +v: Bs(), +u: Bs(), +us: Vs(), +ws: Vs(), +f: Tr.From(two, us, d), +t: N.Turned(two, us, v, ws, u), +c: U32, +hc: La.V(ws, Ma.Code(), c), +e1: {U32.is_eq(c, 66) == False{} : Bool}, +e2: {U32.is_eq(U32.and(c, 127), 63) == False{} : Bool}, +e3: {U32.is_eq(U32.and(c, 127), 64) == False{} : Bool}, h: Sigma<&2, &2, U32, x => R.Is(N.Sure(), ws, u, x)>) -> Tr.Jumps(False{}, two, d, v):
  match h:
    case Tuple{+x, +e}:
      (us, (ws, (u, (x, (f, (t, (e, (%Equal.sym(U32, x, 0, Sp.none(ws, u, c, x, hc, e, e1, e2, e3)) : {U32.is_ne(_, 0) == False{} : Bool}; {==}))))))))

def halts.not(-X: Type, +ws: Vs(), +m2: Bs(), +e: R.End(), +r: {e == Some{Me.St{ws, m2}} : R.End()}, +h: {Qr.Hop.halts(e) == True{} : Bool}, +z: {Qr.Hop.halts(Some{Me.St{ws, m2}}) == False{} : Bool}) -> X:
  K.ft(X, Equal.trans(Bool, True{}, Qr.Hop.halts(e), False{}, Equal.sym(Bool, Qr.Hop.halts(e), True{}, h), (%Equal.sym(R.End(), e, Some{Me.St{ws, m2}}, r) : {Qr.Hop.halts(_) == False{} : Bool}; z)))

def full.behind(+two: Nat, +d: S.Cpu, +us: Vs(), +v: Bs(), +ws: Vs(), +u: Bs(), f: Tr.From(two, us, d), t: N.Turned(two, us, v, ws, u)) -> Gt.Full(ws):
  match f t:
    case Tuple{+f, _} Tuple{_, +run}:
      Gt.turn.full(us, v, ws, u, f, run)

def trapped.at(+two: Nat, +d: S.Cpu, +v: Bs(), +d1: S.Cpu, +u: Bs(), +us: Vs(), +m: Bs(), +m2: Bs(), +ws: Vs(), +f: Tr.From(two, us, d), +tm: N.Turned(two, us, m, ws, m2), +t: N.Turned(two, us, v, ws, u), +w: S.Vars.cpu(ws, d1), +r1: La.V(us, Ma.Run(), 1), +h: {Qr.Hop.halts(R.Run(Ma.Turn(), 0, 0, us, m)) == True{} : Bool}, g: Went(us, ws, u)) -> Tu.Traps(two, d, v):
  match g:
    case Inl{+s}:
      halts.not(Tu.Traps(two, d, v), ws, m2, R.Run(Ma.Turn(), 0, 0, us, m), K.p2.snd(Gc.And(S.Control.is(m, 0, 0), N.Turn.may(two, us, m)), {R.Run(Ma.Turn(), 0, 0, us, m) == Some{Me.St{ws, m2}} : R.End()}, tm), h, zero(m2, ws, full.behind(two, d, us, v, ws, u, f, t), same.has(Ma.Run(), ws, us, 1, s, r1)))
    case Inr{+six}:
      (d1, (u, (N.Turn.half(ws, u), ((us, (ws, (f, (t, (w, {==}))))), six))))

# a jump where the machine halts, with turns left: it trapped
def trapped(+two: Nat, +d: S.Cpu, +v: Bs(), +d1: S.Cpu, +u: Bs(), +us: Vs(), +m: Bs(), +m2: Bs(), +ws: Vs(), +f: Tr.From(two, us, d), +tm: N.Turned(two, us, m, ws, m2), +t: N.Turned(two, us, v, ws, u), +w: S.Vars.cpu(ws, d1), al: Alive(us), +c: U32, +hc: La.V(ws, Ma.Code(), c), +j: Gc.Alt(Jumps(c), Gotos(c)), +h: {Qr.Hop.halts(R.Run(Ma.Turn(), 0, 0, us, m)) == True{} : Bool}) -> Tu.Traps(two, d, v):
  match al:
    case Tuple{+r1, Tuple{+l, Tuple{+hl, +n}}}:
      trapped.at(two, d, v, d1, u, us, m, m2, ws, f, tm, t, w, r1, h, turn(l, us, v, ws, u, K.p2.fst(Gt.Full(us), Gc.And(S.Vars.cpu(us, d), Wm.Two.is(us, Gr.U(two))), f), hl, n, c, hc, j, K.p2.snd(Gc.And(S.Control.is(v, 0, 0), N.Turn.may(two, us, v)), {R.Run(Ma.Turn(), 0, 0, us, v) == Some{Me.St{ws, u}} : R.End()}, t)))

def deep.at(+us: Vs(), +ws: Vs(), +sp: U32, +sp1: U32, +h: La.V(us, Ma.Sp(), sp), +h1: La.V(ws, Ma.Sp(), sp1), +s: Same(Ma.Sp(), ws, us), +e: {U32.is_eq(sp, 1) == False{} : Bool}) -> {U32.is_eq(sp1, 1) == False{} : Bool}:
  %Tr.at.one(sp, sp1, Me.At(U32, ws, Ma.Sp(), 0), same.has(Ma.Sp(), ws, us, sp, s, h), h1) : {U32.is_eq(_, 1) == False{} : Bool}
  e

def deep(+us: Vs(), +ws: Vs(), d1: S.Cpu, +sp: U32, +h: La.V(us, Ma.Sp(), sp), w: S.Vars.cpu(ws, d1), +s: Same(Ma.Sp(), ws, us), +e: {U32.is_eq(sp, 1) == False{} : Bool}) -> Tu.Deep(d1):
  match d1 w:
    case S.Cpu{_, _, _, +sp1, _} Tuple{_, Tuple{_, Tuple{_, Tuple{+h1, _}}}}:
      deep.at(us, ws, sp, sp1, h, h1, s, e)

# a jump_one or a jump_two: at the depth 1 it trapped
def jumped(one: Bool, +two: Nat, +d: S.Cpu, +v: Bs(), +d1: S.Cpu, +u: Bs(), +us: Vs(), +m: Bs(), +m2: Bs(), +ws: Vs(), +f: Tr.From(two, us, d), +tm: N.Turned(two, us, m, ws, m2), +t: N.Turned(two, us, v, ws, u), +w: S.Vars.cpu(ws, d1), +al: Alive(us), +c: U32, +hc: La.V(ws, Ma.Code(), c), +sp: U32, +hs: La.V(us, Ma.Sp(), sp), +eo: {U32.is_eq(sp, 1) == one : Bool},
  +j: Gc.Alt({U32.and(c, 127) == 63 : U32}, {U32.and(c, 127) == 64 : U32}), +no: {U32.is_eq(c, 66) == False{} : Bool}, +h: {(Bool.not(Qr.Hop.bad(one, c)) || Qr.Hop.halts(R.Run(Ma.Turn(), 0, 0, us, m))) == True{} : Bool}) -> Goal(two, d, v, d1, u):
  match one:
    case True{}:
      +x = {trapped(two, d, v, d1, u, us, m, m2, ws, f, tm, t, w, al, c, hc, Inl{Inr{j}}, may.of(Qr.Hop.bad(True{}, c), Qr.Hop.halts(R.Run(Ma.Turn(), 0, 0, us, m)), h, bad.jump(c, j))) : Tu.Traps(two, d, v)}
      (Inr{x}, Inr{Inr{x}})
    case False{}:
      (Inl{back(two, d, v, d1, u, us, ws, f, t, w, c, hc, no)}, Inl{deep(us, ws, d1, sp, hs, w, depth(us, v, ws, u, c, hc, Inr{j}, K.p2.snd(Gc.And(S.Control.is(v, 0, 0), N.Turn.may(two, us, v)), {R.Run(Ma.Turn(), 0, 0, us, v) == Some{Me.St{ws, u}} : R.End()}, t)), eo)})

def case.back(+two: Nat, +d: S.Cpu, +v: Bs(), +d1: S.Cpu, +u: Bs(), +us: Vs(), +m: Bs(), +m2: Bs(), +ws: Vs(), +f: Tr.From(two, us, d), +tm: N.Turned(two, us, m, ws, m2), +t: N.Turned(two, us, v, ws, u), +w: S.Vars.cpu(ws, d1), +al: Alive(us), +c: U32, +hc: La.V(ws, Ma.Code(), c), +sp: U32, +hs: La.V(us, Ma.Sp(), sp),
  +h: {(Bool.not(Qr.Hop.bad(U32.is_eq(sp, 1), c)) || Qr.Hop.halts(R.Run(Ma.Turn(), 0, 0, us, m))) == True{} : Bool}, +e1: {U32.is_eq(c, 66) == True{} : Bool}) -> Goal(two, d, v, d1, u):
  +j = {(%Equal.sym(U32, c, 66, U32p.u32.eq(c, 66, e1)) : {U32.and(_, 127) == 66 : U32}; {==}) : {U32.and(c, 127) == 66 : U32}}
  +x = {trapped(two, d, v, d1, u, us, m, m2, ws, f, tm, t, w, al, c, hc, Inr{Inr{j}}, may.of(Qr.Hop.bad(U32.is_eq(sp, 1), c), Qr.Hop.halts(R.Run(Ma.Turn(), 0, 0, us, m)), h, bad.goto(U32.is_eq(sp, 1), c, e1))) : Tu.Traps(two, d, v)}
  (Inr{x}, Inr{Inr{x}})

def case.none(+two: Nat, +d: S.Cpu, +v: Bs(), +d1: S.Cpu, +u: Bs(), +us: Vs(), +m: Bs(), +m2: Bs(), +ws: Vs(), +f: Tr.From(two, us, d), +tm: N.Turned(two, us, m, ws, m2), +t: N.Turned(two, us, v, ws, u), +w: S.Vars.cpu(ws, d1), +al: Alive(us), +c: U32, +hc: La.V(ws, Ma.Code(), c), +sp: U32, +hs: La.V(us, Ma.Sp(), sp),
  +h: {(Bool.not(Qr.Hop.bad(U32.is_eq(sp, 1), c)) || Qr.Hop.halts(R.Run(Ma.Turn(), 0, 0, us, m))) == True{} : Bool}, +e1: {U32.is_eq(c, 66) == False{} : Bool}, +e2: {U32.is_eq(U32.and(c, 127), 63) == False{} : Bool}, +e3: {U32.is_eq(U32.and(c, 127), 64) == False{} : Bool}) -> Goal(two, d, v, d1, u):
  (Inl{back(two, d, v, d1, u, us, ws, f, t, w, c, hc, e1)}, Inr{Inl{sure.none(two, d, v, u, us, ws, f, t, c, hc, e1, e2, e3, sure.value(ws, u, c, hc, e1, e2, e3, La.total(Ma.XH(), ws, u, {==}, Sp.back.full(two, d, us, v, ws, u, f, t))))}})

def cases(b1: Bool, b2: Bool, b3: Bool, +two: Nat, +d: S.Cpu, +v: Bs(), +d1: S.Cpu, +u: Bs(), +us: Vs(), +m: Bs(), +m2: Bs(), +ws: Vs(), +f: Tr.From(two, us, d), +tm: N.Turned(two, us, m, ws, m2), +t: N.Turned(two, us, v, ws, u), +w: S.Vars.cpu(ws, d1), +al: Alive(us), +c: U32, +hc: La.V(ws, Ma.Code(), c), +sp: U32, +hs: La.V(us, Ma.Sp(), sp),
  +h: {(Bool.not(Qr.Hop.bad(U32.is_eq(sp, 1), c)) || Qr.Hop.halts(R.Run(Ma.Turn(), 0, 0, us, m))) == True{} : Bool}, +e1: {U32.is_eq(c, 66) == b1 : Bool}, +e2: {U32.is_eq(U32.and(c, 127), 63) == b2 : Bool}, +e3: {U32.is_eq(U32.and(c, 127), 64) == b3 : Bool}) -> Goal(two, d, v, d1, u):
  match b1 b2 b3:
    case True{} _ _:
      case.back(two, d, v, d1, u, us, m, m2, ws, f, tm, t, w, al, c, hc, sp, hs, h, e1)
    case False{} True{} _:
      jumped(U32.is_eq(sp, 1), two, d, v, d1, u, us, m, m2, ws, f, tm, t, w, al, c, hc, sp, hs, {==}, Inl{U32p.u32.eq(U32.and(c, 127), 63, e2)}, e1, h)
    case False{} False{} True{}:
      jumped(U32.is_eq(sp, 1), two, d, v, d1, u, us, m, m2, ws, f, tm, t, w, al, c, hc, sp, hs, {==}, Inr{U32p.u32.eq(U32.and(c, 127), 64, e3)}, e1, h)
    case False{} False{} False{}:
      case.none(two, d, v, d1, u, us, m, m2, ws, f, tm, t, w, al, c, hc, sp, hs, h, e1, e2, e3)

def inside.at(+two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Bs(), +d1: S.Cpu, +u: Bs(), +us: Vs(), +m: Bs(), +m2: Bs(), +ws: Vs(), +f: Tr.From(two, us, S.Cpu{pc, fp, alt, sp, acc}), +tm: N.Turned(two, us, m, ws, m2), +t: N.Turned(two, us, v, ws, u), +w: S.Vars.cpu(ws, d1), +al: Alive(us), +hp: La.V(us, Ma.Pc(), pc), +hs: La.V(us, Ma.Sp(), sp),
  +h: {(Bool.not(Qr.Hop.at(Qr.Hop.one(Me.At(U32, us, Ma.Sp(), 0)), m, Me.At(U32, us, Ma.Pc(), 0))) || Qr.Hop.halts(R.Run(Ma.Turn(), 0, 0, us, m))) == True{} : Bool}, g: Sp.Headed(m, pc, ws)) -> Goal(two, S.Cpu{pc, fp, alt, sp, acc}, v, d1, u):
  match g:
    case Tuple{+k, Tuple{+r, +hc}}:
      cases(U32.is_eq(U32.and(k, 255), 66), U32.is_eq(U32.and(U32.and(k, 255), 127), 63), U32.is_eq(U32.and(U32.and(k, 255), 127), 64), two, S.Cpu{pc, fp, alt, sp, acc}, v, d1, u, us, m, m2, ws, f, tm, t, w, al, U32.and(k, 255), hc, sp, hs,
        (%at.is(us, m, pc, sp, k, hp, hs, r) : {(Bool.not(_) || Qr.Hop.halts(R.Run(Ma.Turn(), 0, 0, us, m))) == True{} : Bool}; h), {==}, {==}, {==})

def inside.of(+two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Bs(), +d1: S.Cpu, +u: Bs(), +us: Vs(), +m: Bs(), +m2: Bs(), +ws: Vs(), f: Tr.From(two, us, S.Cpu{pc, fp, alt, sp, acc}), +g: Tr.From(two, us, S.Cpu{pc, fp, alt, sp, acc}), +tm: N.Turned(two, us, m, ws, m2), +t: N.Turned(two, us, v, ws, u), +w: S.Vars.cpu(ws, d1), +al: Alive(us),
  +h: {(Bool.not(Qr.Hop.at(Qr.Hop.one(Me.At(U32, us, Ma.Sp(), 0)), m, Me.At(U32, us, Ma.Pc(), 0))) || Qr.Hop.halts(R.Run(Ma.Turn(), 0, 0, us, m))) == True{} : Bool}) -> Goal(two, S.Cpu{pc, fp, alt, sp, acc}, v, d1, u):
  match f:
    case Tuple{+full, Tuple{Tuple{+hp, Tuple{_, Tuple{_, Tuple{+hs, _}}}}, _}}:
      inside.at(two, pc, fp, alt, sp, acc, v, d1, u, us, m, m2, ws, g, tm, t, w, al, hp, hs, h, Sp.turned(us, m, pc, ws, m2, Ov.fits.full(us, full), hp, K.p2.snd(Gc.And(S.Control.is(m, 0, 0), N.Turn.may(two, us, m)), {R.Run(Ma.Turn(), 0, 0, us, m) == Some{Me.St{ws, m2}} : R.End()}, tm)))

# LEMMA: a turn inside a function, with turns left, is no return from a collection, or it trapped; and it is no jump that is sure
def inside(+q: Ck.Rule, +two: Nat, d: S.Cpu, +v: Bs(), +d1: S.Cpu, +u: Bs(), h: Inside(q, two, d, v, d1, u)) -> Goal(two, d, v, d1, u):
  match d h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+us, Tuple{+m, Tuple{+ws, Tuple{Tuple{Tuple{Tuple{+f, +w}, Tuple{Tuple{Tuple{+m2, +tm}, +t}, _}}, +al}, +hm}}}}:
      inside.of(two, pc, fp, alt, sp, acc, v, d1, u, us, m, m2, ws, f, f, tm, t, w, al, hm)
