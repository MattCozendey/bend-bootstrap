# A step of a role that protects nothing is an ordinary turn
# ===========================================================
#
# The host of a pair watches each write of a step. LEMMA drive.plain: when nothing is protected and the input is a copy, a step of a module with the exports of a
# program is its turn (Wasm.turn), and it never fails for a forbidden write.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../Pair/Model/host.bend as H
import ../../Pair/Model/proofs/free.bend as Fr
import ../Model/shared/shared/syntax.bend as Sx
import ../Model/shared/shared/memory.bend as Mm
import ../Model/shared/exec.bend as Ex
import ../Model/impl.bend as W
import ../Model/host.bend as Wh
import ../Model/proofs/guard.bend as Gu
import ../Model/proofs/free.bend as Wf
import ../shared/proofs/code.bend as C
import ../shared/proofs/items.bend as It
import ../shared/proofs/step.bend as S
import ../Link/proofs/host.bend as Ho

# the slot k of a pair with nothing to protect
def None(k: Nat) -> H.Live:
  H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}

def MT() -> Data:
  Maybe<&2, W.Wasm.Turn>

def MP() -> Data:
  Maybe<&2, H.Pulse<Wh.Wasm.Resident>>

# Calls
# -----

# the function that an export is
def Func(+t: U32, +xs: List<&2, C.As>) -> Sx.Wasm.Func:
  Sx.Wasm.Func{t, Nil{}, C.As.code(xs, Nil{})}

def invoke.is(+fx: Ex.Wasm.Fixed, +nm: T.Bytes(), +x: U32, +t: U32, +ps: List<&2, Sx.Wasm.Valtype>, +xs: List<&2, C.As>, +f: Nat, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, h: Ho.Found(fx, nm, x, t, ps, xs),
  +ok: {W.Wasm.are_of(fx, args, ps) == True{} : Bool}) -> {W.Wasm.invoke(f, W.Wasm.Instance{fx, s, cs}, nm, args) == W.Wasm.invoked(W.Wasm.call(f, fx, 1n, Func(t, xs), args, s, cs), fx) : W.Wasm.Invoked}:
  (+h1, h2) = h
  (+h3, +h4) = h2
  +z = W.Wasm.invoked(W.Wasm.call(f, fx, 1n, Func(t, xs), args, s, cs), fx)
  %Equal.sym(Maybe<&2, Sx.Wasm.Externidx>, W.Wasm.export(W.Wasm.fixed.exports(fx), nm), Some{Sx.Wasm.Externidx.func{x}}, h1) : {W.Wasm.invoke.found(_, f, fx, args, s, cs) == z : W.Wasm.Invoked}
  %Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), x), Some{Func(t, xs)}, h3) : {W.Wasm.invoke.func(_, f, fx, args, s, cs) == z : W.Wasm.Invoked}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), t), Some{Sx.Wasm.Functype{ps, [It.Width.type(False{})]}}, h4) : {W.Wasm.invoke.typed(_, Func(t, xs), f, fx, args, s, cs) == z : W.Wasm.Invoked}
  %Equal.sym(Bool, W.Wasm.are_of(fx, args, ps), True{}, ok) : {W.Wasm.invoke.arity(_, f, fx, 1n, Func(t, xs), args, s, cs) == z : W.Wasm.Invoked}
  {==}

def alloc.of(-fx: Ex.Wasm.Fixed, -a: U32, -r: U32, h: Ho.Host(fx, a, r)) -> Ho.Found(fx, W.Wasm.name.alloc(), a, 0, [It.Width.type(False{})], Ho.Alloc.xs()):
  (_, h1) = h
  (h2, _) = h1
  h2

# the window has no input
def Win(+k: Nat, m: Maybe<&2, Mm.Wasm.Mem>, +x: U32) -> Wh.Wasm.Window:
  Maybe.default(&2, Wh.Wasm.Window, Maybe.map(&2, Mm.Wasm.Mem, Wh.Wasm.Window, mem => Wh.Wasm.window(None(k), x, 0, 0, mem), m), Wh.Wasm.Window{x, False{}, 0n, 0n, None(k)})

def watched(+k: Nat, m: Maybe<&2, Mm.Wasm.Mem>, +x: U32, +func: Sx.Wasm.Func, +f: Nat, +fx: Ex.Wasm.Fixed, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>) ->
  {Wh.Wasm.function(Win(k, m, x), Some{func}, f, fx, args, s, cs) == Some{W.Wasm.invoked(W.Wasm.call(f, fx, 1n, func, args, s, cs), fx)} : Maybe<&2, W.Wasm.Invoked>}:
  match m:
    case None{}:
      Gu.function.free(func, x, False{}, k, f, fx, args, s, cs)
    case Some{Mm.Wasm.Mem{+w, _, _, _}}:
      Gu.function.free(func, x, w, k, f, fx, args, s, cs)

# The call of alloc
# -----------------

def alloc.plain(+k: Nat, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, h: Ho.Host(fx, a, r), +f: Nat, +n: U32, +s: Ex.Wasm.Store, +cs: List<&2, Nat>) ->
  {Wh.Wasm.alloc(None(k), W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.alloc()), f, W.Wasm.Instance{fx, s, cs}, n) == Some{W.Wasm.invoked(W.Wasm.call(f, fx, 1n, Func(0, Ho.Alloc.xs()), [S.I(n)], s, cs), fx)} : Maybe<&2, W.Wasm.Invoked>}:
  (_, h1) = h
  (h2, _) = h1
  (+h3, h4) = h2
  (+h5, _) = h4
  +z = {Some{W.Wasm.invoked(W.Wasm.call(f, fx, 1n, Func(0, Ho.Alloc.xs()), [S.I(n)], s, cs), fx)} : Maybe<&2, W.Wasm.Invoked>}
  +x = Maybe.default(&2, U32, W.Wasm.host.index(fx), 0)
  %Equal.sym(Maybe<&2, Sx.Wasm.Externidx>, W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.alloc()), Some{Sx.Wasm.Externidx.func{a}}, h3) : {Wh.Wasm.alloc(None(k), _, f, W.Wasm.Instance{fx, s, cs}, n) == z : Maybe<&2, W.Wasm.Invoked>}
  %Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), a), Some{Func(0, Ho.Alloc.xs())}, h5) : {Wh.Wasm.function(Win(k, W.Wasm.run.mem(W.Wasm.Instance{fx, s, cs}), x), _, f, fx, [S.I(n)], s, cs) == z : Maybe<&2, W.Wasm.Invoked>}
  watched(k, W.Wasm.run.mem(W.Wasm.Instance{fx, s, cs}), x, Func(0, Ho.Alloc.xs()), f, fx, [S.I(n)], s, cs)

# The call of run
# ---------------

def run.plain(+k: Nat, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, h: Ho.Host(fx, a, r), +m: Mm.Wasm.Mem, +f: Nat, +p: U32, +n: U32, +s: Ex.Wasm.Store, +cs: List<&2, Nat>) ->
  {Wh.Wasm.written(None(k), Some{m}, W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.run()), f, W.Wasm.Instance{fx, s, cs}, p, n, False{}) == Some{W.Wasm.turn.written(Some{m}, f, W.Wasm.Instance{fx, s, cs}, p, n)} : MT()}:
  (_, h1) = h
  (_, +h2) = h1
  (+h3, h4) = h2
  (+h5, _) = h4
  +x = Maybe.default(&2, U32, W.Wasm.host.index(fx), 0)
  +s2 = Ex.Wasm.Store.with_mem(s, x, m)
  +args = {[S.I(p), S.I(n)] : List<&2, Sx.Wasm.Value>}
  +c = W.Wasm.invoked(W.Wasm.call(f, fx, 1n, Func(1, Ho.Run.xs()), args, s2, cs), fx)
  %Equal.sym(W.Wasm.Invoked, W.Wasm.invoke(f, W.Wasm.Instance{fx, s2, cs}, W.Wasm.name.run(), args), c, invoke.is(fx, W.Wasm.name.run(), r, 1, [It.Width.type(False{}), It.Width.type(False{})], Ho.Run.xs(), f, args, s2, cs, h2, {==})) :
    {Wh.Wasm.written(None(k), Some{m}, W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.run()), f, W.Wasm.Instance{fx, s, cs}, p, n, False{}) == Some{W.Wasm.turn.ran(_, f)} : MT()}
  %Equal.sym(Maybe<&2, Sx.Wasm.Externidx>, W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.run()), Some{Sx.Wasm.Externidx.func{r}}, h3) : {Wh.Wasm.written(None(k), Some{m}, _, f, W.Wasm.Instance{fx, s, cs}, p, n, False{}) == Some{W.Wasm.turn.ran(c, f)} : MT()}
  %Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), r), Some{Func(1, Ho.Run.xs())}, h5) : {Maybe.map(&2, W.Wasm.Invoked, W.Wasm.Turn, y => W.Wasm.turn.ran(y, f), Wh.Wasm.function(Win(k, Some{m}, x), _, f, fx, args, s2, cs)) == Some{W.Wasm.turn.ran(c, f)} : MT()}
  %Equal.sym(Maybe<&2, W.Wasm.Invoked>, Wh.Wasm.function(Win(k, Some{m}, x), Some{Func(1, Ho.Run.xs())}, f, fx, args, s2, cs), Some{c}, watched(k, Some{m}, x, Func(1, Ho.Run.xs()), f, fx, args, s2, cs)) : {Maybe.map(&2, W.Wasm.Invoked, W.Wasm.Turn, y => W.Wasm.turn.ran(y, f), _) == Some{W.Wasm.turn.ran(c, f)} : MT()}
  {==}

# the memory with the input, or none
def put.plain(+k: Nat, m: Maybe<&2, Mm.Wasm.Mem>, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +f: Nat, +p: U32, +n: U32, +s: Ex.Wasm.Store, +cs: List<&2, Nat>) ->
  {Wh.Wasm.written(None(k), m, W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.run()), f, W.Wasm.Instance{fx, s, cs}, p, n, False{}) == Some{W.Wasm.turn.written(m, f, W.Wasm.Instance{fx, s, cs}, p, n)} : MT()}:
  match m:
    case None{}:
      {==}
    case Some{+mem}:
      run.plain(k, fx, a, r, h, mem, f, p, n, s, cs)

def fits.plain(+k: Nat, ok: Bool, +mem: Mm.Wasm.Mem, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +f: Nat, +p: U32, +n: U32, +s: Ex.Wasm.Store, +cs: List<&2, Nat>) ->
  {Wh.Wasm.written(None(k), Bool.pick(Maybe<&2, Mm.Wasm.Mem>, ok, Some{mem}, None{}), W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.run()), f, W.Wasm.Instance{fx, s, cs}, p, n, False{}) == Some{W.Wasm.turn.written32(ok, f, W.Wasm.Instance{fx, s, cs}, mem, p, n)} : MT()}:
  match ok:
    case True{}:
      run.plain(k, fx, a, r, h, mem, f, p, n, s, cs)
    case False{}:
      {==}

def input.plain(+k: Nat, m: Maybe<&2, Mm.Wasm.Mem>, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +f: Nat, +p: U32, +n: U32, +i: T.Bytes(), +s: Ex.Wasm.Store, +cs: List<&2, Nat>) ->
  {Wh.Wasm.written(None(k), Wh.Wasm.project(m, p, n, i), W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.run()), f, W.Wasm.Instance{fx, s, cs}, p, n, False{}) == Some{W.Wasm.turn.input.of(m, f, W.Wasm.Instance{fx, s, cs}, p, n, i)} : MT()}:
  match m:
    case None{}:
      {==}
    case Some{Mm.Wasm.Mem{False{}, +pages, +max, +bytes}}:
      fits.plain(k, Ex.Wasm.fits(Ex.Wasm.u32(pages), p, n), Mm.Wasm.Mem{False{}, pages, max, Ex.Wasm.write.bytes(i, p, bytes)}, fx, a, r, h, f, p, n, s, cs)
    case Some{Mm.Wasm.Mem{True{}, +pages, +max, +bytes}}:
      put.plain(k, Mm.Wasm.Mem.write(Mm.Wasm.Mem{True{}, pages, max, bytes}, Ex.Wasm.w64(p), i), fx, a, r, h, f, p, n, s, cs)

def Told(t: MT()) -> MP():
  Maybe.map(&2, W.Wasm.Turn, H.Pulse<Wh.Wasm.Resident>, x => Wh.Wasm.answered(x), t)

# full: alloc had no room
def watch.plain(+k: Nat, full: Bool, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +f: Nat, +p: U32, +n: U32, +i: T.Bytes(), +s: Ex.Wasm.Store, +cs: List<&2, Nat>) ->
  {Wh.Wasm.finish(False{}, Wh.Wasm.watch(None(k), False{}, full, W.Wasm.Instance{fx, s, cs}, f, p, n, i), p, i) == Some{Wh.Wasm.answered(W.Wasm.turn.alloced.if(full, f, W.Wasm.Instance{fx, s, cs}, p, n, i))} : MP()}:
  match full:
    case True{}:
      {==}
    case False{}:
      +inst = {W.Wasm.Instance{fx, s, cs} : W.Wasm.Instance}
      +t = W.Wasm.turn.input.of(W.Wasm.run.mem(inst), f, inst, p, n, i)
      +q = Wh.Wasm.written(None(k), Wh.Wasm.project(W.Wasm.run.mem(inst), p, n, i), W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.run()), f, inst, p, n, False{})
      %Equal.sym(Bool, H.Live.safe(None(k), U32.to_nat(p), U32.to_nat(n)), True{}, Fr.none.safe(k, U32.to_nat(p), U32.to_nat(n))) : {Wh.Wasm.finish(False{}, Bool.pick(MT(), _, q, None{}), p, i) == Some{Wh.Wasm.answered(t)} : MP()}
      %Equal.sym(MT(), q, Some{t}, input.plain(k, W.Wasm.run.mem(inst), fx, a, r, h, f, p, n, i, s, cs)) : {Wh.Wasm.finish(False{}, _, p, i) == Some{Wh.Wasm.answered(t)} : MP()}
      {==}

# The step
# --------

# c: how the call of alloc ended
def alloced.plain(+k: Nat, c: W.Wasm.Call, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +f: Nat, +n: U32, +i: T.Bytes()) ->
  {Wh.Wasm.mapped(None(k), False{}, Some{W.Wasm.invoked(c, fx)}, f, n, i) == Some{Wh.Wasm.answered(W.Wasm.turn.alloced(W.Wasm.invoked(c, fx), f, n, i))} : MP()}:
  match c:
    case W.Wasm.Call.done{Con{Sx.Wasm.Value.i32{+p}, _}, +s, +cs, +u}:
      watch.plain(k, U32.is_eq(p, 4294967295), fx, a, r, h, Nat.sub(f, u), p, n, i, s, cs)
    case W.Wasm.Call.done{Nil{}, _, _, _}: {==}
    case W.Wasm.Call.done{Con{Sx.Wasm.Value.i64{_}, _}, _, _, _}: {==}
    case W.Wasm.Call.done{Con{Sx.Wasm.Value.f32{_}, _}, _, _, _}: {==}
    case W.Wasm.Call.done{Con{Sx.Wasm.Value.f64{_}, _}, _, _, _}: {==}
    case W.Wasm.Call.done{Con{Sx.Wasm.Value.v128{_}, _}, _, _, _}: {==}
    case W.Wasm.Call.done{Con{Sx.Wasm.Value.null{_}, _}, _, _, _}: {==}
    case W.Wasm.Call.done{Con{Sx.Wasm.Value.func{_}, _}, _, _, _}: {==}
    case W.Wasm.Call.done{Con{Sx.Wasm.Value.exn{_}, _}, _, _, _}: {==}
    case W.Wasm.Call.done{Con{Sx.Wasm.Value.extern{_}, _}, _, _, _}: {==}
    case W.Wasm.Call.trap{_, _}: {==}
    case W.Wasm.Call.exception{_, _}: {==}
    case W.Wasm.Call.out_of_stack{_, _}: {==}
    case W.Wasm.Call.not_done{}: {==}

# len: how many bytes the row has, when 32 bits can count them
def borrow.plain(+k: Nat, len: Maybe<&2, U32>, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +f: Nat, +i: T.Bytes(), +s: Ex.Wasm.Store, +cs: List<&2, Nat>) ->
  {Wh.Wasm.borrow(None(k), False{}, len, f, W.Wasm.Instance{fx, s, cs}, i) == Some{Wh.Wasm.answered(W.Wasm.turn.sized(len, f, W.Wasm.Instance{fx, s, cs}, i))} : MP()}:
  match len:
    case None{}:
      {==}
    case Some{+n}:
      +c = W.Wasm.call(f, fx, 1n, Func(0, Ho.Alloc.xs()), [S.I(n)], s, cs)
      %Equal.sym(Maybe<&2, W.Wasm.Invoked>, Wh.Wasm.alloc(None(k), W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.alloc()), f, W.Wasm.Instance{fx, s, cs}, n), Some{W.Wasm.invoked(c, fx)}, alloc.plain(k, fx, a, r, h, f, n, s, cs)) :
        {Wh.Wasm.mapped(None(k), False{}, _, f, n, i) == Some{Wh.Wasm.answered(W.Wasm.turn.alloced(W.Wasm.invoke(f, W.Wasm.Instance{fx, s, cs}, W.Wasm.name.alloc(), [S.I(n)]), f, n, i))} : MP()}
      %Equal.sym(W.Wasm.Invoked, W.Wasm.invoke(f, W.Wasm.Instance{fx, s, cs}, W.Wasm.name.alloc(), [S.I(n)]), W.Wasm.invoked(c, fx), invoke.is(fx, W.Wasm.name.alloc(), a, 0, [It.Width.type(False{})], Ho.Alloc.xs(), f, [S.I(n)], s, cs, alloc.of(fx, a, r, h), {==})) :
        {Wh.Wasm.mapped(None(k), False{}, Some{W.Wasm.invoked(c, fx)}, f, n, i) == Some{Wh.Wasm.answered(W.Wasm.turn.alloced(_, f, n, i))} : MP()}
      alloced.plain(k, c, fx, a, r, h, f, n, i)

# a machine that is watched for nothing
def input.free(live: H.Live, +f: Nat, +x: W.Wasm.Instance, +i: T.Bytes(), h: @+a: Nat -> @+n: Nat -> {H.Live.safe(live, a, n) == True{} : Bool}) -> &k: Nat -> {Wh.Wasm.input(live, False{}, f, x, i) == Wh.Wasm.input(None(k), False{}, f, x, i) : MP()}:
  match live:
    case H.Live{+k, +t, +ps}:
      (k, Wf.drive.is_free(k, t, ps, False{}, f, Wh.Wasm.Resident.live{x}, i, h))

def new.free(live: H.Live, +f: Nat, +w: T.Bytes(), +d: W.Wasm.Engine, +i: T.Bytes(), h: @+a: Nat -> @+n: Nat -> {H.Live.safe(live, a, n) == True{} : Bool}) -> &k: Nat -> {Wh.Wasm.drive(live, False{}, f, Wh.Wasm.Resident.new{w, d}, i) == Wh.Wasm.drive(None(k), False{}, f, Wh.Wasm.Resident.new{w, d}, i) : MP()}:
  match live:
    case H.Live{+k, +t, +ps}:
      (k, Wf.drive.is_free(k, t, ps, False{}, f, Wh.Wasm.Resident.new{w, d}, i, h))

# LEMMA
def drive.plain(+k: Nat, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, +h: Ho.Host(fx, a, r), +f: Nat, +i: T.Bytes(), +s: Ex.Wasm.Store, +cs: List<&2, Nat>) ->
  {Wh.Wasm.input(None(k), False{}, f, W.Wasm.Instance{fx, s, cs}, i) == Some{Wh.Wasm.answered(W.Wasm.turn(f, W.Wasm.Instance{fx, s, cs}, i))} : MP()}:
  borrow.plain(k, W.Wasm.length32(i), fx, a, r, h, f, i, s, cs)

