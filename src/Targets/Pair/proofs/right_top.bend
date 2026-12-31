# The law of a pair, from what its loop does
# ==========================================
#
# FACT right: Facts of right_loop.bend => Right of ../right.bend, for each ordinary module that is right for the book. The host that ships ends as the
# loop does, or as the ordinary program after the requests of the loop (own_shipped.bend).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Session/impl.bend as Sn
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../Wasm/Build/impl.bend as Bui
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Model/host.bend as Wh
import ../../Wasm/spec.bend as Ws
import ../../Spirv/Model/impl.bend as S
import ../../Spirv/spec.bend as Ss
import ../Model/impl.bend as F
import ../Model/proofs/pack.bend as Pk
import ../Model/raw.bend as Raw
import ../Model/raw_fall.bend as Rfa
import ../Model/raw_loop.bend as Rl
import ../Model/shipped.bend as Sh
import ../Model/target.bend as Tg
import ../instances.bend as I
import ../right.bend as R
import ./own_law.bend as Ow
import ./own_shipped.bend as Os
import ./right_facts.bend as Rf
import ./wasm_more.bend as Mo
import ./right_loop.bend as L

def Trs() -> Data:
  Sn.Session.Trace

def O() -> Data:
  Oc.Outcome

# The ordinary module
# -------------------

def fst(-A: Type, -B: Type, p: A & B) -> A:
  (a, _) = p
  a

def snd(-A: Type, -B: Type, p: A & B) -> B:
  (_, b) = p
  b

def Module(+m: Nat, +p: T.Bytes()) -> T.Bytes():
  Bui.Bytes.build(m, p)

def Ord(+f: Nat, +w: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +e: W.Wasm.Engine) -> O():
  W.Wasm.run_session(f, w, i, rs, e)

def None2(+w: T.Bytes(), +p: T.Bytes()) -> Type:
  T.NoOtherFailure(W.Wasm.Engine, Word(64n), e => Ws.Engine.pages(e), o => Ws.Outcome.is_limit(o), f => i => rs => e => W.Wasm.run_session(f, w, i, rs, e), p)

def Mem(+w: T.Bytes(), +p: T.Bytes()) -> Type:
  T.EnoughMemory(W.Wasm.Engine, Word(64n), e => Ws.Engine.pages(e), e => Ws.Engine.is_open(e), q => i => rs => ns => m => Ws.Pages.are_enough(q, i, rs, ns, m), f => i => rs => e => W.Wasm.run_session(f, w, i, rs, e), p)

def Sub(+w: T.Bytes()) -> Type:
  T.InSubset(W.Wasm.Engine, f => i => rs => e => W.Wasm.run_session(f, w, i, rs, e))

# What a right module gives
# -------------------------

def right.wrong(+w: T.Bytes(), +p: T.Bytes(), r: Ws.Right(w, p)) -> Rf.Right.wrong(w, p):
  fst(Rf.Right.wrong(w, p), None2(w, p) & Mem(w, p) & Sub(w), r)

def right.others(+w: T.Bytes(), +p: T.Bytes(), r: Ws.Right(w, p)) -> None2(w, p) & Mem(w, p) & Sub(w):
  snd(Rf.Right.wrong(w, p), None2(w, p) & Mem(w, p) & Sub(w), r)

def right.failure(+w: T.Bytes(), +p: T.Bytes(), r: Ws.Right(w, p)) -> None2(w, p):
  fst(None2(w, p), Mem(w, p) & Sub(w), right.others(w, p, r))

def right.memory(+w: T.Bytes(), +p: T.Bytes(), r: Ws.Right(w, p)) -> Mem(w, p):
  fst(Mem(w, p), Sub(w), snd(None2(w, p), Mem(w, p) & Sub(w), right.others(w, p, r)))

def right.subset(+w: T.Bytes(), +p: T.Bytes(), r: Ws.Right(w, p)) -> Sub(w):
  snd(Mem(w, p), Sub(w), snd(None2(w, p), Mem(w, p) & Sub(w), right.others(w, p, r)))

# the module of our own builder is right, as often as asked
def built(+m: Nat, +p: T.Bytes(), n: Nat) -> R.Rights(Module(m, p), p, n):
  match n:
    case 0n: Unit{}
    case 1n+k: (Ws.right(m, p), built(m, p, k))

def wrong(+m: Nat, +p: T.Bytes()) -> Rf.Right.wrong(Module(m, p), p):
  right.wrong(Module(m, p), p, Ws.right(m, p))

def failure(+m: Nat, +p: T.Bytes()) -> None2(Module(m, p), p):
  right.failure(Module(m, p), p, Ws.right(m, p))

# How a run of the pair ends
# --------------------------

# with a trace of the book, or as the ordinary program. x: what this one gives
def Fin(+p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +x: O(), +o: O()) -> Type:
  Either<L.Trace(p, i, rs, o), {o == x : O()}>

def Ending(+p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +x: O(), +o: O()) -> Type:
  Either<{o == Oc.Outcome.not_done{} : O()}, Fin(p, i, rs, x, o)>

def replayed(+f: Nat, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +i: T.Bytes(), +rs: Rf.Bs(), +e: W.Wasm.Engine, +o: O(), h: L.Replay(p, w, f, i, rs, e, o), wr: Rf.Right.wrong(w, p)) -> {o == Ord(f, w, i, rs, e) : O()}:
  (+qs, (+g, (+l, a))) = h
  Equal.trans(O(), o, Wh.Wasm.restore(f, w, i, rs, e, qs), Ord(f, w, i, rs, e), g, Rf.replay(f, w, ds, p, read, i, rs, e, qs, l, a, wr))

def loop.any(+f: Nat, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +i: T.Bytes(), +rs: Rf.Bs(), +e: W.Wasm.Engine, +o: O(),
  h: Either<{o == Oc.Outcome.not_done{} : O()}, Either<L.Trace(p, i, rs, o), L.Replay(p, w, f, i, rs, e, o)>>, wr: Rf.Right.wrong(w, p)) -> Ending(p, i, rs, Ord(f, w, i, rs, e), o):
  match h:
    case Inl{g}: Inl{g}
    case Inr{Inl{g}}: Inr{Inl{g}}
    case Inr{Inr{g}}: Inr{Inr{replayed(f, w, ds, p, read, i, rs, e, o, g, wr)}}

# all of a list
def take.all(xs: Rf.Bs()) -> {Rf.Take(xs, Rf.Len(xs)) == xs : Rf.Bs()}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}: Equal.cong(Rf.Bs(), Rf.Bs(), ys => Con{x, ys}, Rf.Take(rest, Rf.Len(rest)), rest, take.all(rest))

# n is the number after k
def next.is(k: Nat, n: Nat, l: Rf.Yes(Nat.is_lt(k, n)), g: Rf.Yes(Nat.is_le(n, 1n+k))) -> {1n+k == n : Nat}:
  match k n l g:
    case 0n 0n l0 _: K.ff({1n == 0n : Nat}, l0)
    case 0n 1n+(+q) _ g0: Equal.cong(Nat, Nat, x => 1n+x, 0n, q, Equal.sym(Nat, q, 0n, K.le.zero(q, g0)))
    case 1n+(+j) 0n l0 _: K.ff({2n+j == 0n : Nat}, l0)
    case 1n+(+j) 1n+(+q) l0 g0: Equal.cong(Nat, Nat, x => 1n+x, 1n+j, q, next.is(j, q, l0, g0))

# the requests qs, of which the last one has no response, are a trace
def last.trace(+p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +qs: Rf.Bs(), +l: Rf.Yes(Nat.is_lt(Rf.Len(rs), Rf.Len(qs))), g: Rf.Yes(Nat.is_le(Rf.Len(qs), 1n+Rf.Len(rs))), a: Rf.Asked(p, i, rs, qs)) -> L.Trace(p, i, rs, Oc.Outcome.yield{qs}):
  +n = {next.is(Rf.Len(rs), Rf.Len(qs), l, g) : {1n+Rf.Len(rs) == Rf.Len(qs) : Nat}}
  +t = {Equal.trans(Rf.Bs(), Rf.Take(qs, 1n+Rf.Len(rs)), Rf.Take(qs, Rf.Len(qs)), qs, Equal.cong(Nat, Rf.Bs(), k => Rf.Take(qs, k), 1n+Rf.Len(rs), Rf.Len(qs), n), take.all(qs)) : {Rf.Take(qs, 1n+Rf.Len(rs)) == qs : Rf.Bs()}}
  (Sn.Session.Trace.yield{qs}, ({==}, (%take.all(rs) : Rf.Gives(p, i, _, Sn.Session.Trace.yield{qs}); %t : Rf.Gives(p, i, Rf.Take(rs, Rf.Len(rs)), Sn.Session.Trace.yield{_}); a(Rf.Len(rs))(l))))

def fall.at(b: Bool, +f: Nat, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +i: T.Bytes(), +rs: Rf.Bs(), +e: W.Wasm.Engine, +qs: Rf.Bs(), +c: {Nat.is_lt(Rf.Len(rs), Rf.Len(qs)) == b : Bool},
  g: Rf.Yes(Nat.is_le(Rf.Len(qs), 1n+Rf.Len(rs))), a: Rf.Asked(p, i, rs, qs), wr: Rf.Right.wrong(w, p)) -> Fin(p, i, rs, Ord(f, w, i, rs, e), Bool.pick(O(), b, Oc.Outcome.yield{qs}, Wh.Wasm.restore(f, w, i, rs, e, qs))):
  match b:
    case True{}: Inl{last.trace(p, i, rs, qs, c, g, a)}
    case False{}: Inr{Rf.replay(f, w, ds, p, read, i, rs, e, qs, K.lt.not(Rf.Len(rs), Rf.Len(qs), c), a, wr)}

def fall.fin(+f: Nat, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +i: T.Bytes(), +rs: Rf.Bs(), +e: W.Wasm.Engine, +qs: Rf.Bs(),
  h: Rf.Yes(Nat.is_le(Rf.Len(qs), 1n+Rf.Len(rs))) & Rf.Asked(p, i, rs, qs), wr: Rf.Right.wrong(w, p)) -> Fin(p, i, rs, Ord(f, w, i, rs, e), Rfa.fall(~I.X, ~I.restore, L.Ordinary(f, w, e), i, rs, qs)):
  (g, a) = h
  fall.at(Nat.is_lt(Rf.Len(rs), Rf.Len(qs)), f, w, ds, p, read, i, rs, e, qs, {==}, g, a, wr)

def fin.move(+p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +x: O(), +o: O(), +u: O(), +e: {o == u : O()}, h: Fin(p, i, rs, x, u)) -> Fin(p, i, rs, x, o):
  %Equal.sym(O(), o, u, e) : Fin(p, i, rs, x, _)
  h

def any.move(+p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +x: O(), +o: O(), +u: O(), +e: {o == u : O()}, h: Ending(p, i, rs, x, u)) -> Ending(p, i, rs, x, o):
  %Equal.sym(O(), o, u, e) : Ending(p, i, rs, x, _)
  h

# The run
# -------

def Both.bytes(+w: T.Bytes(), +p: T.Bytes(), +a: T.Bytes(), +b: T.Bytes()) -> T.Bytes():
  R.Pair.pack(w, a, b)

def Run(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +p: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +f: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +d: R.Driver<H>) -> O():
  R.run(~H, ~machine, f, Both.bytes(w, p, a, b), i, rs, d)

def Driver.stop(~H: Data, d: R.Driver<H>) -> Nat:
  match d:
    case R.Driver{_, _, _, _, n}: n

def Host(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +f: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +d: R.Driver<H>) -> O():
  Sh.run.stopped(2n+f, Driver.stop(~H, d), Oc.Outcome.out_of_memory{}, Raw.Raw.Plan{L.Roles(~H, ~machine, f, a, b, d), L.Ordinary(f, w, L.Engine.of(~H, d)), i, rs}, R.Driver.seen(~H, d))

def of.is(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +f: Nat, +i: T.Bytes(), +rs: Rf.Bs(), d: R.Driver<H>) ->
  {R.run.of(~H, ~machine, f, w, Some{F.Modules{a, b}}, i, rs, d) == Host(~H, ~machine, w, a, b, f, i, rs, d) : O()}:
  match d:
    case R.Driver{_, _, _, _, _}: {==}

def run.is(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +f: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +d: R.Driver<H>) ->
  {R.run(~H, ~machine, f, R.Pair.pack(w, a, b), i, rs, d) == Host(~H, ~machine, w, a, b, f, i, rs, d) : O()}:
  +ms = {F.Bytes.pack(a, b) : T.Bytes()}
  %Equal.sym(Maybe<&2, F.Modules>, F.Bytes.unpack(F.Bytes.pack(w, ms)), Some{F.Modules{w, ms}}, Pk.unpack_after_pack(w, ms)) : {R.run.in(~H, ~machine, f, _, i, rs, d) == Host(~H, ~machine, w, a, b, f, i, rs, d) : O()}
  %Equal.sym(Maybe<&2, F.Modules>, F.Bytes.unpack(ms), Some{F.Modules{a, b}}, Pk.unpack_after_pack(a, b)) : {R.run.of(~H, ~machine, f, w, _, i, rs, d) == Host(~H, ~machine, w, a, b, f, i, rs, d) : O()}
  of.is(~H, ~machine, w, a, b, f, i, rs, d)

# the end of the loop at g, or a fall at g
def Falls(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +f: Nat, +g: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +d: R.Driver<H>) -> O():
  Ow.ordinary(g, L.Roles(~H, ~machine, f, a, b, d), L.Ordinary(f, w, L.Engine.of(~H, d)), i, rs, R.Driver.seen(~H, d))

def Lp(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +f: Nat, +g: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +d: R.Driver<H>) -> O():
  L.Loop(~H, ~machine, w, a, b, f, g, i, rs, d)

def First(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +f: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +d: R.Driver<H>) -> Type:
  Sigma<Nat, g => Either<{Host(~H, ~machine, w, a, b, f, i, rs, d) == Lp(~H, ~machine, w, a, b, f, g, i, rs, d) : O()}, {Host(~H, ~machine, w, a, b, f, i, rs, d) == Falls(~H, ~machine, w, a, b, f, g, i, rs, d) : O()}>>

def Second(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +f: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +d: R.Driver<H>) -> Type:
  @+g: Nat -> Rf.Yes(Nat.is_le(1n+Nat.add(g, g), 2n+f)) -> Rf.Yes(Rl.is_done(Lp(~H, ~machine, w, a, b, f, g, i, rs, d))) ->
    Either<{Host(~H, ~machine, w, a, b, f, i, rs, d) == Lp(~H, ~machine, w, a, b, f, g, i, rs, d) : O()}, Sigma<Nat, e => {Host(~H, ~machine, w, a, b, f, i, rs, d) == Falls(~H, ~machine, w, a, b, f, e, i, rs, d) : O()}>>

def ships(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +f: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +d: R.Driver<H>) -> First(~H, ~machine, w, a, b, f, i, rs, d) & Second(~H, ~machine, w, a, b, f, i, rs, d):
  Os.ships()(L.Roles(~H, ~machine, f, a, b, d))(L.Ordinary(f, w, L.Engine.of(~H, d)))(i)(rs)(R.Driver.seen(~H, d))(Driver.stop(~H, d))(Oc.Outcome.out_of_memory{})({==})(2n+f)

# each run ends so
def first.any(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +a: T.Bytes(), +b: T.Bytes(), +f: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +d: R.Driver<H>,
  right: L.Loop.right(~H, ~machine, w, a, b, p), asks: L.Loop.asks(~H, ~machine, w, a, b, p), h: First(~H, ~machine, w, a, b, f, i, rs, d), wr: Rf.Right.wrong(w, p)) -> Ending(p, i, rs, Ord(f, w, i, rs, L.Engine.of(~H, d)), Host(~H, ~machine, w, a, b, f, i, rs, d)):
  match h:
    case Tuple{+g, Inl{+e}}:
      any.move(p, i, rs, Ord(f, w, i, rs, L.Engine.of(~H, d)), Host(~H, ~machine, w, a, b, f, i, rs, d), Lp(~H, ~machine, w, a, b, f, g, i, rs, d), e,
        loop.any(f, w, ds, p, read, i, rs, L.Engine.of(~H, d), Lp(~H, ~machine, w, a, b, f, g, i, rs, d), right(f)(g)(i)(rs)(d), wr))
    case Tuple{+g, Inr{+e}}:
      Inr{fin.move(p, i, rs, Ord(f, w, i, rs, L.Engine.of(~H, d)), Host(~H, ~machine, w, a, b, f, i, rs, d), Falls(~H, ~machine, w, a, b, f, g, i, rs, d), e,
        fall.fin(f, w, ds, p, read, i, rs, L.Engine.of(~H, d), L.Sent(~H, ~machine, w, a, b, f, g, i, rs, d), asks(f)(g)(i)(rs)(d), wr))}

def Two(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes()) -> Type:
  L.Loop.right(~H, ~machine, w, a, b, p) & L.Loop.asks(~H, ~machine, w, a, b, p)

def run.any(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +a: T.Bytes(), +b: T.Bytes(), +f: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +d: R.Driver<H>,
  h: Two(~H, ~machine, w, a, b, p), wr: Rf.Right.wrong(w, p)) -> Ending(p, i, rs, Ord(f, w, i, rs, L.Engine.of(~H, d)), Run(~H, ~machine, w, p, a, b, f, i, rs, d)):
  (right, asks) = h
  any.move(p, i, rs, Ord(f, w, i, rs, L.Engine.of(~H, d)), Run(~H, ~machine, w, p, a, b, f, i, rs, d), Host(~H, ~machine, w, a, b, f, i, rs, d), run.is(~H, ~machine, w, a, b, f, i, rs, d),
    first.any(~H, ~machine, w, ds, p, read, a, b, f, i, rs, d, right, asks, fst(First(~H, ~machine, w, a, b, f, i, rs, d), Second(~H, ~machine, w, a, b, f, i, rs, d), ships(~H, ~machine, w, a, b, f, i, rs, d)), wr))

# Laws one and four
# -----------------

def Outcome.trace(o: O()) -> Trs():
  match o:
    case Oc.Outcome.halt{qs, out}: Sn.Session.Trace.halt{qs, out}
    case Oc.Outcome.yield{qs}: Sn.Session.Trace.yield{qs}
    case _: Sn.Session.Trace.yield{Nil{}}

def Outcome.says(o: O()) -> Bool:
  match o:
    case Oc.Outcome.halt{_, _}: True{}
    case Oc.Outcome.yield{_}: True{}
    case _: False{}

def of.back(tr: Trs()) -> {Outcome.trace(T.Outcome.of(tr)) == tr : Trs()}:
  match tr:
    case Sn.Session.Trace.halt{_, _}: {==}
    case Sn.Session.Trace.yield{_}: {==}

def of.says(tr: Trs()) -> Rf.Yes(Outcome.says(T.Outcome.of(tr))):
  match tr:
    case Sn.Session.Trace.halt{_, _}: {==}
    case Sn.Session.Trace.yield{_}: {==}

def of.one(+a: Trs(), +b: Trs(), e: {T.Outcome.of(a) == T.Outcome.of(b) : O()}) -> {a == b : Trs()}:
  K.trans3(Trs(), a, Outcome.trace(T.Outcome.of(a)), Outcome.trace(T.Outcome.of(b)), b, Equal.sym(Trs(), Outcome.trace(T.Outcome.of(a)), a, of.back(a)), Equal.cong(O(), Trs(), o => Outcome.trace(o), T.Outcome.of(a), T.Outcome.of(b), e), of.back(b))

# no trace is an end that says nothing
def silent(-X: Type, +u: O(), +tr: Trs(), no: {Outcome.says(u) == False{} : Bool}, e: {T.Outcome.of(tr) == u : O()}) -> X:
  K.ft(X, Equal.trans(Bool, True{}, Outcome.says(T.Outcome.of(tr)), False{}, Equal.sym(Bool, Outcome.says(T.Outcome.of(tr)), True{}, of.says(tr)), (%Equal.sym(O(), T.Outcome.of(tr), u, e) : {Outcome.says(_) == False{} : Bool}; no)))

def Eval(+p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +tr: Trs()) -> Type:
  Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>

def eval.of(+p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +tr: Trs(), g: Rf.Gives(p, i, rs, tr)) -> Eval(p, i, rs, tr):
  (+ns, e) = g
  (ns, e)

def gives.of(+p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +tr: Trs(), g: Eval(p, i, rs, tr)) -> Rf.Gives(p, i, rs, tr):
  (+ns, +e) = g
  (ns, e)

def wrong.of(+w: T.Bytes(), +p: T.Bytes(), +f: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +e: W.Wasm.Engine, +o: O(), +tr: Trs(), +same: {o == T.Outcome.of(tr) : O()}, h: Ending(p, i, rs, Ord(f, w, i, rs, e), o), wr: Rf.Right.wrong(w, p)) -> Eval(p, i, rs, tr):
  match h:
    case Inl{g}: silent(Eval(p, i, rs, tr), Oc.Outcome.not_done{}, tr, {==}, K.sym_trans(O(), o, T.Outcome.of(tr), Oc.Outcome.not_done{}, same, g))
    case Inr{Inl{Tuple{+u, Tuple{g, v}}}}: %of.one(u, tr, K.sym_trans(O(), o, T.Outcome.of(u), T.Outcome.of(tr), g, same)) : Eval(p, i, rs, _); eval.of(p, i, rs, u, v)
    case Inr{Inr{g}}: wr(f)(i)(rs)(e)(tr)(K.sym_trans(O(), o, Ord(f, w, i, rs, e), T.Outcome.of(tr), g, same))

def Outcome.stops(o: O()) -> Bool:
  match o:
    case Oc.Outcome.unsupported{}: True{}
    case _: False{}

def subset.of(+w: T.Bytes(), +p: T.Bytes(), +f: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +e: W.Wasm.Engine, +o: O(), h: Ending(p, i, rs, Ord(f, w, i, rs, e), o), +bad: {o == Oc.Outcome.unsupported{} : O()}, sb: Sub(w)) -> Empty:
  match h:
    case Inl{g}: K.ff(Empty, Equal.cong(O(), Bool, x => Outcome.stops(x), Oc.Outcome.not_done{}, Oc.Outcome.unsupported{}, K.sym_trans(O(), o, Oc.Outcome.not_done{}, Oc.Outcome.unsupported{}, g, bad)))
    case Inr{Inl{Tuple{+u, Tuple{g, _}}}}: silent(Empty, Oc.Outcome.unsupported{}, u, {==}, K.sym_trans(O(), o, T.Outcome.of(u), Oc.Outcome.unsupported{}, g, bad))
    case Inr{Inr{g}}: sb(f)(i)(rs)(e)(K.sym_trans(O(), o, Ord(f, w, i, rs, e), Oc.Outcome.unsupported{}, g, bad))

# Laws two and three
# ------------------

def Over(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), +f: Nat, +g: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +d: R.Driver<H>) -> Type:
  Either<Rf.Yes(Rl.is_done(L.Loop(~H, ~machine, w, a, b, f, g, i, rs, d))), L.Replay(p, w, f, i, rs, L.Engine.of(~H, d), L.Loop(~H, ~machine, w, a, b, f, g, i, rs, d))>

def over.done(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +a: T.Bytes(), +b: T.Bytes(), +f: Nat, +g: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +d: R.Driver<H>,
  done: Rf.Yes(Rl.is_done(Ord(f, w, i, rs, L.Engine.of(~H, d)))), h: Over(~H, ~machine, w, a, b, p, f, g, i, rs, d), wr: Rf.Right.wrong(w, p)) -> Rf.Yes(Rl.is_done(Lp(~H, ~machine, w, a, b, f, g, i, rs, d))):
  match h:
    case Inl{x}: x
    case Inr{x}: %Equal.sym(O(), Lp(~H, ~machine, w, a, b, f, g, i, rs, d), Ord(f, w, i, rs, L.Engine.of(~H, d)), replayed(f, w, ds, p, read, i, rs, L.Engine.of(~H, d), Lp(~H, ~machine, w, a, b, f, g, i, rs, d), x, wr)) : Rf.Yes(Rl.is_done(_)); done

def any.fin(+p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +x: O(), +o: O(), +done: Rf.Yes(Rl.is_done(o)), h: Ending(p, i, rs, x, o)) -> Fin(p, i, rs, x, o):
  match h:
    case Inl{e}: K.ff(Fin(p, i, rs, x, o), (%e : Rf.Yes(Rl.is_done(_)); done))
    case Inr{y}: y

# a run with enough rounds, whose ordinary program ends
def second.fin(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +a: T.Bytes(), +b: T.Bytes(), +f: Nat, +g: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +d: R.Driver<H>,
  right: L.Loop.right(~H, ~machine, w, a, b, p), asks: L.Loop.asks(~H, ~machine, w, a, b, p), +done: Rf.Yes(Rl.is_done(Lp(~H, ~machine, w, a, b, f, g, i, rs, d))),
  h: Either<{Host(~H, ~machine, w, a, b, f, i, rs, d) == Lp(~H, ~machine, w, a, b, f, g, i, rs, d) : O()}, Sigma<Nat, e => {Host(~H, ~machine, w, a, b, f, i, rs, d) == Falls(~H, ~machine, w, a, b, f, e, i, rs, d) : O()}>>, wr: Rf.Right.wrong(w, p)) ->
  Fin(p, i, rs, Ord(f, w, i, rs, L.Engine.of(~H, d)), Host(~H, ~machine, w, a, b, f, i, rs, d)):
  match h:
    case Inl{+e}:
      fin.move(p, i, rs, Ord(f, w, i, rs, L.Engine.of(~H, d)), Host(~H, ~machine, w, a, b, f, i, rs, d), Lp(~H, ~machine, w, a, b, f, g, i, rs, d), e,
        any.fin(p, i, rs, Ord(f, w, i, rs, L.Engine.of(~H, d)), Lp(~H, ~machine, w, a, b, f, g, i, rs, d), done, loop.any(f, w, ds, p, read, i, rs, L.Engine.of(~H, d), Lp(~H, ~machine, w, a, b, f, g, i, rs, d), right(f)(g)(i)(rs)(d), wr)))
    case Inr{Tuple{+k, +e}}:
      fin.move(p, i, rs, Ord(f, w, i, rs, L.Engine.of(~H, d)), Host(~H, ~machine, w, a, b, f, i, rs, d), Falls(~H, ~machine, w, a, b, f, k, i, rs, d), e,
        fall.fin(f, w, ds, p, read, i, rs, L.Engine.of(~H, d), L.Sent(~H, ~machine, w, a, b, f, k, i, rs, d), asks(f)(k)(i)(rs)(d), wr))

def run.fin(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +a: T.Bytes(), +b: T.Bytes(), +f: Nat, +g: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +d: R.Driver<H>,
  h: Two(~H, ~machine, w, a, b, p), over: Over(~H, ~machine, w, a, b, p, f, g, i, rs, d), l: Rf.Yes(Nat.is_le(1n+Nat.add(g, g), 2n+f)), done: Rf.Yes(Rl.is_done(Ord(f, w, i, rs, L.Engine.of(~H, d)))), wr: Rf.Right.wrong(w, p), wr2: Rf.Right.wrong(w, p)) ->
  Fin(p, i, rs, Ord(f, w, i, rs, L.Engine.of(~H, d)), Run(~H, ~machine, w, p, a, b, f, i, rs, d)):
  (right, asks) = h
  +o = {over.done(~H, ~machine, w, ds, p, read, a, b, f, g, i, rs, d, done, over, wr) : Rf.Yes(Rl.is_done(Lp(~H, ~machine, w, a, b, f, g, i, rs, d)))}
  fin.move(p, i, rs, Ord(f, w, i, rs, L.Engine.of(~H, d)), Run(~H, ~machine, w, p, a, b, f, i, rs, d), Host(~H, ~machine, w, a, b, f, i, rs, d), run.is(~H, ~machine, w, a, b, f, i, rs, d),
    second.fin(~H, ~machine, w, ds, p, read, a, b, f, g, i, rs, d, right, asks, o, snd(First(~H, ~machine, w, a, b, f, i, rs, d), Second(~H, ~machine, w, a, b, f, i, rs, d), ships(~H, ~machine, w, a, b, f, i, rs, d))(g)(l)(o), wr2))

# the fuel for g requests, the roles and the ordinary program
def Fuel(+g: Nat, +least: Nat, +k: Nat) -> Nat:
  Nat.add(Nat.add(g, g), Nat.add(least, k))

def fuel.rounds(+g: Nat, +least: Nat, +k: Nat) -> Rf.Yes(Nat.is_le(1n+Nat.add(g, g), 2n+Fuel(g, least, k))):
  K.le.succ(Nat.add(g, g), Fuel(g, least, k), K.le.add(Nat.add(g, g), Nat.add(least, k)))

def fuel.least(+g: Nat, +least: Nat, +k: Nat) -> Rf.Yes(Nat.is_le(least, Fuel(g, least, k))):
  K.le.trans(least, Nat.add(least, k), Fuel(g, least, k), K.le.add(least, k), K.le.right(Nat.add(g, g), Nat.add(least, k)))

def fuel.own(+g: Nat, +least: Nat, +k: Nat) -> Rf.Yes(Nat.is_le(k, Fuel(g, least, k))):
  K.le.trans(k, Nat.add(least, k), Fuel(g, least, k), K.le.right(least, k), K.le.right(Nat.add(g, g), Nat.add(least, k)))

def Ends(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +s: R.Size<Z>) -> Type:
  Sigma<Nat, g => Sigma<Nat, least => @+f: Nat -> Rf.Yes(Nat.is_le(least, f)) -> @+d: R.Driver<H> -> {R.Driver.size(~H, ~Z, ~size, d) == s : R.Size<Z>} -> Over(~H, ~machine, w, a, b, p, f, g, i, rs, d)>>

# G: what the ordinary program ends with
def fin.goal(-G: O() -> Data, +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +i: T.Bytes(), +rs: Rf.Bs(), +tr: Trs(), +given: Rf.Gives(p, i, rs, tr), +x: O(), +o: O(), h: Fin(p, i, rs, x, o), g: G(x), t: G(T.Outcome.of(tr))) -> G(o):
  match h:
    case Inl{Tuple{+u, Tuple{+e, v}}}: %Equal.sym(O(), o, T.Outcome.of(u), e) : G(_); %Rf.gives.one(ds, p, read, i, rs, tr, u, given, v) : G(T.Outcome.of(_)); t
    case Inr{+e}: %Equal.sym(O(), o, x, e) : G(_); g

def trace.done(tr: Trs()) -> Rf.Yes(Rl.is_done(T.Outcome.of(tr))):
  match tr:
    case Sn.Session.Trace.halt{_, _}: {==}
    case Sn.Session.Trace.yield{_}: {==}

# a trace, or a limit of the ordinary program
def Failed(+tr: Trs(), +x: O()) -> Data:
  Either<&2, &2, {x == T.Outcome.of(tr) : O()}, Rf.Yes(Ws.Outcome.is_limit(x))>

def failed.of(-tr: Trs(), -x: O(), h: Either<{x == T.Outcome.of(tr) : O()}, Rf.Yes(Ws.Outcome.is_limit(x))>) -> Failed(tr, x):
  match h:
    case Inl{e}: Inl{e}
    case Inr{e}: Inr{e}

def failed.back(-tr: Trs(), -x: O(), h: Failed(tr, x)) -> Either<{x == T.Outcome.of(tr) : O()}, Rf.Yes(Ws.Outcome.is_limit(x))>:
  match h:
    case Inl{e}: Inl{e}
    case Inr{e}: Inr{e}

def limit.done(x: O(), h: Rf.Yes(Ws.Outcome.is_limit(x))) -> Rf.Yes(Rl.is_done(x)):
  match x h:
    case Oc.Outcome.not_done{} e: e
    case Oc.Outcome.halt{_, _} _: {==}
    case Oc.Outcome.yield{_} _: {==}
    case Oc.Outcome.out_of_memory{} _: {==}
    case Oc.Outcome.out_of_stack{} _: {==}
    case Oc.Outcome.refused{} _: {==}
    case Oc.Outcome.no_result{} _: {==}
    case Oc.Outcome.unsupported{} _: {==}
    case Oc.Outcome.trap{} _: {==}

def same.done(+x: O(), +tr: Trs(), e: {x == T.Outcome.of(tr) : O()}) -> Rf.Yes(Rl.is_done(x)):
  %Equal.sym(O(), x, T.Outcome.of(tr), e) : Rf.Yes(Rl.is_done(_))
  trace.done(tr)

def failed.done(+tr: Trs(), +x: O(), h: Failed(tr, x)) -> Rf.Yes(Rl.is_done(x)):
  match h:
    case Inl{e}: same.done(x, tr, e)
    case Inr{e}: limit.done(x, e)

def Size.word(~Z: Data, s: R.Size<Z>) -> Word(64n):
  match s:
    case R.Size{o, _, _, _}: o

def size.word(~H: Data, ~Z: Data, ~size: H -> Z, d: R.Driver<H>) -> {Size.word(~Z, R.Driver.size(~H, ~Z, ~size, d)) == Ws.Engine.pages(L.Engine.of(~H, d)) : Word(64n)}:
  match d:
    case R.Driver{_, _, _, _, _}: {==}

def size.of(~H: Data, ~Z: Data, ~size: H -> Z, +d: R.Driver<H>, +s: R.Size<Z>, e: {R.Driver.size(~H, ~Z, ~size, d) == s : R.Size<Z>}) -> {Ws.Engine.pages(L.Engine.of(~H, d)) == Size.word(~Z, s) : Word(64n)}:
  K.sym_trans(Word(64n), Size.word(~Z, R.Driver.size(~H, ~Z, ~size, d)), Ws.Engine.pages(L.Engine.of(~H, d)), Size.word(~Z, s), size.word(~H, ~Z, ~size, d), Equal.cong(R.Size<Z>, Word(64n), x => Size.word(~Z, x), R.Driver.size(~H, ~Z, ~size, d), s, e))

def open.of(~H: Data, d: R.Driver<H>, e: Rf.Yes(R.Driver.is_open(~H, d))) -> Rf.Yes(Ws.Engine.is_open(L.Engine.of(~H, d))):
  match d e:
    case R.Driver{_, _, _, _, _} g: g

def enough.of(~Z: Data, +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +ns: List<&2, Nat>, s: R.Size<Z>, e: Rf.Yes(R.Size.is_enough(~Z, p, i, rs, ns, s))) -> Rf.Yes(Ws.Pages.are_enough(p, i, rs, ns, Size.word(~Z, s))):
  match s e:
    case R.Size{_, _, _, _} g: g

# G holds for a trace, and for what the ordinary program gives with k steps, which ends. So it holds for the pair with a fuel from k on
def goal.at(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, -G: O() -> Data, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +a: T.Bytes(), +b: T.Bytes(), +g: Nat, +least: Nat, +k: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +d: R.Driver<H>,
  +tr: Trs(), +given: Rf.Gives(p, i, rs, tr), h: Two(~H, ~machine, w, a, b, p), over: Over(~H, ~machine, w, a, b, p, Fuel(g, least, k), g, i, rs, d), more: L.Wasm.more(w),
  +done: Rf.Yes(Rl.is_done(Ord(k, w, i, rs, L.Engine.of(~H, d)))), +own: G(Ord(k, w, i, rs, L.Engine.of(~H, d))), t: G(T.Outcome.of(tr)), wr: Rf.Right.wrong(w, p), wr2: Rf.Right.wrong(w, p)) -> G(Run(~H, ~machine, w, p, a, b, Fuel(g, least, k), i, rs, d)):
  +f = {Fuel(g, least, k) : Nat}
  +x = {Ord(f, w, i, rs, L.Engine.of(~H, d)) : O()}
  +y = {Ord(k, w, i, rs, L.Engine.of(~H, d)) : O()}
  +e = {more(k)(f)(i)(rs)(L.Engine.of(~H, d))(fuel.own(g, least, k))(done) : {x == y : O()}}
  fin.goal(G, ds, p, read, i, rs, tr, given, x, Run(~H, ~machine, w, p, a, b, f, i, rs, d),
    run.fin(~H, ~machine, w, ds, p, read, a, b, f, g, i, rs, d, h, over, fuel.rounds(g, least, k), (%Equal.sym(O(), x, y, e) : Rf.Yes(Rl.is_done(_)); done), wr, wr2), (%Equal.sym(O(), x, y, e) : G(_); own), t)

def Tops(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +p: T.Bytes(), +a: T.Bytes(), +b: T.Bytes()) -> Type:
  L.Facts(~H, ~Z, ~size, ~machine, w, a, b, p)

def failure.one(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +a: T.Bytes(), +b: T.Bytes(), +g: Nat, +least: Nat, +k: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +d: R.Driver<H>,
  +tr: Trs(), +given: Rf.Gives(p, i, rs, tr), h: Two(~H, ~machine, w, a, b, p), over: Over(~H, ~machine, w, a, b, p, Fuel(g, least, k), g, i, rs, d), more: L.Wasm.more(w),
  +own: Failed(tr, Ord(k, w, i, rs, L.Engine.of(~H, d))), wr: Rf.Right.wrong(w, p), wr2: Rf.Right.wrong(w, p)) -> Either<{Run(~H, ~machine, w, p, a, b, Fuel(g, least, k), i, rs, d) == T.Outcome.of(tr) : O()}, Rf.Yes(Ws.Outcome.is_limit(Run(~H, ~machine, w, p, a, b, Fuel(g, least, k), i, rs, d)))>:
  failed.back(tr, Run(~H, ~machine, w, p, a, b, Fuel(g, least, k), i, rs, d), goal.at(~H, ~machine, x => Failed(tr, x), w, ds, p, read, a, b, g, least, k, i, rs, d, tr, given, h, over, more, failed.done(tr, Ord(k, w, i, rs, L.Engine.of(~H, d)), own), own, Inl{{==}}, wr, wr2))

def failure.at(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +tr: Trs(), +given: Rf.Gives(p, i, rs, tr), +s: R.Size<Z>,
  h: Two(~H, ~machine, w, a, b, p), more: L.Wasm.more(w), ends: Ends(~H, ~Z, ~size, ~machine, w, a, b, p, i, rs, s),
  own: Sigma<Nat, k => @+e: W.Wasm.Engine -> {Ws.Engine.pages(e) == Size.word(~Z, s) : Word(64n)} -> Either<{Ord(k, w, i, rs, e) == T.Outcome.of(tr) : O()}, Rf.Yes(Ws.Outcome.is_limit(Ord(k, w, i, rs, e)))>>, wr: Rf.Right.wrong(w, p), wr2: Rf.Right.wrong(w, p)) ->
  Sigma<Nat, f => @+d: R.Driver<H> -> {R.Driver.size(~H, ~Z, ~size, d) == s : R.Size<Z>} -> Either<{Run(~H, ~machine, w, p, a, b, f, i, rs, d) == T.Outcome.of(tr) : O()}, Rf.Yes(Ws.Outcome.is_limit(Run(~H, ~machine, w, p, a, b, f, i, rs, d)))>>:
  (+g, (+least, over)) = ends
  (+k, own1) = own
  (Fuel(g, least, k), +d => +e => failure.one(~H, ~machine, w, ds, p, read, a, b, g, least, k, i, rs, d, tr, given, h, over(Fuel(g, least, k))(fuel.least(g, least, k))(d)(e), more,
    failed.of(tr, Ord(k, w, i, rs, L.Engine.of(~H, d)), own1(L.Engine.of(~H, d))(size.of(~H, ~Z, ~size, d, s, e))), wr, wr2))

def memory.one(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +a: T.Bytes(), +b: T.Bytes(), +g: Nat, +least: Nat, +k: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +d: R.Driver<H>,
  +tr: Trs(), +given: Rf.Gives(p, i, rs, tr), h: Two(~H, ~machine, w, a, b, p), over: Over(~H, ~machine, w, a, b, p, Fuel(g, least, k), g, i, rs, d), more: L.Wasm.more(w),
  +own: {Ord(k, w, i, rs, L.Engine.of(~H, d)) == T.Outcome.of(tr) : O()}, wr: Rf.Right.wrong(w, p), wr2: Rf.Right.wrong(w, p)) -> {Run(~H, ~machine, w, p, a, b, Fuel(g, least, k), i, rs, d) == T.Outcome.of(tr) : O()}:
  goal.at(~H, ~machine, x => {x == T.Outcome.of(tr) : O()}, w, ds, p, read, a, b, g, least, k, i, rs, d, tr, given, h, over, more, same.done(Ord(k, w, i, rs, L.Engine.of(~H, d)), tr, own), own, {==}, wr, wr2)

def memory.at(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +tr: Trs(), +given: Rf.Gives(p, i, rs, tr), +s: R.Size<Z>,
  h: Two(~H, ~machine, w, a, b, p), more: L.Wasm.more(w), ends: Ends(~H, ~Z, ~size, ~machine, w, a, b, p, i, rs, s),
  own: Sigma<Nat, k => @+e: W.Wasm.Engine -> {Ws.Engine.pages(e) == Size.word(~Z, s) : Word(64n)} -> Rf.Yes(Ws.Engine.is_open(e)) -> {Ord(k, w, i, rs, e) == T.Outcome.of(tr) : O()}>, wr: Rf.Right.wrong(w, p), wr2: Rf.Right.wrong(w, p)) ->
  Sigma<Nat, f => @+d: R.Driver<H> -> {R.Driver.size(~H, ~Z, ~size, d) == s : R.Size<Z>} -> Rf.Yes(R.Driver.is_open(~H, d)) -> {Run(~H, ~machine, w, p, a, b, f, i, rs, d) == T.Outcome.of(tr) : O()}>:
  (+g, (+least, over)) = ends
  (+k, own1) = own
  (Fuel(g, least, k), +d => +e => o => memory.one(~H, ~machine, w, ds, p, read, a, b, g, least, k, i, rs, d, tr, given, h, over(Fuel(g, least, k))(fuel.least(g, least, k))(d)(e), more,
    own1(L.Engine.of(~H, d))(size.of(~H, ~Z, ~size, d, s, e))(open.of(~H, d, o)), wr, wr2))

# The four laws
# -------------

def two(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, ~Z: Data, ~size: H -> Z, +w: T.Bytes(), +p: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), h: Tops(~H, ~Z, ~size, ~machine, w, p, a, b)) -> Two(~H, ~machine, w, a, b, p):
  (x, (y, _)) = h
  (x, y)

def four.one(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +a: T.Bytes(), +b: T.Bytes(), h: Tops(~H, ~Z, ~size, ~machine, w, p, a, b), wr: Rf.Right.wrong(w, p), wr2: Rf.Right.wrong(w, p)) ->
  T.NoWrongTrace(R.Driver<H>, f => i => rs => d => R.run(~H, ~machine, f, Both.bytes(w, p, a, b), i, rs, d), p):
  +f => +i => +rs => +d => +tr => +e => wrong.of(w, p, f, i, rs, L.Engine.of(~H, d), Run(~H, ~machine, w, p, a, b, f, i, rs, d), tr, e, run.any(~H, ~machine, w, ds, p, read, a, b, f, i, rs, d, two(~H, ~machine, ~Z, ~size, w, p, a, b, h), wr), wr2)

def four.two(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +a: T.Bytes(), +b: T.Bytes(), h: Tops(~H, ~Z, ~size, ~machine, w, p, a, b), fa: None2(w, p), wr: Rf.Right.wrong(w, p), wr2: Rf.Right.wrong(w, p)) ->
  T.NoOtherFailure(R.Driver<H>, R.Size<Z>, d => R.Driver.size(~H, ~Z, ~size, d), o => Ws.Outcome.is_limit(o), f => i => rs => d => R.run(~H, ~machine, f, Both.bytes(w, p, a, b), i, rs, d), p):
  (x, (y, ends)) = h
  +i => +rs => +ns => +tr => +s => +e => failure.at(~H, ~Z, ~size, ~machine, w, ds, p, read, a, b, i, rs, tr, (ns, e), s, (x, y), Mo.more(w), ends(i)(rs)(tr)((ns, e))(s), fa(i)(rs)(ns)(tr)(Size.word(~Z, s))(e), wr, wr2)

def four.three(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +a: T.Bytes(), +b: T.Bytes(), h: Tops(~H, ~Z, ~size, ~machine, w, p, a, b), me: Mem(w, p), wr: Rf.Right.wrong(w, p), wr2: Rf.Right.wrong(w, p)) ->
  T.EnoughMemory(R.Driver<H>, R.Size<Z>, d => R.Driver.size(~H, ~Z, ~size, d), d => R.Driver.is_open(~H, d), q => i => rs => ns => s => R.Size.is_enough(~Z, q, i, rs, ns, s), f => i => rs => d => R.run(~H, ~machine, f, Both.bytes(w, p, a, b), i, rs, d), p):
  (x, (y, ends)) = h
  +i => +rs => +ns => +tr => +s => +e => g => memory.at(~H, ~Z, ~size, ~machine, w, ds, p, read, a, b, i, rs, tr, (ns, e), s, (x, y), Mo.more(w), ends(i)(rs)(tr)((ns, e))(s), me(i)(rs)(ns)(tr)(Size.word(~Z, s))(e)(enough.of(~Z, p, i, rs, ns, s, g)), wr, wr2)

def four.four(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +a: T.Bytes(), +b: T.Bytes(), h: Tops(~H, ~Z, ~size, ~machine, w, p, a, b), sb: Sub(w), wr: Rf.Right.wrong(w, p)) ->
  T.InSubset(R.Driver<H>, f => i => rs => d => R.run(~H, ~machine, f, Both.bytes(w, p, a, b), i, rs, d)):
  +f => +i => +rs => +d => e => subset.of(w, p, f, i, rs, L.Engine.of(~H, d), Run(~H, ~machine, w, p, a, b, f, i, rs, d), run.any(~H, ~machine, w, ds, p, read, a, b, f, i, rs, d, two(~H, ~machine, ~Z, ~size, w, p, a, b, h), wr), e, sb)

# FACT, for each module w that is right for p. A function can be used once, so the four laws take the facts one time each, and what w is ten times
def right(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +a: T.Bytes(), +b: T.Bytes(),
  h: Tops(~H, ~Z, ~size, ~machine, w, p, a, b), h2: Tops(~H, ~Z, ~size, ~machine, w, p, a, b), h3: Tops(~H, ~Z, ~size, ~machine, w, p, a, b), h4: Tops(~H, ~Z, ~size, ~machine, w, p, a, b), rs: R.Rights(w, p, 10n)) -> R.Right(~H, ~Z, ~size, ~machine, Both.bytes(w, p, a, b), p):
  (r1, k1) = rs
  (r2, k2) = k1
  (r3, k3) = k2
  (r4, k4) = k3
  (r5, k5) = k4
  (r6, k6) = k5
  (r7, k7) = k6
  (r8, k8) = k7
  (r9, k9) = k8
  (r10, k10) = k9
  (four.one(~H, ~Z, ~size, ~machine, w, ds, p, read, a, b, h, right.wrong(w, p, r1), right.wrong(w, p, r2)), (four.two(~H, ~Z, ~size, ~machine, w, ds, p, read, a, b, h2, right.failure(w, p, r3), right.wrong(w, p, r4), right.wrong(w, p, r5)), (four.three(~H, ~Z, ~size, ~machine, w, ds, p, read, a, b, h3, right.memory(w, p, r6), right.wrong(w, p, r7), right.wrong(w, p, r8)), four.four(~H, ~Z, ~size, ~machine, w, ds, p, read, a, b, h4, right.subset(w, p, r9), right.wrong(w, p, r10)))))

# the two pairs
def Wasm.facts(+w: T.Bytes(), +p: T.Bytes(), +a: T.Bytes(), +b: T.Bytes()) -> Type:
  Tops(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~R.Wasm.machine, w, p, a, b)

def wasm.right(+w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +a: T.Bytes(), +b: T.Bytes(), h: Wasm.facts(w, p, a, b), h2: Wasm.facts(w, p, a, b), h3: Wasm.facts(w, p, a, b), h4: Wasm.facts(w, p, a, b), rs: R.Rights(w, p, 10n)) ->
  R.Right(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~R.Wasm.machine, Both.bytes(w, p, a, b), p):
  right(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~R.Wasm.machine, w, ds, p, read, a, b, h, h2, h3, h4, rs)

def Spirv.facts(+w: T.Bytes(), +p: T.Bytes(), +a: T.Bytes(), +b: T.Bytes()) -> Type:
  Tops(~S.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, ~R.Spirv.machine, w, p, a, b)

def spirv.right(+w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +a: T.Bytes(), +b: T.Bytes(), h: Spirv.facts(w, p, a, b), h2: Spirv.facts(w, p, a, b), h3: Spirv.facts(w, p, a, b), h4: Spirv.facts(w, p, a, b), rs: R.Rights(w, p, 10n)) ->
  R.Right(~S.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, ~R.Spirv.machine, Both.bytes(w, p, a, b), p):
  right(~S.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, ~R.Spirv.machine, w, ds, p, read, a, b, h, h2, h3, h4, rs)

# what is left to prove for them
