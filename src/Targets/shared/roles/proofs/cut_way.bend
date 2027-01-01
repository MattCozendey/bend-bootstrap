# The way of the cut of a frame, in Flow
# ======================================
#
# The cut c2 of the code of a frame has no branch and one call, which is the hook. LEMMA call.of: so when its run is at the end of a block that calls d, then d is
# the hook with the frame g that the cut pushed, and the run comes there with any other blocks zs too. hook_source.bend says that the frame gets stuck and its cut too, or
# that the source program gives a value to g. LEMMA comes: when the cut calls d, it is the second case. LEMMA not.wrong: the cut is never wrong.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../shared/target.bend as Tg
import ../cut.bend as Cu
import ./cut_found.bend as F
import ./hook_source.bend as Hs
import ./more_run.bend as M
import ./state.bend as St
import ./talk_held.bend as Th
import ./turns_flow.bend as Tf
import ./value_helper.bend as H
import ./value_main.bend as Vm

def MC() -> Data:
  Maybe<&2, Fl.Code>

def Hls() -> Data:
  Maybe<&2, Nc.Holes()>

# The end of a cut
# ----------------

def Ask.code() -> Fl.Code:
  Fl.Code.app{False{}, Fl.Atom.imm{Fl.Val.fun{Cu.Hook.fn(), Fl.Val.nil{}}}, Fl.Atom.imm{Fl.Val.opq{}}}

# where the cut calls the hook, with the values w and the frames fs
def Ask(+w: Fl.Val, +fs: M.Fs()) -> Fl.State:
  Fl.State{Ask.code(), w, fs}

def Hook.call(+fs: M.Fs()) -> Ss.Call:
  Ss.Call.block{Cu.Hook.fn(), Fl.Way.fun{False{}}, Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}, fs}

# the state s calls d: this is the hook, with the frame g on top of js. With the blocks zs too the cut c2 comes to s from the values v
def Asks(+zs: M.Bs(), +c2: Fl.Code, +v: Fl.Val, +js: M.Fs(), +s: Fl.State, +d: Ss.Call) -> Type:
  Sigma<Fl.Frame, g => Sigma<Fl.Val, w => Sigma<Nat, j => {s == Ask(w, Con{g, js}) : Fl.State} & {d == Hook.call(Con{g, js}) : Ss.Call} & {Fl.State.run(j, zs, Wa.St(c2, v, js)) == Fl.Step.next{Ask(w, Con{g, js})} : Fl.Step}>>>

# so for each cut of the code c
def Each(+zs: M.Bs(), +c: Fl.Code) -> Type:
  @+i: Nat -> @+h0: Nc.Holes() -> @+v: Fl.Val -> @+c2: Fl.Code -> {Cu.Code.cut(c, Fl.Val.length(v), h0, Cu.End.value{}) == Some{c2} : MC()} -> @+bs: M.Bs() -> @+hk: Vm.Has.hook(bs) -> @+js: M.Fs() -> @+s: Fl.State -> @+d: Ss.Call ->
    {Fl.State.run(i, bs, Wa.St(c2, v, js)) == Fl.Step.next{s} : Fl.Step} -> {Ss.Tail.call(s) == Some{d} : Maybe<&2, Ss.Call>} -> Asks(zs, c2, v, js, s, d)

def State.or(s: Fl.Step, d: Fl.State) -> Fl.State:
  match s:
    case Fl.Step.next{t}:
      t
    case _:
      d

def next.inj(+s: Fl.State, -t: Fl.State, e: {Fl.Step.next{s} == Fl.Step.next{t} : Fl.Step}) -> {s == t : Fl.State}:
  Equal.cong(Fl.Step, Fl.State, x => State.or(x, s), Fl.Step.next{s}, Fl.Step.next{t}, e)

def no.call(-G: Type, -t: Fl.State, +s: Fl.State, +d: Ss.Call, +no: {Ss.Tail.call(t) == None{} : Maybe<&2, Ss.Call>}, +e: {Fl.Step.next{t} == Fl.Step.next{s} : Fl.Step}, +g: {Ss.Tail.call(s) == Some{d} : Maybe<&2, Ss.Call>}) -> G:
  K.none.some(Ss.Call, G, d, Equal.trans(Maybe<&2, Ss.Call>, None{}, Ss.Tail.call(t), Some{d}, Equal.sym(Maybe<&2, Ss.Call>, Ss.Tail.call(t), None{}, no),
    Equal.trans(Maybe<&2, Ss.Call>, Ss.Tail.call(t), Ss.Tail.call(s), Some{d}, Equal.cong(Fl.State, Maybe<&2, Ss.Call>, x => Ss.Tail.call(x), t, s, Equal.sym(Fl.State, s, t, next.inj(s, t, Equal.sym(Fl.Step, Fl.Step.next{t}, Fl.Step.next{s}, e)))), g)))

# a run that ended is not at a next step
def ended(-G: Type, +k: Nat, -bs: M.Bs(), +x: Fl.Step, +s: Fl.State, +no: {Rf.is_next(x) == False{} : Bool}, +e: {Fl.State.run(k, bs, x) == Fl.Step.next{s} : Fl.Step}) -> G:
  Rf.no.next(G, x, s, no, Equal.trans(Fl.Step, x, Fl.State.run(k, bs, x), Fl.Step.next{s}, Equal.sym(Fl.Step, Fl.State.run(k, bs, x), x, Rf.run.end(k, bs, x, no)), e))

# The instructions before the push
# --------------------------------

# one step more at the start
def asks.up(+zs: M.Bs(), -c2: Fl.Code, +v: Fl.Val, +r: Fl.Code, +u: Fl.Val, +js: M.Fs(), +s: Fl.State, +d: Ss.Call, one: {Fl.State.step(zs, Fl.State{c2, v, js}) == Wa.St(r, u, js) : Fl.Step}, h: Asks(zs, r, u, js, s, d)) -> Asks(zs, c2, v, js, s, d):
  (+g, h1) = h
  (+w, h2) = h1
  (+j, h3) = h2
  (es, h4) = h3
  (ed, go) = h4
  (g, (w, (1n+j, (es, (ed, Equal.trans(Fl.Step, Fl.State.run(j, zs, Fl.State.step(zs, Fl.State{c2, v, js})), Fl.State.run(j, zs, Wa.St(r, u, js)), Fl.Step.next{Ask(w, Con{g, js})},
    Equal.cong(Fl.Step, Fl.Step, x => Fl.State.run(j, zs, x), Fl.State.step(zs, Fl.State{c2, v, js}), Wa.St(r, u, js), one), go))))))

# k more steps after the instruction. e1: with the blocks bs it does o
def on.step(+zs: M.Bs(), o: F.Do, -i: Fl.Code -> Fl.Code, +n: Nat, +d0: Fl.Code, +h1: Nc.Holes(), +r: Fl.Code, +v: Fl.Val, +k: Nat, +bs: M.Bs(), +hk: Vm.Has.hook(bs), +js: M.Fs(), +s: Fl.State, +d: Ss.Call, +l: F.Do.long(o, v, n), ez: {Fl.State.step(zs, Fl.State{i(r), v, js}) == F.Do.step(o, r, js) : Fl.Step},
  +q: {Cu.Code.cut(d0, Nat.add(n, Fl.Val.length(v)), h1, Cu.End.value{}) == Some{r} : MC()}, +e: {Fl.State.run(k, bs, F.Do.step(o, r, js)) == Fl.Step.next{s} : Fl.Step}, +g: {Ss.Tail.call(s) == Some{d} : Maybe<&2, Ss.Call>}, ih: Each(zs, d0)) -> Asks(zs, i(r), v, js, s, d):
  match o:
    case F.Do.on{+w}:
      asks.up(zs, i(r), v, r, w, js, s, d, ez,
        ih(k, h1, w, r, (%Equal.sym(Nat, Fl.Val.length(w), Nat.add(n, Fl.Val.length(v)), l) : {Cu.Code.cut(d0, _, h1, Cu.End.value{}) == Some{r} : MC()}; q), bs, hk, js, s, d, e, g))
    case F.Do.stuck{}:
      ended(Asks(zs, i(r), v, js, s, d), k, bs, Fl.Step.stuck{}, s, {==}, e)
    case F.Do.wrong{}:
      ended(Asks(zs, i(r), v, js, s, d), k, bs, Fl.Step.wrong{}, s, {==}, e)

def Quiet(-i: Fl.Code -> Fl.Code) -> Type:
  @+r: Fl.Code -> @+v: Fl.Val -> @+js: M.Fs() -> {Ss.Tail.call(Fl.State{i(r), v, js}) == None{} : Maybe<&2, Ss.Call>}

def on.did(+zs: M.Bs(), +o: F.Do, -i: Fl.Code -> Fl.Code, +n: Nat, +d0: Fl.Code, +h1: Nc.Holes(), +r: Fl.Code, +v: Fl.Val, +k: Nat, +bs: M.Bs(), +hk: Vm.Has.hook(bs), +js: M.Fs(), +s: Fl.State, +d: Ss.Call, +l: F.Do.long(o, v, n), 
  +both: K.P2({Fl.State.step(bs, Fl.State{i(r), v, js}) == F.Do.step(o, r, js) : Fl.Step}, {Fl.State.step(zs, Fl.State{i(r), v, js}) == F.Do.step(o, r, js) : Fl.Step}), +q: {Cu.Code.cut(d0, Nat.add(n, Fl.Val.length(v)), h1, Cu.End.value{}) == Some{r} : MC()},
  +e: {Fl.State.run(k, bs, Fl.State.step(bs, Fl.State{i(r), v, js})) == Fl.Step.next{s} : Fl.Step}, +g: {Ss.Tail.call(s) == Some{d} : Maybe<&2, Ss.Call>}, ih: Each(zs, d0)) -> Asks(zs, i(r), v, js, s, d):
  +one = {K.p2.fst({Fl.State.step(bs, Fl.State{i(r), v, js}) == F.Do.step(o, r, js) : Fl.Step}, {Fl.State.step(zs, Fl.State{i(r), v, js}) == F.Do.step(o, r, js) : Fl.Step}, both) : {Fl.State.step(bs, Fl.State{i(r), v, js}) == F.Do.step(o, r, js) : Fl.Step}}
  on.step(zs, o, i, n, d0, h1, r, v, k, bs, hk, js, s, d, l, K.p2.snd({Fl.State.step(bs, Fl.State{i(r), v, js}) == F.Do.step(o, r, js) : Fl.Step}, {Fl.State.step(zs, Fl.State{i(r), v, js}) == F.Do.step(o, r, js) : Fl.Step}, both), q, (%one : {Fl.State.run(k, bs, _) == Fl.Step.next{s} : Fl.Step}; e), g, ih)

def on.first(+zs: M.Bs(), -i: Fl.Code -> Fl.Code, +n: Nat, +d0: Fl.Code, +h1: Nc.Holes(), +r: Fl.Code, +v: Fl.Val, +k: Nat, +bs: M.Bs(), +hk: Vm.Has.hook(bs), +js: M.Fs(), +s: Fl.State, +d: Ss.Call, x: F.Instr(i, v, n),
  +q: {Cu.Code.cut(d0, Nat.add(n, Fl.Val.length(v)), h1, Cu.End.value{}) == Some{r} : MC()}, +e: {Fl.State.run(k, bs, Fl.State.step(bs, Fl.State{i(r), v, js})) == Fl.Step.next{s} : Fl.Step}, +g: {Ss.Tail.call(s) == Some{d} : Maybe<&2, Ss.Call>}, ih: Each(zs, d0)) -> Asks(zs, i(r), v, js, s, d):
  (+o, p) = x
  (+l, f) = p
  on.did(zs, o, i, n, d0, h1, r, v, k, bs, hk, js, s, d, l, f(bs, r, js, zs, r, js), q, e, g, ih)

# i: how many steps
def on.code(+zs: M.Bs(), k: Nat, -i: Fl.Code -> Fl.Code, +n: Nat, +d0: Fl.Code, +h1: Nc.Holes(), +r: Fl.Code, +v: Fl.Val, +bs: M.Bs(), +hk: Vm.Has.hook(bs), +js: M.Fs(), +s: Fl.State, +d: Ss.Call, x: F.Instr(i, v, n), quiet: Quiet(i),
  +q: {Cu.Code.cut(d0, Nat.add(n, Fl.Val.length(v)), h1, Cu.End.value{}) == Some{r} : MC()}, +e: {Fl.State.run(k, bs, Wa.St(i(r), v, js)) == Fl.Step.next{s} : Fl.Step}, +g: {Ss.Tail.call(s) == Some{d} : Maybe<&2, Ss.Call>}, ih: Each(zs, d0)) -> Asks(zs, i(r), v, js, s, d):
  match k:
    case 0n:
      no.call(Asks(zs, i(r), v, js, s, d), Fl.State{i(r), v, js}, s, d, quiet(r, v, js), e, g)
    case 1n+(+m):
      on.first(zs, i, n, d0, h1, r, v, m, bs, hk, js, s, d, x, q, e, g, ih)

# the cut y of the next code gives the cut c2 of the whole
def on.map(+zs: M.Bs(), y: MC(), -i: Fl.Code -> Fl.Code, +n: Nat, +d0: Fl.Code, +h1: Nc.Holes(), +c2: Fl.Code, +v: Fl.Val, +k: Nat, +bs: M.Bs(), +hk: Vm.Has.hook(bs), +js: M.Fs(), +s: Fl.State, +d: Ss.Call, x: F.Instr(i, v, n), quiet: Quiet(i),
  +q: {Cu.Code.cut(d0, Nat.add(n, Fl.Val.length(v)), h1, Cu.End.value{}) == y : MC()}, +c: {Maybe.map(&2, Fl.Code, Fl.Code, i, y) == Some{c2} : MC()}, +e: {Fl.State.run(k, bs, Wa.St(c2, v, js)) == Fl.Step.next{s} : Fl.Step}, +g: {Ss.Tail.call(s) == Some{d} : Maybe<&2, Ss.Call>}, ih: Each(zs, d0)) -> Asks(zs, c2, v, js, s, d):
  match y:
    case Some{+r}:
      +ec = {K.some.inj(Fl.Code, c2, i(r), Equal.sym(MC(), Some{i(r)}, Some{c2}, c)) : {c2 == i(r) : Fl.Code}}
      %Equal.sym(Fl.Code, c2, i(r), ec) : Asks(zs, _, v, js, s, d)
      on.code(zs, k, i, n, d0, h1, r, v, bs, hk, js, s, d, x, quiet, q, (%ec : {Fl.State.run(k, bs, Wa.St(_, v, js)) == Fl.Step.next{s} : Fl.Step}; e), g, ih)
    case None{}:
      K.none.some(Fl.Code, Asks(zs, c2, v, js, s, d), c2, c)

def on.bind(+zs: M.Bs(), hs: Hls(), -i: Fl.Code -> Fl.Code, +n: Nat, +d0: Fl.Code, +c2: Fl.Code, +v: Fl.Val, +k: Nat, +bs: M.Bs(), +hk: Vm.Has.hook(bs), +js: M.Fs(), +s: Fl.State, +d: Ss.Call, x: F.Instr(i, v, n), quiet: Quiet(i),
  +c: {Cu.Code.bind(hs, h => Cu.Code.cut(d0, Nat.add(n, Fl.Val.length(v)), h, Cu.End.value{}), i) == Some{c2} : MC()}, +e: {Fl.State.run(k, bs, Wa.St(c2, v, js)) == Fl.Step.next{s} : Fl.Step}, +g: {Ss.Tail.call(s) == Some{d} : Maybe<&2, Ss.Call>}, ih: Each(zs, d0)) -> Asks(zs, c2, v, js, s, d):
  match hs:
    case Some{+h1}:
      on.map(zs, Cu.Code.cut(d0, Nat.add(n, Fl.Val.length(v)), h1, Cu.End.value{}), i, n, d0, h1, c2, v, k, bs, hk, js, s, d, x, quiet, {==}, c, e, g, ih)
    case None{}:
      K.none.some(Fl.Code, Asks(zs, c2, v, js, s, d), c2, c)

# The push, and the hook
# ----------------------

# the hook is stuck in Flow
def hook.end(k: Nat, -G: Type, +bs: M.Bs(), +w: Fl.Val, +fs: M.Fs(), +s: Fl.State, +d: Ss.Call, +e: {Fl.State.run(k, bs, Vm.Asks(fs)) == Fl.Step.next{s} : Fl.Step}, +g: {Ss.Tail.call(s) == Some{d} : Maybe<&2, Ss.Call>}) -> G:
  match k:
    case 0n:
      no.call(G, Fl.State{Fl.Code.stuck{}, Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}, fs}, s, d, {==}, e, g)
    case 1n+(+m):
      ended(G, m, bs, Fl.Step.stuck{}, s, {==}, e)

def ask.at(+zs: M.Bs(), k: Nat, +c2: Fl.Code, +v: Fl.Val, +w: Fl.Val, +x: Fl.Frame, +bs: M.Bs(), +hk: Vm.Has.hook(bs), +js: M.Fs(), +s: Fl.State, +d: Ss.Call, one: {Fl.State.step(zs, Fl.State{c2, v, js}) == Fl.Step.next{Ask(w, Con{x, js})} : Fl.Step},
  +e: {Fl.State.run(k, bs, Fl.Step.next{Ask(w, Con{x, js})}) == Fl.Step.next{s} : Fl.Step}, +g: {Ss.Tail.call(s) == Some{d} : Maybe<&2, Ss.Call>}) -> Asks(zs, c2, v, js, s, d):
  match k:
    case 0n:
      +es = {next.inj(Ask(w, Con{x, js}), s, e) : {Ask(w, Con{x, js}) == s : Fl.State}}
      (x, (w, (1n, (Equal.sym(Fl.State, Ask(w, Con{x, js}), s, es), (Equal.sym(Ss.Call, Hook.call(Con{x, js}), d, K.some.inj(Ss.Call, Hook.call(Con{x, js}), d, (%Equal.sym(Fl.State, Ask(w, Con{x, js}), s, es) : {Ss.Tail.call(_) == Some{d} : Maybe<&2, Ss.Call>}; g))),
        one)))))
    case 1n+(+m):
      hook.end(m, Asks(zs, c2, v, js, s, d), bs, w, Con{x, js}, s, d, (%Vm.stop.asks(bs, hk, w, x, js) : {Fl.State.run(m, bs, _) == Fl.Step.next{s} : Fl.Step}; e), g)

def Push.code(+f: Nt.Fn, +as: List<&2, Fl.Atom>) -> Fl.Code:
  Fl.Code.push{f, as, Ask.code()}

def Push.to(ws: Maybe<&2, Fl.Val>, +f: Nt.Fn, +v: Fl.Val, +js: M.Fs()) -> Fl.Step:
  match ws:
    case Some{us}:
      Fl.Step.next{Ask(v, Con{Fl.Frame{f, us}, js})}
    case None{}:
      Fl.Step.wrong{}

def push.is(ws: Maybe<&2, Fl.Val>, +f: Nt.Fn, +v: Fl.Val, +js: M.Fs()) -> {Fl.Step.with(ws, vs => Fl.Step.next{Fl.State{Ask.code(), v, Con{Fl.Frame{f, vs}, js}}}) == Push.to(ws, f, v, js) : Fl.Step}:
  match ws:
    case Some{+us}:
      {==}
    case None{}:
      {==}

def push.does(+ws: Maybe<&2, Fl.Val>, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +v: Fl.Val, +cs: M.Bs(), +js: M.Fs(), +ew: {Fl.Atom.vals(v, as) == ws : Maybe<&2, Fl.Val>}) -> {Fl.State.step(cs, Fl.State{Push.code(f, as), v, js}) == Push.to(ws, f, v, js) : Fl.Step}:
  %ew : {Fl.State.step(cs, Fl.State{Push.code(f, as), v, js}) == Push.to(_, f, v, js) : Fl.Step}
  push.is(Fl.Atom.vals(v, as), f, v, js)

# ws: the values that go into the frame
def push.vals(+zs: M.Bs(), ws: Maybe<&2, Fl.Val>, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +v: Fl.Val, +k: Nat, +bs: M.Bs(), +hk: Vm.Has.hook(bs), +js: M.Fs(), +s: Fl.State, +d: Ss.Call, +ew: {Fl.Atom.vals(v, as) == ws : Maybe<&2, Fl.Val>},
  +e: {Fl.State.run(k, bs, Fl.State.step(bs, Fl.State{Push.code(f, as), v, js})) == Fl.Step.next{s} : Fl.Step}, +g: {Ss.Tail.call(s) == Some{d} : Maybe<&2, Ss.Call>}) -> Asks(zs, Push.code(f, as), v, js, s, d):
  match ws:
    case Some{+us}:
      ask.at(zs, k, Push.code(f, as), v, v, Fl.Frame{f, us}, bs, hk, js, s, d, push.does(Some{us}, f, as, v, zs, js, ew), (%push.does(Some{us}, f, as, v, bs, js, ew) : {Fl.State.run(k, bs, _) == Fl.Step.next{s} : Fl.Step}; e), g)
    case None{}:
      ended(Asks(zs, Push.code(f, as), v, js, s, d), k, bs, Fl.Step.wrong{}, s, {==}, (%push.does(None{}, f, as, v, bs, js, ew) : {Fl.State.run(k, bs, _) == Fl.Step.next{s} : Fl.Step}; e))

def push.code(+zs: M.Bs(), k: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +v: Fl.Val, +bs: M.Bs(), +hk: Vm.Has.hook(bs), +js: M.Fs(), +s: Fl.State, +d: Ss.Call, +e: {Fl.State.run(k, bs, Wa.St(Push.code(f, as), v, js)) == Fl.Step.next{s} : Fl.Step}, +g: {Ss.Tail.call(s) == Some{d} : Maybe<&2, Ss.Call>}) ->
  Asks(zs, Push.code(f, as), v, js, s, d):
  match k:
    case 0n:
      no.call(Asks(zs, Push.code(f, as), v, js, s, d), Fl.State{Push.code(f, as), v, js}, s, d, {==}, e, g)
    case 1n+(+m):
      push.vals(zs, Fl.Atom.vals(v, as), f, as, v, m, bs, hk, js, s, d, {==}, e, g)

def push.when(+zs: M.Bs(), ok: Bool, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +v: Fl.Val, +c2: Fl.Code, +k: Nat, +bs: M.Bs(), +hk: Vm.Has.hook(bs), +js: M.Fs(), +s: Fl.State, +d: Ss.Call, +c: {Cu.Code.when(ok, Push.code(f, as)) == Some{c2} : MC()},
  +e: {Fl.State.run(k, bs, Wa.St(c2, v, js)) == Fl.Step.next{s} : Fl.Step}, +g: {Ss.Tail.call(s) == Some{d} : Maybe<&2, Ss.Call>}) -> Asks(zs, c2, v, js, s, d):
  match ok:
    case True{}:
      +ec = {K.some.inj(Fl.Code, Push.code(f, as), c2, c) : {Push.code(f, as) == c2 : Fl.Code}}
      %ec : Asks(zs, _, v, js, s, d)
      push.code(zs, k, f, as, v, bs, hk, js, s, d, (%Equal.sym(Fl.Code, Push.code(f, as), c2, ec) : {Fl.State.run(k, bs, Wa.St(_, v, js)) == Fl.Step.next{s} : Fl.Step}; e), g)
    case False{}:
      K.none.some(Fl.Code, Asks(zs, c2, v, js, s, d), c2, c)

# LEMMA
def call.of(+zs: M.Bs(), c: Fl.Code) -> Each(zs, c):
  match c:
    case Fl.Code.op{+o, +z}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        on.bind(zs, Nc.Op.holes(o, Fl.Val.length(v), h0), r => Fl.Code.op{o, r}, 1n, z, c2, v, i, bs, hk, js, s, d, F.op.instr(o, v), +r => +v2 => +fs => {==}, q, e, g, call.of(zs, z))
    case Fl.Code.push{+f, +as, +z}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        push.when(zs, Cu.Reads.is_last(Nc.Code.scan(z, Fl.Val.length(v), h0, Nil{})), f, as, v, c2, i, bs, hk, js, s, d, q, e, g)
    case Fl.Code.open{+a, +z}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        on.bind(zs, Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), r => Fl.Code.open{a, r}, 2n, z, c2, v, i, bs, hk, js, s, d, F.open.instr(a, v), +r => +v2 => +fs => {==}, q, e, g, call.of(zs, z))
    case Fl.Code.split{+y, +a, +z}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        on.bind(zs, Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), r => Fl.Code.split{y, a, r}, 2n, z, c2, v, i, bs, hk, js, s, d, F.split.instr(y, a, v), +r => +v2 => +fs => {==}, q, e, g, call.of(zs, z))
    case Fl.Code.unpair{+a, +z}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        on.bind(zs, Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), r => Fl.Code.unpair{a, r}, 3n, z, c2, v, i, bs, hk, js, s, d, F.unpair.instr(a, v), +r => +v2 => +fs => {==}, q, e, g, call.of(zs, z))
    case Fl.Code.pair{+y, +a, +z}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        on.bind(zs, Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), r => Fl.Code.pair{y, a, r}, 2n, z, c2, v, i, bs, hk, js, s, d, F.pair.instr(y, a, v), +r => +v2 => +fs => {==}, q, e, g, call.of(zs, z))
    case Fl.Code.data{+a, +z}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        on.bind(zs, Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), r => Fl.Code.data{a, r}, 0n, z, c2, v, i, bs, hk, js, s, d, F.data.instr(a, v), +r => +v2 => +fs => {==}, q, e, g, call.of(zs, z))
    case Fl.Code.rfl{+a, +z}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        on.bind(zs, Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), r => Fl.Code.rfl{a, r}, 0n, z, c2, v, i, bs, hk, js, s, d, F.rfl.instr(a, v), +r => +v2 => +fs => {==}, q, e, g, call.of(zs, z))
    case Fl.Code.norm{+a, +z}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        on.bind(zs, Nc.Holes.when(Nc.Atom.is_there(a, h0), h0), r => Fl.Code.norm{a, r}, 1n, z, c2, v, i, bs, hk, js, s, d, F.norm.instr(a, v), +r => +v2 => +fs => {==}, q, e, g, call.of(zs, z))
    case Fl.Code.mat{_, _, _, _}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        K.none.some(Fl.Code, Asks(zs, c2, v, js, s, d), c2, q)
    case Fl.Code.arm{_, _, _, _, _, _}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        K.none.some(Fl.Code, Asks(zs, c2, v, js, s, d), c2, q)
    case Fl.Code.more{_, _, _}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        K.none.some(Fl.Code, Asks(zs, c2, v, js, s, d), c2, q)
    case Fl.Code.num{_, _, _, _}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        K.none.some(Fl.Code, Asks(zs, c2, v, js, s, d), c2, q)
    case Fl.Code.test{_, _, _, _, _}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        K.none.some(Fl.Code, Asks(zs, c2, v, js, s, d), c2, q)
    case Fl.Code.len{_, _, _}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        K.none.some(Fl.Code, Asks(zs, c2, v, js, s, d), c2, q)
    case Fl.Code.at{_, _, _, _, _}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        K.none.some(Fl.Code, Asks(zs, c2, v, js, s, d), c2, q)
    case Fl.Code.put{_, _, _, _, _, _}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        K.none.some(Fl.Code, Asks(zs, c2, v, js, s, d), c2, q)
    case Fl.Code.ret{_}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        K.none.some(Fl.Code, Asks(zs, c2, v, js, s, d), c2, q)
    case Fl.Code.eval{_}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        K.none.some(Fl.Code, Asks(zs, c2, v, js, s, d), c2, q)
    case Fl.Code.app{_, _, _}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        K.none.some(Fl.Code, Asks(zs, c2, v, js, s, d), c2, q)
    case Fl.Code.apply{_, _, _}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        K.none.some(Fl.Code, Asks(zs, c2, v, js, s, d), c2, q)
    case Fl.Code.jump{_, _}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        K.none.some(Fl.Code, Asks(zs, c2, v, js, s, d), c2, q)
    case Fl.Code.min{_, _}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        K.none.some(Fl.Code, Asks(zs, c2, v, js, s, d), c2, q)
    case Fl.Code.stuck{}:
      +i => +h0 => +v => +c2 => +q => +bs => +hk => +js => +s => +d => +e => +g =>
        K.none.some(Fl.Code, Asks(zs, c2, v, js, s, d), c2, q)

def each.at(+zs: M.Bs(), +c: Fl.Code, +i: Nat, +h0: Nc.Holes(), +v: Fl.Val, +c2: Fl.Code, +q: {Cu.Code.cut(c, Fl.Val.length(v), h0, Cu.End.value{}) == Some{c2} : MC()}, +bs: M.Bs(), +hk: Vm.Has.hook(bs), +js: M.Fs(), +s: Fl.State, +d: Ss.Call,
  +e: {Fl.State.run(i, bs, Wa.St(c2, v, js)) == Fl.Step.next{s} : Fl.Step}, +g: {Ss.Tail.call(s) == Some{d} : Maybe<&2, Ss.Call>}, h: Each(zs, c)) -> Asks(zs, c2, v, js, s, d):
  h(i, h0, v, c2, q, bs, hk, js, s, d, e, g)

# With the source program
# -----------------------

# Follows of hook_source.bend; but the cut gets stuck with any blocks zs, so also with some that have no hook
def Follow(+bs: M.Bs(), +cs: M.Bs(), +c2: Fl.Code, +u: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +y: Fl.Val, +js: M.Fs(), +ks: M.Fs()) -> Type:
  Either<(@+zs: M.Bs() -> Hs.Stays(bs, zs, c2, u, vs, x, js, ks)), Hs.Answered(bs, cs, c2, u, vs, x, y, js, ks)>

def by.place(+q: Fs.Prog, +w: Tg.Bytes(), +i: Tg.Bytes(), +rs: Tf.Bs(), r: Hs.Runs(q, i, rs), +path: Pa.Path, +k: Nat, +u: Nt.Fn, +vs: Fl.Val, +g3: Nt.Fn, +us: Fl.Val, +hs: Nc.Holes(), +o: Pa.Offer, +x: Fl.Val, +y: Fl.Val,
  +pl: {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{u, vs}, [0n]}} : Maybe<&2, Pa.Place>}, h: St.Place.has(Fs.Prog.blocks(q), Pa.Place{Fl.Frame{u, vs}, [0n]}, k, Pa.Offer{g3, us, hs}), l: Ro.Offer.is_like(o, Pa.Offer{g3, us, hs}), g: Ro.Offer.gives(Ro.Run{q, w, i, rs}, o, y),
  +cs: M.Bs(), +hk: Vm.Has.hook(cs), +g2: Nt.Fn, +n: Nat, +c: Fl.Code, +c2: Fl.Code, z: H.Cutting(Fs.Prog.blocks(q), u, g2, n, c, c2, Cu.End.value{}), v: A.T(St.Block.is_cut(Fl.Block.find(Fs.Prog.blocks(q), u), 1n+Fl.Val.length(vs), hs)), +js: M.Fs(), +ks: M.Fs(), right: Vm.Right(Fs.Prog.blocks(q), Fl.Step.ret(Fs.Prog.blocks(q), x, Con{Fl.Frame{u, vs}, ks}))) ->
  Follow(Fs.Prog.blocks(q), cs, c2, u, vs, x, y, js, ks):
  match h:
    case Inl{+of}:
      Inr{Hs.by.offer(q, w, i, rs, r, path, k, u, vs, Pa.Offer{g3, us, hs}, o, x, y, Hs.found.of(Pa.Place.beside(k, Fs.Prog.blocks(q), Pa.Place{Fl.Frame{u, vs}, [0n]}), Pa.Offer.make(k, Fs.Prog.blocks(q), Pa.Place{Fl.Frame{u, vs}, [0n]}), Pa.Offer{g3, us, hs}, Pa.Place.beside(k, Fs.Prog.blocks(q), Pa.Place{Fl.Frame{u, vs}, [0n]}), {==}, of),
        pl, of, l, g, cs, hk, g2, n, c, c2, z, js, ks, right)}
    case Inr{((_, +e), (_, +s))}:
      Inl{+zs => Hs.stays(k, Fs.Prog.blocks(q), zs, u, g2, n, c, c2, hs, vs, x, js, ks, e, z, v, s, right)}

# LEMMA: the_answer_follows of hook_source.bend
def answer.follows(+q: Fs.Prog, +w: Tg.Bytes(), +i: Tg.Bytes(), +rs: Tf.Bs(), +cuts: List<&2, Cu.Cut>, +u: Nt.Fn, +vs: Fl.Val, +g1: Nt.Fn, +path: Pa.Path, +k: Nat, real: Pa.Offer, +o: Pa.Offer, +tk: Th.Now, +x: Fl.Val, +y: Fl.Val,
  h: St.Held.fine(cuts, Ro.Run{q, w, i, rs}, Fl.Frame{u, vs}, St.Held{g1, path, k, real, Th.Mine{o, tk}}), g: Ro.Offer.gives(Ro.Run{q, w, i, rs}, o, y),
  +cs: M.Bs(), +hk: Vm.Has.hook(cs), +g2: Nt.Fn, +n: Nat, +c: Fl.Code, +c2: Fl.Code, z: H.Cutting(Fs.Prog.blocks(q), u, g2, n, c, c2, Cu.End.value{}), +js: M.Fs(), +ks: M.Fs(),
  +p: St.Place, at: Hs.Here(q, w, i, rs, p, Fl.Step.ret(Fs.Prog.blocks(q), x, Con{Fl.Frame{u, vs}, ks}))) -> Follow(Fs.Prog.blocks(q), cs, c2, u, vs, x, y, js, ks):
  match real:
    case Pa.Offer{+g3, +us, +hs}:
      (_, (+pl, (e, (l, v)))) = h
      (r, (safe, a)) = at
      by.place(q, w, i, rs, r, path, k, u, vs, g3, us, hs, o, x, y, pl, e, Hs.offer.like(o, Pa.Offer{g3, us, hs}, l), g, cs, hk, g2, n, c, c2, z, v, js, ks, Hs.right.of(Ro.Run{q, w, i, rs}, p, Fl.Step.ret(Fs.Prog.blocks(q), x, Con{Fl.Frame{u, vs}, ks}), a, safe))

def is.stuck(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.stuck{}:
      True{}
    case _:
      False{}

def stuck.wrong(-G: Type, +n: Nat, +k: Nat, +cs: M.Bs(), +t: Fl.Step, +a: {Fl.State.run(n, cs, t) == Fl.Step.stuck{} : Fl.Step}, +b: {Fl.State.run(k, cs, t) == Fl.Step.wrong{} : Fl.Step}) -> G:
  K.ft(G, Equal.cong(Fl.Step, Bool, x => is.stuck(x), Fl.Step.stuck{}, Fl.Step.wrong{}, Equal.trans(Fl.Step, Fl.Step.stuck{}, Fl.State.run(n, cs, t), Fl.Step.wrong{}, Equal.sym(Fl.Step, Fl.State.run(n, cs, t), Fl.Step.stuck{}, a),
    Equal.trans(Fl.Step, Fl.State.run(n, cs, t), Fl.State.run(k, cs, t), Fl.Step.wrong{}, Rf.run.same(n, k, cs, t, (%Equal.sym(Fl.Step, Fl.State.run(n, cs, t), Fl.Step.stuck{}, a) : {Rf.is_next(_) == False{} : Bool}; {==}),
      (%Equal.sym(Fl.Step, Fl.State.run(k, cs, t), Fl.Step.wrong{}, b) : {Rf.is_next(_) == False{} : Bool}; {==})), b))))

def then(+i: Nat, +m: Nat, +cs: M.Bs(), +t: Fl.Step, +u: Fl.Step, +w: Fl.Step, +a: {Fl.State.run(i, cs, t) == u : Fl.Step}, b: {Fl.State.run(m, cs, u) == w : Fl.Step}) -> {Fl.State.run(Nat.add(i, m), cs, t) == w : Fl.Step}:
  Equal.trans(Fl.Step, Fl.State.run(Nat.add(i, m), cs, t), Fl.State.run(m, cs, Fl.State.run(i, cs, t)), w, Rf.run.add(i, m, cs, t), (%Equal.sym(Fl.Step, Fl.State.run(i, cs, t), u, a) : {Fl.State.run(m, cs, _) == w : Fl.Step}; b))

def not.wrong.stays(+bs: M.Bs(), +cs: M.Bs(), +c2: Fl.Code, +u: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +js: M.Fs(), +ks: M.Fs(), h: Hs.Stays(bs, cs, c2, u, vs, x, js, ks), +n: Nat, +e: {Fl.State.run(n, cs, Wa.St(c2, Fl.Val.con{x, vs}, js)) == Fl.Step.wrong{} : Fl.Step}) -> Empty:
  ((+k, +a), _) = h
  stuck.wrong(Empty, k, n, cs, Wa.St(c2, Fl.Val.con{x, vs}, js), a, e)

# LEMMA: the cut is never wrong
def not.wrong(+bs: M.Bs(), +cs: M.Bs(), +c2: Fl.Code, +u: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +y: Fl.Val, +js: M.Fs(), +ks: M.Fs(), f: Follow(bs, cs, c2, u, vs, x, y, js, ks), +n: Nat, +e: {Fl.State.run(n, cs, Wa.St(c2, Fl.Val.con{x, vs}, js)) == Fl.Step.wrong{} : Fl.Step}) -> Empty:
  match f:
    case Inl{stays}:
      not.wrong.stays(bs, cs, c2, u, vs, x, js, ks, stays(cs), n, e)
    case Inr{Tuple{+g, Tuple{Tuple{+k, +a}, _}}}:
      +t = {Wa.St(c2, Fl.Val.con{x, vs}, js) : Fl.Step}
      stuck.wrong(Empty, Nat.add(k, 1n), n, cs, t, then(k, 1n, cs, t, Vm.Asks(Con{g, js}), Fl.Step.stuck{}, a, {==}), e)

# The frame that the hook has
# ---------------------------

def Top(s: Fl.Step, +d: Fl.Frame) -> Fl.Frame:
  match s:
    case Fl.Step.next{Fl.State{_, _, Con{g, _}}}:
      g
    case _:
      d

def later.asks(m: Nat, +cs: M.Bs(), +js: M.Fs(), +g: Fl.Frame, +h: Fl.Frame, +e: {Fl.State.run(m, cs, Vm.Asks(Con{g, js})) == Vm.Asks(Con{h, js}) : Fl.Step}) -> {g == h : Fl.Frame}:
  match m:
    case 0n:
      Equal.cong(Fl.Step, Fl.Frame, x => Top(x, g), Vm.Asks(Con{g, js}), Vm.Asks(Con{h, js}), e)
    case 1n+(+k):
      ended({g == h : Fl.Frame}, k, cs, Fl.Step.stuck{}, Fl.State{Fl.Code.stuck{}, Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}, Con{h, js}}, {==}, e)

def asks.after(+a: Nat, +b: Nat, +cs: M.Bs(), +t: Fl.Step, +js: M.Fs(), +g: Fl.Frame, +h: Fl.Frame, +le: Gc.Le(a, b), +x: {Fl.State.run(a, cs, t) == Vm.Asks(Con{g, js}) : Fl.Step}, +y: {Fl.State.run(b, cs, t) == Vm.Asks(Con{h, js}) : Fl.Step}) -> {g == h : Fl.Frame}:
  +m = Nat.sub(b, a)
  later.asks(m, cs, js, g, h, (%x : {Fl.State.run(m, cs, _) == Vm.Asks(Con{h, js}) : Fl.Step}; (%Rf.run.add(a, m, cs, t) : {_ == Vm.Asks(Con{h, js}) : Fl.Step};
    (%Equal.sym(Nat, Nat.add(a, m), b, K.le.sub(a, b, le)) : {Fl.State.run(_, cs, t) == Vm.Asks(Con{h, js}) : Fl.Step}; y))))

def asks.same(+a: Nat, +b: Nat, +cs: M.Bs(), +t: Fl.Step, +js: M.Fs(), +g: Fl.Frame, +h: Fl.Frame, +x: {Fl.State.run(a, cs, t) == Vm.Asks(Con{g, js}) : Fl.Step}, +y: {Fl.State.run(b, cs, t) == Vm.Asks(Con{h, js}) : Fl.Step}, o: Gc.Alt(Gc.Le(a, b), Gc.Le(1n+b, a))) -> {g == h : Fl.Frame}:
  match o:
    case Inl{+le}:
      asks.after(a, b, cs, t, js, g, h, le, x, y)
    case Inr{+lt}:
      Equal.sym(Fl.Frame, h, g, asks.after(b, a, cs, t, js, h, g, K.le.trans(b, 1n+b, a, K.le.succ(b, b, K.le.refl(b)), lt), y, x))

# The next call
# -------------

# the call d is the hook on the frame g, to which the source program gives w after 1 + m steps; and w is like y
def Comes(+bs: M.Bs(), +u: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +y: Fl.Val, +js: M.Fs(), +ks: M.Fs(), +d: Ss.Call) -> Data:
  Hp.Ex(Fl.Frame, g => Gc.And({d == Hook.call(Con{g, js}) : Ss.Call}, Hp.Ex(Fl.Val, w => Gc.And(St.Level.same(y, w), Hp.Ex(Nat, m => {Fl.State.run(1n+m, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks})) == Fl.Step.ret(bs, w, Con{g, ks}) : Fl.Step})))))

def comes.answered(+bs: M.Bs(), +cs: M.Bs(), +hk: Vm.Has.hook(cs), +c2: Fl.Code, +u: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +y: Fl.Val, +js: M.Fs(), +ks: M.Fs(), +d: Ss.Call, +i: Nat, +s: Fl.State, +w0: Fl.Val, +g0: Fl.Frame, +es: {s == Ask(w0, Con{g0, js}) : Fl.State}, +ed: {d == Hook.call(Con{g0, js}) : Ss.Call},
  +e: {Fl.State.run(i, cs, Wa.St(c2, Fl.Val.con{x, vs}, js)) == Fl.Step.next{s} : Fl.Step}, h: Hs.Answered(bs, cs, c2, u, vs, x, y, js, ks)) -> Comes(bs, u, vs, x, y, js, ks, d):
  (+g, (+goes, +more)) = h
  (+n, +a) = goes
  +t = {Wa.St(c2, Fl.Val.con{x, vs}, js) : Fl.Step}
  +b = {then(i, 1n, cs, t, Fl.Step.next{s}, Vm.Asks(Con{g0, js}), e, (%Equal.sym(Fl.State, s, Ask(w0, Con{g0, js}), es) : {Fl.State.step(cs, _) == Vm.Asks(Con{g0, js}) : Fl.Step}; Vm.stop.asks(cs, hk, w0, g0, js))) : {Fl.State.run(Nat.add(i, 1n), cs, t) == Vm.Asks(Con{g0, js}) : Fl.Step}}
  +eg = {asks.same(Nat.add(i, 1n), n, cs, t, js, g0, g, b, a, Me.le.or(Nat.add(i, 1n), n)) : {g0 == g : Fl.Frame}}
  (g, ((%eg : {d == Hook.call(Con{_, js}) : Ss.Call}; ed), more))

# with no blocks at all the hook is wrong, and not stuck
def no.hook(-G: Type, +bs: M.Bs(), +c2: Fl.Code, +u: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +js: M.Fs(), +ks: M.Fs(), h: Hs.Stays(bs, Nil{}, c2, u, vs, x, js, ks), +w0: Fl.Val, +g0: Fl.Frame, +j: Nat, +go: {Fl.State.run(j, Nil{}, Wa.St(c2, Fl.Val.con{x, vs}, js)) == Fl.Step.next{Ask(w0, Con{g0, js})} : Fl.Step}) -> G:
  ((+k, +a), _) = h
  stuck.wrong(G, k, Nat.add(j, 1n), Nil{}, Wa.St(c2, Fl.Val.con{x, vs}, js), a, then(j, 1n, Nil{}, Wa.St(c2, Fl.Val.con{x, vs}, js), Fl.Step.next{Ask(w0, Con{g0, js})}, Fl.Step.wrong{}, go, {==}))

def comes.of(+bs: M.Bs(), +cs: M.Bs(), +hk: Vm.Has.hook(cs), +c2: Fl.Code, +u: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +y: Fl.Val, +js: M.Fs(), +ks: M.Fs(), +d: Ss.Call, +i: Nat, +s: Fl.State, +e: {Fl.State.run(i, cs, Wa.St(c2, Fl.Val.con{x, vs}, js)) == Fl.Step.next{s} : Fl.Step},
  f: Follow(bs, cs, c2, u, vs, x, y, js, ks), +w0: Fl.Val, +g0: Fl.Frame, +j: Nat, +es: {s == Ask(w0, Con{g0, js}) : Fl.State}, +ed: {d == Hook.call(Con{g0, js}) : Ss.Call}, +go: {Fl.State.run(j, Nil{}, Wa.St(c2, Fl.Val.con{x, vs}, js)) == Fl.Step.next{Ask(w0, Con{g0, js})} : Fl.Step}) -> Comes(bs, u, vs, x, y, js, ks, d):
  match f:
    case Inl{stays}:
      no.hook(Comes(bs, u, vs, x, y, js, ks, d), bs, c2, u, vs, x, js, ks, stays(Nil{}), w0, g0, j, go)
    case Inr{h}:
      comes.answered(bs, cs, hk, c2, u, vs, x, y, js, ks, d, i, s, w0, g0, es, ed, e, h)

def comes.with(+bs: M.Bs(), +cs: M.Bs(), +hk: Vm.Has.hook(cs), +c2: Fl.Code, +u: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +y: Fl.Val, +js: M.Fs(), +ks: M.Fs(), +d: Ss.Call, +i: Nat, +s: Fl.State, +e: {Fl.State.run(i, cs, Wa.St(c2, Fl.Val.con{x, vs}, js)) == Fl.Step.next{s} : Fl.Step},
  f: Follow(bs, cs, c2, u, vs, x, y, js, ks), h: Asks(Nil{}, c2, Fl.Val.con{x, vs}, js, s, d)) -> Comes(bs, u, vs, x, y, js, ks, d):
  (+g, h1) = h
  (+w, h2) = h1
  (+j, h3) = h2
  (+es, h4) = h3
  (+ed, +go) = h4
  comes.of(bs, cs, hk, c2, u, vs, x, y, js, ks, d, i, s, e, f, w, g, j, es, ed, go)

# LEMMA
def comes(+bs: M.Bs(), +cs: M.Bs(), +hk: Vm.Has.hook(cs), +c: Fl.Code, +h0: Nc.Holes(), +c2: Fl.Code, +u: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +y: Fl.Val, +js: M.Fs(), +ks: M.Fs(), +q: {Cu.Code.cut(c, 1n+Fl.Val.length(vs), h0, Cu.End.value{}) == Some{c2} : MC()}, f: Follow(bs, cs, c2, u, vs, x, y, js, ks),
  +i: Nat, +s: Fl.State, +d: Ss.Call, +e: {Fl.State.run(i, cs, Wa.St(c2, Fl.Val.con{x, vs}, js)) == Fl.Step.next{s} : Fl.Step}, +g: {Ss.Tail.call(s) == Some{d} : Maybe<&2, Ss.Call>}) -> Comes(bs, u, vs, x, y, js, ks, d):
  comes.with(bs, cs, hk, c2, u, vs, x, y, js, ks, d, i, s, e, f, each.at(Nil{}, c, i, h0, Fl.Val.con{x, vs}, c2, q, cs, hk, js, s, d, e, g, call.of(Nil{}, c)))
