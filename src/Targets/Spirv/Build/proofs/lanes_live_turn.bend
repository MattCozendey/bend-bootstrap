# Each turn of a compiled program is Live
# =======================================
#
# Live of lanes_live.bend is the premise of the lanes: no run of the turn is wrong, and each frame that waits where a block ends goes on with some value. ../../../shared/roles/proofs/frames_alive.bend
# proves it for a frame in any state of the run (Alive). Here: the call that ends a block has the frames of its state, so Alive gives Live. FACT turn.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/target.bend as Tg
import ../../../shared/roles/proofs/frames_alive.bend as Fa
import ../../../shared/roles/proofs/state.bend as Sa
import ../../../shared/roles/proofs/turns_known.bend as Tk
import ../../../Wasm/tuning.bend as Tune
import ../../tuning.bend as Tus
import ./lanes_live.bend as V
import ./lanes_state.bend as T

def MC() -> Data:
  Maybe<&2, Ss.Call>

# The frames of a tail call
# -------------------------

def Has(+d: Ss.Call, +fs: P.Fs()) -> Data:
  {fs == T.Call.frames(d) : P.Fs()}

def some.has(+c: Ss.Call, +d: Ss.Call, +fs: P.Fs(), h: Has(c, fs), q: {Some{c} == Some{d} : MC()}) -> Has(d, fs):
  %K.some.inj(Ss.Call, c, d, q) : Has(_, fs)
  h

def none.has(+d: Ss.Call, +fs: P.Fs(), q: {None{} == Some{d} : MC()}) -> Has(d, fs):
  K.none.some(Ss.Call, Has(d, fs), d, q)

def give(+v: Fl.Val, fs: P.Fs()) -> Has(Ss.Give.call(v, fs), fs):
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{_, _}, _}:
      {==}

def eval(b: Bool, v: Fl.Val, +fs: P.Fs()) -> Has(Ss.Eval.call(b, v, fs), fs):
  match b v:
    case True{} +v0:
      give(v0, fs)
    case False{} Fl.Val.lab{_}:
      {==}
    case False{} Fl.Val.rfl{}:
      {==}
    case False{} Fl.Val.opq{}:
      {==}
    case False{} Fl.Val.tup{_, _, _}:
      {==}
    case False{} Fl.Val.ctor{_, _}:
      {==}
    case False{} Fl.Val.nat{_}:
      {==}
    case False{} Fl.Val.u32{_}:
      {==}
    case False{} Fl.Val.word{_, _}:
      {==}
    case False{} Fl.Val.odd{_}:
      {==}
    case False{} Fl.Val.nil{}:
      {==}
    case False{} Fl.Val.con{_, _}:
      {==}
    case False{} Fl.Val.exp{_, _}:
      {==}
    case False{} Fl.Val.fun{_, _}:
      {==}

def val.map(m: Maybe<&2, Fl.Val>, +d: Ss.Call, +fs: P.Fs(), k: Fl.Val -> Ss.Call, h: @+v: Fl.Val -> Has(k(v), fs), q: {Maybe.map(&2, Fl.Val, Ss.Call, k, m) == Some{d} : MC()}) -> Has(d, fs):
  match m:
    case Some{+v}:
      %K.some.inj(Ss.Call, k(v), d, q) : Has(_, fs)
      h(v)
    case None{}:
      none.has(d, fs, q)

def val.bind(m: Maybe<&2, Fl.Val>, +d: Ss.Call, +fs: P.Fs(), -k: Fl.Val -> MC(), h: @+v: Fl.Val -> {k(v) == Some{d} : MC()} -> Has(d, fs), q: {Maybe.bind(&2, Fl.Val, Ss.Call, m, k) == Some{d} : MC()}) -> Has(d, fs):
  match m:
    case Some{+v}:
      h(v)(q)
    case None{}:
      none.has(d, fs, q)

def app(f: Fl.Val, +dead: Bool, +x: Fl.Val, +d: Ss.Call, +fs: P.Fs(), q: {Ss.App.call(dead, f, x, fs) == Some{d} : MC()}) -> Has(d, fs):
  match f:
    case Fl.Val.fun{+g, +vs}:
      some.has(Ss.Call.block{g, Fl.Way.fun{dead}, Fl.Val.con{x, vs}, fs}, d, fs, {==}, q)
    case Fl.Val.lab{_}:
      none.has(d, fs, q)
    case Fl.Val.rfl{}:
      none.has(d, fs, q)
    case Fl.Val.opq{}:
      none.has(d, fs, q)
    case Fl.Val.tup{_, _, _}:
      none.has(d, fs, q)
    case Fl.Val.ctor{_, _}:
      none.has(d, fs, q)
    case Fl.Val.nat{_}:
      none.has(d, fs, q)
    case Fl.Val.u32{_}:
      none.has(d, fs, q)
    case Fl.Val.word{_, _}:
      none.has(d, fs, q)
    case Fl.Val.odd{_}:
      none.has(d, fs, q)
    case Fl.Val.nil{}:
      none.has(d, fs, q)
    case Fl.Val.con{_, _}:
      none.has(d, fs, q)
    case Fl.Val.exp{_, _}:
      none.has(d, fs, q)

def min(s: Fl.Step, +d: Ss.Call, +fs: P.Fs(), q: {Ss.Min.call(s, fs) == Some{d} : MC()}) -> Has(d, fs):
  match s:
    case Fl.Step.done{+v}:
      some.has(Ss.Give.call(v, fs), d, fs, give(v, fs), q)
    case Fl.Step.next{_}:
      none.has(d, fs, q)
    case Fl.Step.stuck{}:
      none.has(d, fs, q)
    case Fl.Step.wrong{}:
      none.has(d, fs, q)

# LEMMA
def tail(c: Fl.Code, +e: Fl.Val, +fs: P.Fs(), +d: Ss.Call, q: {Ss.Tail.call(Fl.State{c, e, fs}) == Some{d} : MC()}) -> Has(d, fs):
  match c:
    case Fl.Code.ret{+a}:
      val.map(Fl.Atom.val(e, a), d, fs, v => Ss.Give.call(v, fs), +v => give(v, fs), q)
    case Fl.Code.eval{+a}:
      val.map(Fl.Atom.val(e, a), d, fs, +v => Ss.Eval.call(Fl.Val.is_data(v), v, fs), +v => eval(Fl.Val.is_data(v), v, fs), q)
    case Fl.Code.app{+z, +f, +x}:
      val.bind(Fl.Atom.val(e, f), d, fs, g => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, x), y => Ss.App.call(z, g, y, fs)), +g => q2 => val.bind(Fl.Atom.val(e, x), d, fs, y => Ss.App.call(z, g, y, fs), +y => q3 => app(g, z, y, d, fs, q3), q2), q)
    case Fl.Code.apply{+t, +f, +p}:
      val.bind(Fl.Atom.val(e, f), d, fs, g => Maybe.map(&2, Fl.Val, Ss.Call, xs => Ss.Call.apply{t, g, xs, fs}, Fl.Atom.val(e, p)), +g => q2 => val.map(Fl.Atom.val(e, p), d, fs, xs => Ss.Call.apply{t, g, xs, fs}, +xs => {==}, q2), q)
    case Fl.Code.jump{+f, +as}:
      val.map(Fl.Atom.vals(e, as), d, fs, vs => Ss.Call.block{f, Fl.Way.run{}, vs, fs}, +vs => {==}, q)
    case Fl.Code.min{+a, +b}:
      val.bind(Fl.Atom.val(e, a), d, fs, x => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, b), z => Ss.Min.call(Fl.Step.min(x, z, Nil{}, Nil{}), fs)), +x => q2 => val.bind(Fl.Atom.val(e, b), d, fs, z => Ss.Min.call(Fl.Step.min(x, z, Nil{}, Nil{}), fs), +z => q3 => min(Fl.Step.min(x, z, Nil{}, Nil{}), d, fs, q3), q2), q)
    case Fl.Code.op{_, _}:
      none.has(d, fs, q)
    case Fl.Code.push{_, _, _}:
      none.has(d, fs, q)
    case Fl.Code.open{_, _}:
      none.has(d, fs, q)
    case Fl.Code.split{_, _, _}:
      none.has(d, fs, q)
    case Fl.Code.unpair{_, _}:
      none.has(d, fs, q)
    case Fl.Code.pair{_, _, _}:
      none.has(d, fs, q)
    case Fl.Code.data{_, _}:
      none.has(d, fs, q)
    case Fl.Code.rfl{_, _}:
      none.has(d, fs, q)
    case Fl.Code.mat{_, _, _, _}:
      none.has(d, fs, q)
    case Fl.Code.norm{_, _}:
      none.has(d, fs, q)
    case Fl.Code.arm{_, _, _, _, _, _}:
      none.has(d, fs, q)
    case Fl.Code.more{_, _, _}:
      none.has(d, fs, q)
    case Fl.Code.num{_, _, _, _}:
      none.has(d, fs, q)
    case Fl.Code.test{_, _, _, _, _}:
      none.has(d, fs, q)
    case Fl.Code.len{_, _, _}:
      none.has(d, fs, q)
    case Fl.Code.at{_, _, _, _, _}:
      none.has(d, fs, q)
    case Fl.Code.put{_, _, _, _, _, _}:
      none.has(d, fs, q)
    case Fl.Code.stuck{}:
      none.has(d, fs, q)

# Alive gives Live
# ----------------

def sits(+bs: T.Blocks(), +t: Fl.Step, +n: Nat, u: Fl.State, +d: Ss.Call, +js: P.Fs(), +f: Fl.Frame, +gs: P.Fs(), h: V.Stops(bs, t, n, u, d, js, f, gs)) -> Fa.Sits(bs, t, f, gs):
  match u:
    case Fl.State{+c, +e, +fs}:
      (q, (w, z)) = h
      (n, (Fl.State{c, e, fs}, (js, (q, Equal.trans(P.Fs(), fs, T.Call.frames(d), P.On(js, Con{f, gs}), tail(c, e, fs, d, w), z)))))

def Goes(+m: Nat, +bs: T.Blocks()) -> Type:
  @+s: Fl.Step -> Fa.Alive(m, bs, s) -> V.Live(m, bs, s)

def goes.some(+m: Nat, +bs: T.Blocks(), +f: Fl.Frame, +gs: P.Fs(), h: Sigma<Fl.Val, y => Fa.Alive(m, bs, Fl.Step.ret(bs, y, Con{f, gs}))>, ih: Goes(m, bs)) -> Sigma<Fl.Val, y => V.Live(m, bs, Fl.Step.ret(bs, y, Con{f, gs}))>:
  (+y, a) = h
  (y, ih(Fl.Step.ret(bs, y, Con{f, gs}))(a))

def tells(a: V.Ask, +m: Nat, +bs: T.Blocks(), +s: Fl.Step, h: Fa.Alive(1n+m, bs, s), ih: Goes(m, bs)) -> V.Tells(bs, s, a, +f => +gs => Sigma<Fl.Val, y => V.Live(m, bs, Fl.Step.ret(bs, y, Con{f, gs}))>):
  match a:
    case V.Ask.wrong{+n}:
      q => Fa.alive.safe(1n+m, bs, s, h)(n)(q)
    case V.Ask.waits{+n, +u, +d, +js, +f, +gs}:
      (_, g) = h
      w => goes.some(m, bs, f, gs, g(f)(gs)(sits(bs, s, n, u, d, js, f, gs, w)), ih)

# LEMMA
def live(k: Nat, +bs: T.Blocks(), +s: Fl.Step, h: Fa.Alive(k, bs, s)) -> V.Live(k, bs, s):
  match k:
    case 0n:
      h
    case 1n+(+m):
      +a => tells(a, m, bs, s, h, +t => g => live(m, bs, t, g))

# FACT: the turn t of a session of the program of a book, with the inputs rs after i
def turn(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~limits, n, ds, hs), +i: Tg.Bytes(), +rs: Tk.Bs(), +t: Nat, +m: Nat, +us: Tk.Bs(), +asked: Tk.Bs(), +k: Maybe<&2, Fl.Val>, +j: Tg.Bytes(),
  +at: Sa.Turns.at(t, m, Fs.Prog.blocks(Pr.Book.prog(~limits, n, ds, hs)), None{}, i, rs, us, asked, k, j), +d: Nat) -> V.Live(d, Fs.Prog.blocks(Pr.Book.prog(~limits, n, ds, hs)), Fl.Step.next{Fs.Turn.start(k, j)}):
  live(d, Fs.Prog.blocks(Pr.Book.prog(~limits, n, ds, hs)), Fl.Step.next{Fs.Turn.start(k, j)}, Fa.turn(~limits, n, ds, hs, ok, i, rs, t, m, us, asked, k, j, at, d))

# with the limits of the targets, so that the solver sees them
def wasm.turn(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +i: Tg.Bytes(), +rs: Tk.Bs(), +t: Nat, +m: Nat, +us: Tk.Bs(), +asked: Tk.Bs(), +k: Maybe<&2, Fl.Val>, +j: Tg.Bytes(),
  +at: Sa.Turns.at(t, m, Fs.Prog.blocks(Pr.Book.prog(~Tune.limits(), n, ds, hs)), None{}, i, rs, us, asked, k, j), +d: Nat) -> V.Live(d, Fs.Prog.blocks(Pr.Book.prog(~Tune.limits(), n, ds, hs)), Fl.Step.next{Fs.Turn.start(k, j)}):
  turn(~Tune.limits(), n, ds, hs, ok, i, rs, t, m, us, asked, k, j, at, d)

def spirv.turn(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tus.limits(), n, ds, hs), +i: Tg.Bytes(), +rs: Tk.Bs(), +t: Nat, +m: Nat, +us: Tk.Bs(), +asked: Tk.Bs(), +k: Maybe<&2, Fl.Val>, +j: Tg.Bytes(),
  +at: Sa.Turns.at(t, m, Fs.Prog.blocks(Pr.Book.prog(~Tus.limits(), n, ds, hs)), None{}, i, rs, us, asked, k, j), +d: Nat) -> V.Live(d, Fs.Prog.blocks(Pr.Book.prog(~Tus.limits(), n, ds, hs)), Fl.Step.next{Fs.Turn.start(k, j)}):
  turn(~Tus.limits(), n, ds, hs, ok, i, rs, t, m, us, asked, k, j, at, d)
