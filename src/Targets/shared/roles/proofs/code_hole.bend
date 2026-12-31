# roles: a code with a hole, which has fewer steps
# ================================================
#
# A lemma on a run asks for enough steps for each function that the code calls. With fewer steps the run comes short in one of these
# calls, or the code comes to its hole with the same words and in the same state (LEMMA walk). What comes in the hole is free: so what
# is known of the state with a short code there holds for the real one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_steps.bend as Sg
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Lo
import ./collect_mid.bend as Cm

def Ws() -> Data:
  List<&2, Nt.Wd>

def Fs() -> Data:
  List<&2, Nt.Fun>

# none: the code gives a word v and stops when the local j is none
type Cx is Data:
  Cx.hole{}
  Cx.none{j: Nat, d: Cx}
  Cx.store{a: Nt.Exp, i: Nat, e: Nt.Exp, d: Cx}
  Cx.set{i: Nat, e: Nt.Exp, d: Cx}
  Cx.call{u: Nat, es: List<&2, Nt.Exp>, d: Cx}

def fill(x: Cx, +v: Nt.Wd, +c: Nt.Ins) -> Nt.Ins:
  match x:
    case Cx.hole{}:
      c
    case Cx.none{j, d}:
      Rt.If1(Nt.Test.none{}, Rt.L(j), Rt.Ret(v), fill(d, v, c))
    case Cx.store{a, i, e, d}:
      Nt.Ins.store{a, i, e, fill(d, v, c)}
    case Cx.set{i, e, d}:
      Nt.Ins.set{i, e, fill(d, v, c)}
    case Cx.call{u, es, d}:
      Nt.Ins.call{u, es, fill(d, v, c)}

# how many locals it adds
def depth(x: Cx) -> Nat:
  match x:
    case Cx.hole{}:
      0n
    case Cx.none{_, d}:
      depth(d)
    case Cx.store{_, _, _, d}:
      depth(d)
    case Cx.set{_, _, d}:
      depth(d)
    case Cx.call{_, _, d}:
      1n+depth(d)

# The run r of 1 + q steps comes short, where big steps are enough. Or it gave v. Or the code c in the hole goes on, in the state t, where the
# local j has the word w: its locals are ls and k more
def Way(+q: Nat, +big: Nat, +v: Nt.Wd, +c: Nt.Ins, +j: Nat, +w: Nt.Wd, +t: Nt.State, +fs: Fs(), +ls: Ws(), +k: Nat, +r: Nt.Res) -> Data:
  Sp.Alt(Sp.And({r == Nt.Res.more{} : Nt.Res}, Sp.Lt(q, big)), Sp.Alt(Sp.And({w == v : Nt.Wd}, {r == Nt.Res.ret{w, t} : Nt.Res}),
    Hp.Ex(Ws(), ls2 => Sp.And({r == Nt.Ins.run(1n+q, c, ls2, t, fs) : Nt.Res}, Sp.And({Nt.State.exp(t, Rt.L(j), ls2) == Some{w} : Maybe<&2, Nt.Wd>},
      Sp.And({Nv.Wds.length(ls2) == Nat.add(k, Nv.Wds.length(ls)) : Nat}, Hp.Ex(Ws(), xs => {ls2 == Lo.app(ls, xs) : Ws()})))))))

def way.back(+q: Nat, +big: Nat, +v: Nt.Wd, +c: Nt.Ins, +j: Nat, +w: Nt.Wd, +t: Nt.State, +fs: Fs(), +ls: Ws(), +k: Nat, +r: Nt.Res, +r0: Nt.Res, e: {r0 == r : Nt.Res}, h: Way(q, big, v, c, j, w, t, fs, ls, k, r)) -> Way(q, big, v, c, j, w, t, fs, ls, k, r0):
  %Equal.sym(Nt.Res, r0, r, e) : Way(q, big, v, c, j, w, t, fs, ls, k, _)
  h

def app.snoc(ls: Ws(), +w: Nt.Wd, +xs: Ws()) -> {Lo.app(Nt.Wds.snoc(ls, w), xs) == Lo.app(ls, Con{w, xs}) : Ws()}:
  match ls:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      Equal.cong(Ws(), Ws(), l => Con{u, l}, Lo.app(Nt.Wds.snoc(rest, w), xs), Lo.app(rest, Con{w, xs}), app.snoc(rest, w, xs))

# with one local less at the start
def way.snoc(+q: Nat, +big: Nat, +v: Nt.Wd, +c: Nt.Ins, +j: Nat, +w: Nt.Wd, +t: Nt.State, +fs: Fs(), +ls: Ws(), +u: Nt.Wd, +k: Nat, +r: Nt.Res, h: Way(q, big, v, c, j, w, t, fs, Nt.Wds.snoc(ls, u), k, r)) -> Way(q, big, v, c, j, w, t, fs, ls, 1n+k, r):
  match h:
    case Inl{short}:
      Inl{short}
    case Inr{Inl{gave}}:
      Inr{Inl{gave}}
    case Inr{Inr{Tuple{+ls2, Tuple{run, Tuple{at, Tuple{len, Tuple{+xs, e}}}}}}}:
      Inr{Inr{(ls2, (run, (at, (Equal.trans(Nat, Nv.Wds.length(ls2), Nat.add(k, Nv.Wds.length(Nt.Wds.snoc(ls, u))), 1n+Nat.add(k, Nv.Wds.length(ls)), len,
        (%Equal.sym(Nat, Nv.Wds.length(Nt.Wds.snoc(ls, u)), 1n+Nv.Wds.length(ls), Cm.len.snoc(ls, u)) : {Nat.add(k, _) == 1n+Nat.add(k, Nv.Wds.length(ls)) : Nat}; K.add.succ(k, Nv.Wds.length(ls)))),
          (Con{u, xs}, Equal.trans(Ws(), ls2, Lo.app(Nt.Wds.snoc(ls, u), xs), Lo.app(ls, Con{u, xs}), e, app.snoc(ls, u, xs)))))))}}

def app.nil(ls: Ws()) -> {Lo.app(ls, Nil{}) == ls : Ws()}:
  match ls:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      Equal.cong(Ws(), Ws(), l => Con{u, l}, Lo.app(rest, Nil{}), rest, app.nil(rest))

def Res.word(r: Nt.Res, d: Nt.Wd) -> Nt.Wd:
  match r:
    case Nt.Res.ret{w, _}:
      w
    case _:
      d

def Res.state(r: Nt.Res, d: Nt.State) -> Nt.State:
  match r:
    case Nt.Res.ret{_, s}:
      s
    case _:
      d

def ret.word(+w: Nt.Wd, +s: Nt.State, +v: Nt.Wd, +t: Nt.State, e: {Nt.Res.ret{w, s} == Nt.Res.ret{v, t} : Nt.Res}) -> {w == v : Nt.Wd}:
  Equal.cong(Nt.Res, Nt.Wd, r => Res.word(r, w), Nt.Res.ret{w, s}, Nt.Res.ret{v, t}, e)

def ret.state(+w: Nt.Wd, +s: Nt.State, +v: Nt.Wd, +t: Nt.State, e: {Nt.Res.ret{w, s} == Nt.Res.ret{v, t} : Nt.Res}) -> {s == t : Nt.State}:
  Equal.cong(Nt.Res, Nt.State, r => Res.state(r, s), Nt.Res.ret{w, s}, Nt.Res.ret{v, t}, e)

def imm.at(s: Nt.State, +v: Nt.Wd, +ls: Ws()) -> {Nt.State.exp(s, Nt.Exp.imm{v}, ls) == Some{v} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def some.inj(+a: Nt.Wd, +b: Nt.Wd, h: {Some{a} == Some{b} : Maybe<&2, Nt.Wd>}) -> {a == b : Nt.Wd}:
  K.some.inj(Nt.Wd, a, b, h)

# The parts
# ---------

# the hole itself: the short code there gives the local j
def walk.hole(+big: Nat, +q: Nat, +v: Nt.Wd, +c: Nt.Ins, +j: Nat, +w: Nt.Wd, +t: Nt.State, +fs: Fs(), +ls: Ws(), +s: Nt.State, +u: Nt.Wd, +at: {Nt.State.exp(s, Rt.L(j), ls) == Some{u} : Maybe<&2, Nt.Wd>}, +e: {Nt.Res.ret{u, s} == Nt.Res.ret{w, t} : Nt.Res}) ->
  Way(q, big, v, c, j, w, t, fs, ls, 0n, Nt.Ins.run(1n+q, c, ls, s, fs)):
  %ret.state(u, s, w, t, e) : Way(q, big, v, c, j, w, _, fs, ls, 0n, Nt.Ins.run(1n+q, c, ls, s, fs))
  %ret.word(u, s, w, t, e) : Way(q, big, v, c, j, _, s, fs, ls, 0n, Nt.Ins.run(1n+q, c, ls, s, fs))
  Inr{Inr{(ls, ({==}, (at, ({==}, (Nil{}, Equal.sym(Ws(), Lo.app(ls, Nil{}), ls, app.nil(ls)))))))}}

# it gave v
def walk.gave(+big: Nat, +q: Nat, +v: Nt.Wd, +c: Nt.Ins, +j: Nat, +w: Nt.Wd, +t: Nt.State, +fs: Fs(), +ls: Ws(), +k: Nat, +s: Nt.State, +u: Nt.Wd, +at: {Nt.State.exp(s, Nt.Exp.imm{v}, ls) == Some{u} : Maybe<&2, Nt.Wd>}, +e: {Nt.Res.ret{u, s} == Nt.Res.ret{w, t} : Nt.Res}) ->
  Way(q, big, v, c, j, w, t, fs, ls, k, Nt.Ins.run(1n+q, Rt.Ret(v), ls, s, fs)):
  +uv = {some.inj(v, u, Equal.trans(Maybe<&2, Nt.Wd>, Some{v}, Nt.State.exp(s, Nt.Exp.imm{v}, ls), Some{u}, Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(s, Nt.Exp.imm{v}, ls), Some{v}, imm.at(s, v, ls)), at)) : {v == u : Nt.Wd}}
  Inr{Inl{(Equal.trans(Nt.Wd, w, u, v, Equal.sym(Nt.Wd, u, w, ret.word(u, s, w, t, e)), Equal.sym(Nt.Wd, v, u, uv)),
    D.word.to(Nt.State.exp(s, Nt.Exp.imm{v}, ls), u, w => Nt.Res.ret{w, s}, Nt.Res.ret{w, t}, at, e))}}

# a call with fewer steps
def walk.call(+big: Nat, +q: Nat, +v: Nt.Wd, +c: Nt.Ins, +j: Nat, +w: Nt.Wd, +t: Nt.State, +fs: Fs(), +ls: Ws(), +k: Nat, +s: Nt.State, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ws: Ws(), +w1: Nt.Wd, +t1: Nt.State,
  +e: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, l: Sg.Later(q, big, Sp.Fn.run(q, Nt.Fn.rt{u}, ws, s, fs), Nt.Res.ret{w1, t1}), h: Way(q, big, v, c, j, w, t, fs, Nt.Wds.snoc(ls, w1), k, Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w1), t1, fs))) ->
  Way(q, big, v, c, j, w, t, fs, ls, 1n+k, Nt.Ins.run(1n+q, Nt.Ins.call{u, es, d}, ls, s, fs)):
  match l:
    case Inl{+g}:
      way.back(q, big, v, c, j, w, t, fs, ls, 1n+k, Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w1), t1, fs), Nt.Ins.run(1n+q, Nt.Ins.call{u, es, d}, ls, s, fs), Sg.call.step(q, u, es, d, ls, s, fs, ws, w1, t1, e, g),
        way.snoc(q, big, v, c, j, w, t, fs, ls, w1, k, Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w1), t1, fs), h))
    case Inr{Tuple{+g, +lt}}:
      Inl{(Sg.call.more(q, u, es, d, ls, s, fs, ws, e, g), lt)}

# a store, with any number of steps
def store.step(p: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: Ws(), +s: Nt.State, +fs: Fs(), +b: Nat, +w: Nt.Wd, +t: Nt.State, +g1: {Nt.Wd.plus(Nt.State.exp(s, a, ls), i) == Some{b} : Maybe<&2, Nat>}, +g2: {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  +g3: {Nt.State.store(s, b, w) == Some{t} : Maybe<&2, Nt.State>}) -> {Nt.Ins.run(p, Nt.Ins.store{a, i, e, d}, ls, s, fs) == Nt.Ins.run(p, d, ls, t, fs) : Nt.Res}:
  match p:
    case 0n:
      +r = Nt.Ins.run(0n, d, ls, t, fs)
      D.adr.to(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b, b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(0n, d, ls, s2, fs))), r, g1,
        D.word.to(Nt.State.exp(s, e, ls), w, w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(0n, d, ls, s2, fs)), r, g2,
          D.state.to(Nt.State.store(s, b, w), t, s2 => Nt.Ins.run(0n, d, ls, s2, fs), r, g3, {==})))
    case 1n+(+q):
      +r = Nt.Ins.run(1n+q, d, ls, t, fs)
      D.adr.to(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b, b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(1n+q, d, ls, s2, fs))), r, g1,
        D.word.to(Nt.State.exp(s, e, ls), w, w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(1n+q, d, ls, s2, fs)), r, g2,
          D.state.to(Nt.State.store(s, b, w), t, s2 => Nt.Ins.run(1n+q, d, ls, s2, fs), r, g3, {==})))

def set.step(p: Nat, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: Ws(), +s: Nt.State, +fs: Fs(), +w: Nt.Wd, +g: {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(p, Nt.Ins.set{i, e, d}, ls, s, fs) == Nt.Ins.run(p, d, ls, Nt.State.set(s, i, w), fs) : Nt.Res}:
  match p:
    case 0n:
      D.word.to(Nt.State.exp(s, e, ls), w, w => Nt.Ins.run(0n, d, ls, Nt.State.set(s, i, w), fs), Nt.Ins.run(0n, d, ls, Nt.State.set(s, i, w), fs), g, {==})
    case 1n+(+q):
      D.word.to(Nt.State.exp(s, e, ls), w, w => Nt.Ins.run(1n+q, d, ls, Nt.State.set(s, i, w), fs), Nt.Ins.run(1n+q, d, ls, Nt.State.set(s, i, w), fs), g, {==})

# The walk
# --------

# LEMMA: with big steps the code with the short one in its hole gives w in the state t. So with q steps the code with c there goes this way
def walk(x: Cx, +big: Nat, +q: Nat, +v: Nt.Wd, +c: Nt.Ins, +j: Nat, +w: Nt.Wd, +t: Nt.State, +fs: Fs(), +ls: Ws(), +s: Nt.State, h: D.Does(fill(x, v, Nt.Ins.ret{Rt.L(j)}), big, ls, s, fs, Nt.Res.ret{w, t})) ->
  Way(q, big, v, c, j, w, t, fs, ls, depth(x), Nt.Ins.run(1n+q, fill(x, v, c), ls, s, fs)):
  match x h:
    case Cx.hole{} Tuple{+u, Tuple{+at, +e}}:
      walk.hole(big, q, v, c, j, w, t, fs, ls, s, u, at, e)
    case Cx.none{+i, +d} Inl{Tuple{+g, Tuple{+u, Tuple{+at, +e}}}}:
      way.back(q, big, v, c, j, w, t, fs, ls, depth(d), Nt.Ins.run(1n+q, Rt.Ret(v), ls, s, fs), Nt.Ins.run(1n+q, fill(Cx.none{i, d}, v, c), ls, s, fs), Sg.if.yes(q, Nt.Test.none{}, Rt.L(i), Sl.Exp.any(), Rt.Ret(v), fill(d, v, c), ls, s, fs, g),
        walk.gave(big, q, v, c, j, w, t, fs, ls, depth(d), s, u, at, e))
    case Cx.none{+i, +d} Inr{Tuple{+g, k}}:
      way.back(q, big, v, c, j, w, t, fs, ls, depth(d), Nt.Ins.run(1n+q, fill(d, v, c), ls, s, fs), Nt.Ins.run(1n+q, fill(Cx.none{i, d}, v, c), ls, s, fs), Sg.if.no(q, Nt.Test.none{}, Rt.L(i), Sl.Exp.any(), Rt.Ret(v), fill(d, v, c), ls, s, fs, g),
        walk(d, big, q, v, c, j, w, t, fs, ls, s, k))
    case Cx.store{+a, +i, +e, +d} Tuple{+b, Tuple{+u, Tuple{+t1, Tuple{+g1, Tuple{+g2, Tuple{+g3, k}}}}}}:
      way.back(q, big, v, c, j, w, t, fs, ls, depth(d), Nt.Ins.run(1n+q, fill(d, v, c), ls, t1, fs), Nt.Ins.run(1n+q, fill(Cx.store{a, i, e, d}, v, c), ls, s, fs), store.step(1n+q, a, i, e, fill(d, v, c), ls, s, fs, b, u, t1, g1, g2, g3),
        walk(d, big, q, v, c, j, w, t, fs, ls, t1, k))
    case Cx.set{+i, +e, +d} Tuple{+u, Tuple{+g, k}}:
      way.back(q, big, v, c, j, w, t, fs, ls, depth(d), Nt.Ins.run(1n+q, fill(d, v, c), ls, Nt.State.set(s, i, u), fs), Nt.Ins.run(1n+q, fill(Cx.set{i, e, d}, v, c), ls, s, fs), set.step(1n+q, i, e, fill(d, v, c), ls, s, fs, u, g),
        walk(d, big, q, v, c, j, w, t, fs, ls, Nt.State.set(s, i, u), k))
    case Cx.call{+u, +es, +d} Tuple{+ws, Tuple{+w1, Tuple{+t1, Tuple{+e, Tuple{+g, k}}}}}:
      walk.call(big, q, v, c, j, w, t, fs, ls, depth(d), s, u, es, fill(d, v, c), ws, w1, t1, e, Sg.later(q, big, Nt.Fn.rt{u}, ws, s, fs, w1, t1, g), walk(d, big, q, v, c, j, w, t, fs, Nt.Wds.snoc(ls, w1), t1, k))
