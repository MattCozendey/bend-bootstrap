# The next call of a lane has its function
# ========================================
#
# A run comes to a call only when the function that is called has a code for so many words (Passes of ../../../../Compiler/Native/proofs/passes.bend). FACT coming: in a program for lanes, Flow is wrong at the call d, or stuck, and then the
# low language stops there too, or the function of d has a code.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Flow/proofs/view.bend as Vf
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/found.bend as Fo
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_begin.bend as Sb
import ../../../../Compiler/Select/proofs/sim_entry.bend as E
import ../../../../Compiler/Select/proofs/sim_found.bend as Fd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/roles/proofs/block_entry.bend as Be
import ./lane_funs.bend as Lf
import ./lane_named.bend as Nm

def Words() -> Data:
  List<&2, Nt.Wd>

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

# How many words a call has
# -------------------------

def Call.count(d: Ss.Call) -> Nat:
  match d:
    case Ss.Call.done{_}:
      2n
    case Ss.Call.block{_, w, vs, _}:
      E.Way.words(w, Fl.Val.length(vs))
    case Ss.Call.eval{_, _}:
      2n
    case Ss.Call.apply{_, _, _, _}:
      3n
    case Ss.Call.call{_, _, _, _, _}:
      4n

def held.count(+vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{}))) -> {Gc.Tree.count(Re.Val.tree(vs, True{})) == Fl.Val.length(vs) : Nat}:
  Vf.val.list.rec(~Unit, ~(_ => u => Re.Val.is_good(u, Re.Place.held{})), ~(_ => u => {Gc.Tree.count(Re.Val.tree(u, True{})) == Fl.Val.length(u) : Nat}),
    ~(+_ => {==}),
    ~(+_ => +_ => {==}),
    ~(+_ => +u => +rest => +g0 => ih => Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(Re.Val.tree(rest, True{})), Fl.Val.length(rest), ih(Unit{}, K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(rest, Re.Place.held{}), g0)))),
    vs, Unit{}, good)

def one.more(xs: Gc.Tree, +z: Gc.Tree) -> {Gc.Tree.count(Re.Trees.append(xs, Gc.Tree.con{z, Gc.Tree.nil{}})) == 1n+Gc.Tree.count(xs) : Nat}:
  match xs:
    case Gc.Tree.con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(Re.Trees.append(rest, Gc.Tree.con{z, Gc.Tree.nil{}})), 1n+Gc.Tree.count(rest), one.more(rest, z))
    case Gc.Tree.nil{}:
      {==}
    case Gc.Tree.leaf{_}:
      {==}
    case Gc.Tree.cell{_, _, _}:
      {==}

def run.count(+vs: Fl.Val, +zk: Gc.Tree, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{}))) -> {Gc.Tree.count(Re.Trees.append(Re.Val.tree(vs, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}})) == 1n+Fl.Val.length(vs) : Nat}:
  Equal.trans(Nat, Gc.Tree.count(Re.Trees.append(Re.Val.tree(vs, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}})), 1n+Gc.Tree.count(Re.Val.tree(vs, True{})), 1n+Fl.Val.length(vs), one.more(Re.Val.tree(vs, True{}), zk),
    Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(Re.Val.tree(vs, True{})), Fl.Val.length(vs), held.count(vs, good)))

def flag.count(d: Bool, +a: Gc.Tree, +b: Gc.Tree, +k: Gc.Tree) -> {Gc.Tree.count(Gc.Tree.con{a, Gc.Tree.con{b, Re.Flag.trees(d, k)}}) == Sl.Fun.words(d) : Nat}:
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def block.count(w: Fl.Way, vs: Fl.Val, +fs: List<&2, Fl.Frame>, +f: Nt.Fn, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), suits: Ss.T(Ss.Way.suits(w, vs))) -> {Gc.Tree.count(Re.Block.trees(w, f, vs, fs)) == E.Way.words(w, Fl.Val.length(vs)) : Nat}:
  match w vs:
    case Fl.Way.run{} +vs0:
      run.count(vs0, Re.Frames.tree(fs), good)
    case Fl.Way.exp{} +vs0:
      {==}
    case Fl.Way.fun{+d} +vs0:
      Vf.val.at(12n, vs0, u => Ss.Way.suits(Fl.Way.fun{d}, u), u => {Gc.Tree.count(Re.Block.trees(Fl.Way.fun{d}, f, u, fs)) == E.Way.words(Fl.Way.fun{d}, Fl.Val.length(u)) : Nat}, suits, {==},
        +u => +cs => _ => flag.count(d, Re.Tree.of(Fl.Val.fun{f, cs}), Re.Tree.of(u), Re.Frames.tree(fs)))
    case Fl.Way.frame{} +vs0:
      Vf.val.at(12n, vs0, u => Ss.Way.suits(Fl.Way.frame{}, u), u => {Gc.Tree.count(Re.Block.trees(Fl.Way.frame{}, f, u, fs)) == E.Way.words(Fl.Way.frame{}, Fl.Val.length(u)) : Nat}, suits, {==},
        +v => +hs => _ => {==})

# FACT
def count(d: Ss.Call, good: Ss.T(Ss.Call.is_good(d))) -> {Gc.Tree.count(Ss.Call.trees(d)) == Call.count(d) : Nat}:
  match d:
    case Ss.Call.done{_}:
      {==}
    case Ss.Call.block{+f, +w, +vs, +fs}:
      +g1 = {K.and.l(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good) : Ss.T(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}))}
      block.count(w, vs, fs, f, K.and.r(Ss.Way.suits(w, vs), Re.Val.is_good(vs, Re.Place.held{}), g1), K.and.l(Ss.Way.suits(w, vs), Re.Val.is_good(vs, Re.Place.held{}), g1))
    case Ss.Call.eval{_, _}:
      {==}
    case Ss.Call.apply{_, _, _, _}:
      {==}
    case Ss.Call.call{_, _, _, _, _}:
      {==}

# Its code
# --------

def Has(+gs: List<&2, Nt.Fun>, +f: Nt.Fn, +ws: Words()) -> Data:
  Hp.Ex(Nt.Ins, b => {Nt.Fun.code(Nt.Fun.find(gs, f), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>})

# a function with the code c for n words has it for the words ws
def code.fun(+f: Nt.Fn, +f0: Nt.Fn, +n: Nat, +c: Nt.Ins, +ws: Words(), +gs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(gs, f) == Some{Nt.Fun{f0, n, c}} : Maybe<&2, Nt.Fun>}, +len: {List.length(&2, Nt.Wd, ws) == n : Nat}) -> {Nt.Fun.code(Nt.Fun.find(gs, f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>}:
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(gs, f), Some{Nt.Fun{f0, n, c}}, found) : {Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>}
  Sb.code.if(Nat.is_eq(n, List.length(&2, Nt.Wd, ws)), c, Sb.takes(n, ws, len))

def code.of(m0: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +ws: Words(), +gs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(gs, f) == Some{Sl.Fun.of(m0, f, n, c)} : Maybe<&2, Nt.Fun>}, +len: {List.length(&2, Nt.Wd, ws) == n : Nat}) ->
  {Nt.Fun.code(Nt.Fun.find(gs, f), List.length(&2, Nt.Wd, ws)) == Some{D.Fun.body(Sl.Fun.of(m0, f, n, c))} : Maybe<&2, Nt.Ins>}:
  match m0:
    case 0n:
      code.fun(f, f, n, c, ws, gs, found, len)
    case 1n+(+a):
      code.fun(f, f, n, Sb.Head.ins(a, f, n, c), ws, gs, found, len)

# Flow is wrong at the call d; or both stop there; or there is the function
def Coming(+bs: Bls(), +gs: List<&2, Nt.Fun>, +d: Ss.Call, +o: Ss.Go, +ws: Words(), +j: Nat, +s: Nt.State) -> Data:
  Gc.Alt({Ss.Call.step(bs, d) == Fl.Step.wrong{} : Fl.Step}, Gc.Alt(Gc.And({Ss.Call.step(bs, d) == Fl.Step.stuck{} : Fl.Step}, {Ss.Go.run(j, o, ws, s, gs) == Nt.Res.trap{} : Nt.Res}), Has(gs, Ss.Call.fn(d), ws)))

def other(+gs: List<&2, Nt.Fun>, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, t: Be.Other(gs, f, w), +o: Ss.Go, +j: Nat, +ws: Words(), +s: Nt.State, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, Ss.Call.block{f, w, vs, fs})),
  +len: {List.length(&2, Nt.Wd, ws) == E.Way.words(w, Fl.Val.length(vs)) : Nat}) -> {Ss.Go.run(j, o, ws, s, gs) == Nt.Res.trap{} : Nt.Res}:
  match t:
    case Tuple{+d, Tuple{+d2, Tuple{+f0, Tuple{+m0, Tuple{+c0, Tuple{+ew, Tuple{+no, +found}}}}}}}:
      Be.trap.at(gs, f, d, d2, f0, m0, c0, vs, fs, no, found, o, j, ws, s, names, (%ew : Ss.T(Ss.Go.suits(o, Ss.Call.block{f, _, vs, fs})); suits), (%ew : {List.length(&2, Nt.Wd, ws) == E.Way.words(_, Fl.Val.length(vs)) : Nat}; len))

def there(+gs: List<&2, Nt.Fun>, +bs: Bls(), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: Words(), +len: {List.length(&2, Nt.Wd, ws) == E.Way.words(w, Fl.Val.length(vs)) : Nat}, e: Be.Enter(bs, gs, f, w, vs, fs)) -> Has(gs, f, ws):
  match e:
    case Tuple{+c, Tuple{+c0, Tuple{_, Tuple{_, Tuple{_, Tuple{+found, _}}}}}}:
      (D.Fun.body(Sl.Fun.of(Fl.Code.room(c), f, E.Way.words(w, Fl.Val.length(vs)), c0)), code.of(Fl.Code.room(c), f, E.Way.words(w, Fl.Val.length(vs)), c0, ws, gs, found, len))

def block.of(+bs: Bls(), +gs: List<&2, Nt.Fun>, +fit: Ss.T(Fd.Fit(bs, Fs.Room.most())), +f: Nt.Fn, got: @+x: Fl.Block -> @+g: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>} -> Fo.Got(bs, Nt.Fun.find(gs, f), x), +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +o: Ss.Go, +ws: Words(), +j: Nat, +s: Nt.State,
  +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, Ss.Call.block{f, w, vs, fs})), +len: {List.length(&2, Nt.Wd, ws) == E.Way.words(w, Fl.Val.length(vs)) : Nat}, i: Fd.View(w, Fl.Block.find(bs, f), vs, fs)) -> Coming(bs, gs, Ss.Call.block{f, w, vs, fs}, o, ws, j, s):
  match i:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{Tuple{+d, Tuple{+d2, Tuple{+f0, Tuple{+n, Tuple{+c, Tuple{+ew, Tuple{+eb, Tuple{+no, +step}}}}}}}}}}:
      Inr{Inl{(step, other(gs, f, w, vs, fs, Be.other.named(bs, gs, f, got, w, d, d2, f0, n, c, ew, eb, no, Fd.found(bs, f, Fl.Block{f0, Fl.Way.fun{d2}, n, c}, Fs.Room.most(), fit, eb)), o, j, ws, s, names, suits, len))}}
    case Inr{Inr{Tuple{+f0, Tuple{+c, Tuple{+eb, +step}}}}}:
      Inr{Inr{there(gs, bs, f, w, vs, fs, ws, len, Be.enter.named(bs, gs, f, got, w, vs, fs, f0, c, eb, step, Fd.found(bs, f, Fl.Block{f0, w, Fl.Val.length(vs), c}, Fs.Room.most(), fit, eb)))}}

# The functions of the runtime
# ----------------------------

def rt.has(+gs: List<&2, Nt.Fun>, +f: Nt.Fn, +n: Nat, +ws: Words(), +b: Nt.Ins, e: {Nt.Fun.code(Nt.Fun.find(gs, f), n) == Some{b} : Maybe<&2, Nt.Ins>}, len: {List.length(&2, Nt.Wd, ws) == n : Nat}) -> Has(gs, f, ws):
  (b, (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws), n, len) : {Nt.Fun.code(Nt.Fun.find(gs, f), _) == Some{b} : Maybe<&2, Nt.Ins>}; e))

# the code of the function f for n words
def Code(+gs: List<&2, Nt.Fun>, +f: Nt.Fn, +n: Nat) -> Nt.Ins:
  Maybe.default(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find(gs, f), n), Nt.Ins.trap{})

def two.apply(t: Bool, +y: Rt.Layout, +st: Bls(), +ps: Pts(), +ws: Words(), +len: {List.length(&2, Nt.Wd, ws) == 3n : Nat}) -> Has(Lf.Funs(y, st, ps), Nt.Fn.rt{Sl.Rt.apply(t)}, ws):
  match t:
    case True{}:
      rt.has(Lf.Funs(y, st, ps), Nt.Fn.rt{Sl.Rt.apply(True{})}, 3n, ws, Code(Lf.Funs(y, st, ps), Nt.Fn.rt{Sl.Rt.apply(True{})}, 3n), {==}, len)
    case False{}:
      rt.has(Lf.Funs(y, st, ps), Nt.Fn.rt{Sl.Rt.apply(False{})}, 3n, ws, Code(Lf.Funs(y, st, ps), Nt.Fn.rt{Sl.Rt.apply(False{})}, 3n), {==}, len)

def two.call(t: Bool, +y: Rt.Layout, +st: Bls(), +ps: Pts(), +ws: Words(), +len: {List.length(&2, Nt.Wd, ws) == 4n : Nat}) -> Has(Lf.Funs(y, st, ps), Nt.Fn.rt{Rt.Rt.call(t)}, ws):
  match t:
    case True{}:
      rt.has(Lf.Funs(y, st, ps), Nt.Fn.rt{Rt.Rt.call(True{})}, 4n, ws, Code(Lf.Funs(y, st, ps), Nt.Fn.rt{Rt.Rt.call(True{})}, 4n), {==}, len)
    case False{}:
      rt.has(Lf.Funs(y, st, ps), Nt.Fn.rt{Rt.Rt.call(False{})}, 4n, ws, Code(Lf.Funs(y, st, ps), Nt.Fn.rt{Rt.Rt.call(False{})}, 4n), {==}, len)

# FACT
def coming(d: Ss.Call, +y: Rt.Layout, +st: Bls(), +ps: Pts(), +fit: Ss.T(Fd.Fit(Lf.Blocks(st, ps), Fs.Room.most())), +named: Nm.Named(st, ps), +few: Lf.Few(st), +o: Ss.Go, +ws: Words(), +j: Nat, +s: Nt.State, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>},
  +suits: Ss.T(Ss.Go.suits(o, d)), +len: {List.length(&2, Nt.Wd, ws) == Call.count(d) : Nat}) -> Coming(Lf.Blocks(st, ps), Lf.Funs(y, st, ps), d, o, ws, j, s):
  match d:
    case Ss.Call.done{_}:
      Inr{Inr{rt.has(Lf.Funs(y, st, ps), Nt.Fn.rt{Sl.Rt.done()}, 2n, ws, Code(Lf.Funs(y, st, ps), Nt.Fn.rt{Sl.Rt.done()}, 2n), {==}, len)}}
    case Ss.Call.block{+f, +w, +vs, +fs}:
      block.of(Lf.Blocks(st, ps), Lf.Funs(y, st, ps), fit, f, +x => +g => Nm.found(y, st, ps, named, few, f, x, g), w, vs, fs, o, ws, j, s, names, suits, len, Fd.view(w, Fl.Block.find(Lf.Blocks(st, ps), f), vs, fs))
    case Ss.Call.eval{_, _}:
      Inr{Inr{rt.has(Lf.Funs(y, st, ps), Nt.Fn.rt{Sl.Rt.eval()}, 2n, ws, Code(Lf.Funs(y, st, ps), Nt.Fn.rt{Sl.Rt.eval()}, 2n), {==}, len)}}
    case Ss.Call.apply{+t, _, _, _}:
      Inr{Inr{two.apply(t, y, st, ps, ws, len)}}
    case Ss.Call.call{+t, _, _, _, _}:
      Inr{Inr{two.call(t, y, st, ps, ws, len)}}
