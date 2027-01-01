# The function of a call is there
# ===============================
#
# There of lanes_turns.bend says it in Flow, and the run of Native asks it of the code: as many words as the call has.
#
#   LEMMA code   the call is there, so Flow is wrong at it or the function has its code
#   LEMMA on     the function has its code, so the call is there: each call to which a run comes (Calls.at of lanes_block.bend)

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/found.bend as Fo
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../shared/roles/proofs/block_entry.bend as Be
import ../../../../Compiler/Select/proofs/sim_entry.bend as E
import ../../../../Compiler/Select/proofs/sim_found.bend as Fd
import ./lane_named.bend as Nm
import ./lane_funs.bend as Lf
import ./lane_tight.bend as Ti
import ./lane_next.bend as Nx
import ./lane_law.bend as La
import ./lanes_block.bend as Bl
import ./lanes_turns.bend as Tu

def Words() -> Data:
  List<&2, Nt.Wd>

def stuck.not(+s: Fl.Step, e: {s == Fl.Step.stuck{} : Fl.Step}, h: {Tu.Is.stuck(s) == False{} : Bool}) -> Empty:
  K.ft(Empty, (%e : {Tu.Is.stuck(_) == False{} : Bool}; h))

def next.not(+s: Fl.Step, +t: Fl.State, e: {s == Fl.Step.next{t} : Fl.Step}) -> {Tu.Is.stuck(s) == False{} : Bool}:
  %Equal.sym(Fl.Step, s, Fl.Step.next{t}, e) : {Tu.Is.stuck(_) == False{} : Bool}
  {==}

def wrong.not(+s: Fl.Step, e: {s == Fl.Step.wrong{} : Fl.Step}) -> {Tu.Is.stuck(s) == False{} : Bool}:
  %Equal.sym(Fl.Step, s, Fl.Step.wrong{}, e) : {Tu.Is.stuck(_) == False{} : Bool}
  {==}

def Got(+bs: La.Bls(), +gs: List<&2, Nt.Fun>, +f: Nt.Fn) -> Type:
  @+x: Fl.Block -> @+g: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>} -> Fo.Got(bs, Nt.Fun.find(gs, f), x)

def block.code(+bs: La.Bls(), +gs: List<&2, Nt.Fun>, +fit: Ss.T(Fd.Fit(bs, Fs.Room.most())), +f: Nt.Fn, got: Got(bs, gs, f), +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: Words(), +len: {List.length(&2, Nt.Wd, ws) == E.Way.words(w, Fl.Val.length(vs)) : Nat},
  h: Tu.There(bs, Ss.Call.block{f, w, vs, fs}), i: Fd.View(w, Fl.Block.find(bs, f), vs, fs)) -> Gc.Alt({Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs}) == Fl.Step.wrong{} : Fl.Step}, Nx.Has(gs, f, ws)):
  match i:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +step}}}}}}}}}}:
      Empty.absurd(Gc.Alt({Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs}) == Fl.Step.wrong{} : Fl.Step}, Nx.Has(gs, f, ws)), stuck.not(Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs}), step, h))
    case Inr{Inr{Tuple{+f0, Tuple{+c, Tuple{+eb, +step}}}}}:
      Inr{Nx.there(gs, bs, f, w, vs, fs, ws, len, Be.enter.named(bs, gs, f, got, w, vs, fs, f0, c, eb, step, Fd.found(bs, f, Fl.Block{f0, w, Fl.Val.length(vs), c}, Fs.Room.most(), fit, eb)))}

def block.on(+bs: La.Bls(), +gs: List<&2, Nt.Fun>, +fit: Ss.T(Fd.Fit(bs, Fs.Room.most())), +f: Nt.Fn, got: Got(bs, gs, f), +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: Words(), +len: {List.length(&2, Nt.Wd, ws) == E.Way.words(w, Fl.Val.length(vs)) : Nat},
  +b: Nt.Ins, +h: {Nt.Fun.code(Nt.Fun.find(gs, f), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>}, i: Fd.View(w, Fl.Block.find(bs, f), vs, fs)) -> Tu.There(bs, Ss.Call.block{f, w, vs, fs}):
  match i:
    case Inl{e}:
      wrong.not(Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs}), e)
    case Inr{Inl{Tuple{+d, Tuple{+d2, Tuple{+f0, Tuple{+n, Tuple{+c, Tuple{+ew, Tuple{+eb, Tuple{+no, _}}}}}}}}}}:
      K.none.some(Nt.Ins, Tu.There(bs, Ss.Call.block{f, w, vs, fs}), b, {Equal.trans(Maybe<&2, Nt.Ins>, None{}, Nt.Fun.code(Nt.Fun.find(gs, f), List.length(&2, Nt.Wd, ws)), Some{b}, Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code(Nt.Fun.find(gs, f), List.length(&2, Nt.Wd, ws)), None{},
        Nx.none(gs, f, w, vs, Be.other.named(bs, gs, f, got, w, d, d2, f0, n, c, ew, eb, no, Fd.found(bs, f, Fl.Block{f0, Fl.Way.fun{d2}, n, c}, Fs.Room.most(), fit, eb)), ws, len)), h) : {None{} == Some{b} : Maybe<&2, Nt.Ins>}})
    case Inr{Inr{Tuple{+f0, Tuple{+c, Tuple{+eb, +step}}}}}:
      next.not(Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs}), Fl.State{c, vs, fs}, step)

def code.none(c: Ss.Call, +y: Rt.Layout, +max: Nat, +st: La.Bls(), +ps: La.Pts(), +fine: Nm.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +ws: Words(), +len: {List.length(&2, Nt.Wd, ws) == Nx.Call.count(c) : Nat}, h: Tu.There(Lf.Blocks(st, ps), c)) ->
  Gc.Alt({Ss.Call.step(Lf.Blocks(st, ps), c) == Fl.Step.wrong{} : Fl.Step}, Nx.Has(Lf.Funs(y, st, ps), Ss.Call.fn(c), ws)):
  match c:
    case Ss.Call.done{_}:
      Inr{Nx.rt.has(Lf.Funs(y, st, ps), Ss.Call.fn(Ss.Call.done{Fl.Val.nil{}}), 2n, ws, Nx.Code(Lf.Funs(y, st, ps), Ss.Call.fn(Ss.Call.done{Fl.Val.nil{}}), 2n), {==}, len)}
    case Ss.Call.block{+f, +w, +vs, +fs}:
      block.code(Lf.Blocks(st, ps), Lf.Funs(y, st, ps), La.fine.fit(y, max, st, ps, fine), f, +x => +g => Nm.found(y, st, ps, La.fine.named(y, max, st, ps, fine), La.few.of(y, max, st, ps, lanes), f, x, g), w, vs, fs, ws, len, h, Fd.view(w, Fl.Block.find(Lf.Blocks(st, ps), f), vs, fs))
    case Ss.Call.eval{_, _}:
      Inr{Nx.rt.has(Lf.Funs(y, st, ps), Ss.Call.fn(Ss.Call.eval{Fl.Val.nil{}, Nil{}}), 2n, ws, Nx.Code(Lf.Funs(y, st, ps), Ss.Call.fn(Ss.Call.eval{Fl.Val.nil{}, Nil{}}), 2n), {==}, len)}
    case Ss.Call.apply{+t, _, _, _}:
      Inr{Nx.two.apply(t, y, st, ps, ws, len)}
    case Ss.Call.call{+t, _, _, _, _}:
      Inr{Nx.two.call(t, y, st, ps, ws, len)}

def on.none(c: Ss.Call, +y: Rt.Layout, +max: Nat, +st: La.Bls(), +ps: La.Pts(), +fine: Nm.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +ws: Words(), +len: {List.length(&2, Nt.Wd, ws) == Nx.Call.count(c) : Nat},
  +b: Nt.Ins, +h: {Nt.Fun.code(Nt.Fun.find(Lf.Funs(y, st, ps), Ss.Call.fn(c)), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>}) -> Tu.There(Lf.Blocks(st, ps), c):
  match c:
    case Ss.Call.block{+f, +w, +vs, +fs}:
      block.on(Lf.Blocks(st, ps), Lf.Funs(y, st, ps), La.fine.fit(y, max, st, ps, fine), f, +x => +g => Nm.found(y, st, ps, La.fine.named(y, max, st, ps, fine), La.few.of(y, max, st, ps, lanes), f, x, g), w, vs, fs, ws, len, b, h, Fd.view(w, Fl.Block.find(Lf.Blocks(st, ps), f), vs, fs))
    case Ss.Call.done{_}:
      Unit{}
    case Ss.Call.eval{_, _}:
      Unit{}
    case Ss.Call.apply{_, _, _, _}:
      Unit{}
    case Ss.Call.call{_, _, _, _, _}:
      Unit{}

def count(p: Bl.Where, h: Ss.Here, +c: Ss.Call, +ws: Words(), +good: {Ss.Call.is_good(c) == True{} : Bool}, all: Bl.Lane.all(p, h, Ss.Call.trees(c), ws)) -> {List.length(&2, Nt.Wd, ws) == Nx.Call.count(c) : Nat}:
  match p h:
    case Bl.Where{_, _, +ks, _, _, _} Ss.Here{+m, _, _, +new, +old}:
      Equal.trans(Nat, List.length(&2, Nt.Wd, ws), Gc.Tree.count(Ss.Call.trees(c)), Nx.Call.count(c), Ti.all.count(Ss.Call.trees(c), m, new, old, ks, ws, Ti.all.of(Ss.Call.trees(c), m, new, old, ks, ws, all)), Nx.count(c, good))

# LEMMA. Each call to which a run comes is so
def code(x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +c: Ss.Call, +ws: Words(), +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +good: {Ss.Call.is_good(c) == True{} : Bool}, +all: Bl.Lane.all(p, h, Ss.Call.trees(c), ws), t: Tu.There(Ss.Fix.bs(x), c)) ->
  Gc.Alt({Ss.Call.step(Ss.Fix.bs(x), c) == Fl.Step.wrong{} : Fl.Step}, Nx.Has(Bl.Lane.fs(x), Ss.Call.fn(c), ws)):
  match x:
    case Ss.Fix{+y, +lq, +max, +st, +ps}:
      +e = {La.lanes.none(y, lq, max, st, ps, lanes) : {lq == Gc.Lim.none{} : Gc.Lim}}
      code.none(c, y, max, st, ps, (%e : Nm.Fix.fine(Ss.Fix{y, _, max, st, ps}); fine), (%e : Bl.Fix.lanes(Ss.Fix{y, _, max, st, ps}); lanes), ws, count(p, h, c, ws, good, all), t)

# LEMMA
def on(x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +c: Ss.Call, +ws: Words(), +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +good: {Ss.Call.is_good(c) == True{} : Bool}, +all: Bl.Lane.all(p, h, Ss.Call.trees(c), ws),
  +b: Nt.Ins, +q: {Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), Ss.Call.fn(c)), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>}) -> Tu.There(Ss.Fix.bs(x), c):
  match x:
    case Ss.Fix{+y, +lq, +max, +st, +ps}:
      +e = {La.lanes.none(y, lq, max, st, ps, lanes) : {lq == Gc.Lim.none{} : Gc.Lim}}
      on.none(c, y, max, st, ps, (%e : Nm.Fix.fine(Ss.Fix{y, _, max, st, ps}); fine), (%e : Bl.Fix.lanes(Ss.Fix{y, _, max, st, ps}); lanes), ws, count(p, h, c, ws, good, all), b, q)
