# lane_next.bend, for runs that keep the rule Wd of ../kept_here.bend. Made by handover/inside/kept_law.py

import Base
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ./marks.bend as Mk
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../lane_next.bend as Me0
import ./sim_spec.bend as Ss0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./block_entry.bend as Be0
import ../../../../shared/roles/proofs/block_entry.bend as Be
import ../../../../../Compiler/Select/proofs/sim_entry.bend as E
import ../../../../../Compiler/Select/proofs/sim_found.bend as Fd
import ../../../../../Compiler/Select/proofs/found.bend as Fo
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../lane_funs.bend as Lf
import ../lane_named.bend as Nm
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/impl.bend as Sl

def Coming(+own9: Gv9.Wide, +bs: Me0.Bls(), +gs: List<&2, Nt.Fun>, +d: Ss.Call, +o: Ss.Go, +ws: Me0.Words(), +j: Nat, +s: Nt.State) -> Data:
  Gc.Alt({Ss.Call.step(bs, d) == Fl.Step.wrong{} : Fl.Step}, Gc.Alt(Gc.And({Ss.Call.step(bs, d) == Fl.Step.stuck{} : Fl.Step}, {Ss0.Go.run(own9, j, o, ws, s, gs) == Nt.Res.trap{} : Nt.Res}), Gc.And({Ck.Is.bulk(Ss.Call.fn(d)) == False{} : Bool}, Me0.Has(gs, Ss.Call.fn(d), ws))))

def other(+own9: Gv9.Wide, +gs: List<&2, Nt.Fun>, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, t: Be.Other(gs, f, w), +o: Ss.Go, +j: Nat, +ws: Me0.Words(), +s: Nt.State, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, Ss.Call.block{f, w, vs, fs})),
  +len: {List.length(&2, Nt.Wd, ws) == E.Way.words(w, Fl.Val.length(vs)) : Nat}, +nb: {Ck.Is.bulk(f) == False{} : Bool}) -> {Ss0.Go.run(own9, j, o, ws, s, gs) == Nt.Res.trap{} : Nt.Res}:
  match t:
    case Tuple{+d, Tuple{+d2, Tuple{+f0, Tuple{+m0, Tuple{+c0, Tuple{+ew, Tuple{+no, +found}}}}}}}:
      Be0.trap.at(own9, gs, f, d, d2, f0, m0, c0, vs, fs, no, found, o, j, ws, s, names, (%ew : Ss.T(Ss.Go.suits(o, Ss.Call.block{f, _, vs, fs})); suits), (%ew : {List.length(&2, Nt.Wd, ws) == E.Way.words(_, Fl.Val.length(vs)) : Nat}; len), nb)

def block.of(+own9: Gv9.Wide, +bs: Me0.Bls(), +gs: List<&2, Nt.Fun>, +fit: Ss.T(Fd.Fit(bs, Fs.Room.most())), +f: Nt.Fn, got: @+x: Fl.Block -> @+g: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>} -> Fo.Got(bs, Nt.Fun.find(gs, f), x), unm: @+x: Fl.Block -> @+g: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>} -> {Ck.Is.bulk(f) == False{} : Bool}, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +o: Ss.Go, +ws: Me0.Words(), +j: Nat, +s: Nt.State,
  +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, Ss.Call.block{f, w, vs, fs})), +len: {List.length(&2, Nt.Wd, ws) == E.Way.words(w, Fl.Val.length(vs)) : Nat}, i: Fd.View(w, Fl.Block.find(bs, f), vs, fs)) -> Coming(own9, bs, gs, Ss.Call.block{f, w, vs, fs}, o, ws, j, s):
  match i:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{Tuple{+d, Tuple{+d2, Tuple{+f0, Tuple{+n, Tuple{+c, Tuple{+ew, Tuple{+eb, Tuple{+no, +step}}}}}}}}}}:
      Inr{Inl{(step, other(own9, gs, f, w, vs, fs, Be.other.named(bs, gs, f, got, w, d, d2, f0, n, c, ew, eb, no, Fd.found(bs, f, Fl.Block{f0, Fl.Way.fun{d2}, n, c}, Fs.Room.most(), fit, eb)), o, j, ws, s, names, suits, len, unm(Fl.Block{f0, Fl.Way.fun{d2}, n, c})(eb)))}}
    case Inr{Inr{Tuple{+f0, Tuple{+c, Tuple{+eb, +step}}}}}:
      Inr{Inr{(unm(Fl.Block{f0, w, Fl.Val.length(vs), c})(eb), Me0.there(gs, bs, f, w, vs, fs, ws, len, Be.enter.named(bs, gs, f, got, w, vs, fs, f0, c, eb, step, Fd.found(bs, f, Fl.Block{f0, w, Fl.Val.length(vs), c}, Fs.Room.most(), fit, eb))))}}

def apply.no(t: Bool) -> {Ck.Is.bulk(Nt.Fn.rt{Sl.Rt.apply(t)}) == False{} : Bool}:
  match t:
    case True{}:
      {==}
    case False{}:
      {==}

def call.no(t: Bool) -> {Ck.Is.bulk(Nt.Fn.rt{Rt.Rt.call(t)}) == False{} : Bool}:
  match t:
    case True{}:
      {==}
    case False{}:
      {==}

def coming(+own9: Gv9.Wide, d: Ss.Call, +y: Rt.Layout, +st: Me0.Bls(), +ps: Me0.Pts(), +fit: Ss.T(Fd.Fit(Lf.Blocks(st, ps), Fs.Room.most())), +named: Nm.Named(st, ps), +few: Lf.Few(st), +o: Ss.Go, +ws: Me0.Words(), +j: Nat, +s: Nt.State, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>},
  +suits: Ss.T(Ss.Go.suits(o, d)), +len: {List.length(&2, Nt.Wd, ws) == Me0.Call.count(d) : Nat}) -> Coming(own9, Lf.Blocks(st, ps), Lf.Funs(y, st, ps), d, o, ws, j, s):
  match d:
    case Ss.Call.done{_}:
      Inr{Inr{({==}, Me0.rt.has(Lf.Funs(y, st, ps), Nt.Fn.rt{Sl.Rt.done()}, 2n, ws, Me0.Code(Lf.Funs(y, st, ps), Nt.Fn.rt{Sl.Rt.done()}, 2n), {==}, len))}}
    case Ss.Call.block{+f, +w, +vs, +fs}:
      block.of(own9, Lf.Blocks(st, ps), Lf.Funs(y, st, ps), fit, f, +x => +g => Nm.found(y, st, ps, named, few, f, x, g), +x => +g => Mk.block.no(st, ps, named, few, f, x, g), w, vs, fs, o, ws, j, s, names, suits, len, Fd.view(w, Fl.Block.find(Lf.Blocks(st, ps), f), vs, fs))
    case Ss.Call.eval{_, _}:
      Inr{Inr{({==}, Me0.rt.has(Lf.Funs(y, st, ps), Nt.Fn.rt{Sl.Rt.eval()}, 2n, ws, Me0.Code(Lf.Funs(y, st, ps), Nt.Fn.rt{Sl.Rt.eval()}, 2n), {==}, len))}}
    case Ss.Call.apply{+t, _, _, _}:
      Inr{Inr{(apply.no(t), Me0.two.apply(t, y, st, ps, ws, len))}}
    case Ss.Call.call{+t, _, _, _, _}:
      Inr{Inr{(call.no(t), Me0.two.call(t, y, st, ps, ws, len))}}
