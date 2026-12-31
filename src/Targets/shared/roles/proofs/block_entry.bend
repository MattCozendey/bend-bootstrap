# How a call of a block enters its function
# =========================================
#
# FACT entry: in any functions gs that have those of the blocks bs, the call of the block f is wrong in Flow, or it calls a function with the other kind
# of argument (then the low language traps: trap), or f is there with a code that the proofs of Select know (Body): that of the block, or Array.new.
# As Select/proofs/sim_block.bend does it for the functions of a program.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/found.bend as Fo
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_block.bend as Bk
import ../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../Compiler/Select/proofs/sim_entry.bend as E
import ../../../../Compiler/Select/proofs/sim_found.bend as Fd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/walk_start.bend as Wk
import ../../../../Compiler/Select/proofs/walks.bend as Ws

def Bls() -> Data:
  List<&2, Fl.Block>

def Funs() -> Data:
  List<&2, Nt.Fun>

def Fms() -> Data:
  List<&2, Fl.Frame>

def Len(+vs: Fl.Val) -> Nat:
  Fl.Val.length(vs)

# the code of Array.new, whose block has the code c
def Fast(+vs: Fl.Val, +c: Fl.Code) -> Nt.Ins:
  Sl.New.fast(Wk.Slow(c, Len(vs), 1n+Len(vs)), Wk.Slow(c, Len(vs), 2n+Len(vs)))

# c0 is the code of the function f, whose block has the code c
def Body(+bs: Bls(), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +c: Fl.Code, +c0: Nt.Ins) -> Data:
  Gc.Alt({c0 == Sn.Gen.code(E.Way.gen(w, Len(vs), c)) : Nt.Ins},
    Hp.Ex(Ws.New, t => Gc.And(Fo.Blks(t, bs), Gc.And({w == Fl.Way.run{} : Fl.Way}, Gc.And({Fl.Block{f, Fl.Way.run{}, Len(vs), c} == Ws.Start(t) : Fl.Block}, {c0 == Fast(vs, c) : Nt.Ins})))))

def Enter(+bs: Bls(), +gs: Funs(), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Fms()) -> Data:
  Hp.Ex(Fl.Code, c => Hp.Ex(Nt.Ins, c0 => Gc.And(Fo.In(bs, Fl.Block{f, w, Len(vs), c}), Gc.And({Ss.Block.step(w, Fl.Block.find(bs, f), vs, fs) == Fl.Step.next{Fl.State{c, vs, fs}} : Fl.Step},
    Gc.And(Ss.T(Fl.Way.fits(w, Len(vs)) && Fl.Code.fits(c, U32.to_nat(Fs.Room.most()))), Gc.And({Nt.Fun.find(gs, f) == Some{Sl.Fun.of(Fl.Code.room(c), f, E.Way.words(w, Len(vs)), c0)} : Maybe<&2, Nt.Fun>}, Body(bs, f, w, vs, c, c0)))))))

# the function takes its argument in another way
def Other(+gs: Funs(), +f: Nt.Fn, +w: Fl.Way) -> Data:
  Hp.Ex(Bool, d => Hp.Ex(Bool, d2 => Hp.Ex(Nt.Fn, f0 => Hp.Ex(Nat, m0 => Hp.Ex(Nt.Ins, c0 => Gc.And({w == Fl.Way.fun{d} : Fl.Way}, Gc.And({Nt.Bool.is_eq(d, d2) == False{} : Bool},
    {Nt.Fun.find(gs, f) == Some{Sl.Fun.of(m0, f0, Sl.Fun.words(d2), c0)} : Maybe<&2, Nt.Fun>})))))))

def Entry(+bs: Bls(), +gs: Funs(), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Fms()) -> Data:
  Gc.Alt({Ss.Block.step(w, Fl.Block.find(bs, f), vs, fs) == Fl.Step.wrong{} : Fl.Step}, Gc.Alt(Other(gs, f, w), Enter(bs, gs, f, w, vs, fs)))

# The function that is there
# --------------------------

def fast.at(+gs: Funs(), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +c: Fl.Code, +ew: {w == Fl.Way.run{} : Fl.Way}, e: {Nt.Fun.find(gs, f) == Some{Sl.Fun.fast(Fl.Block{f, w, Len(vs), c})} : Maybe<&2, Nt.Fun>}) ->
  {Nt.Fun.find(gs, f) == Some{Sl.Fun.of(Fl.Code.room(c), f, E.Way.words(w, Len(vs)), Fast(vs, c))} : Maybe<&2, Nt.Fun>}:
  %Equal.sym(Fl.Way, w, Fl.Way.run{}, ew) : {Nt.Fun.find(gs, f) == Some{Sl.Fun.of(Fl.Code.room(c), f, E.Way.words(_, Len(vs)), Fast(vs, c))} : Maybe<&2, Nt.Fun>}
  %Bk.fast.of(f, Len(vs), c) : {Nt.Fun.find(gs, f) == Some{_} : Maybe<&2, Nt.Fun>}
  %ew : {Nt.Fun.find(gs, f) == Some{Sl.Fun.fast(Fl.Block{f, _, Len(vs), c})} : Maybe<&2, Nt.Fun>}
  e

def enter.got(+bs: Bls(), +gs: Funs(), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Fms(), +c: Fl.Code, +find: Fo.In(bs, Fl.Block{f, w, Len(vs), c}), +step: {Ss.Block.step(w, Fl.Block.find(bs, f), vs, fs) == Fl.Step.next{Fl.State{c, vs, fs}} : Fl.Step},
  +fits: Ss.T(Fl.Way.fits(w, Len(vs)) && Fl.Code.fits(c, U32.to_nat(Fs.Room.most()))), got: Fo.Got(bs, Nt.Fun.find(gs, f), Fl.Block{f, w, Len(vs), c})) -> Enter(bs, gs, f, w, vs, fs):
  match got:
    case Tuple{+u, Tuple{+e, Inl{+eu}}}:
      (c, (Sn.Gen.code(E.Way.gen(w, Len(vs), c)), (find, (step, (fits, (Bk.found.fun(f, w, Len(vs), c, gs, (%eu : {Nt.Fun.find(gs, f) == Some{_} : Maybe<&2, Nt.Fun>}; e)), Inl{{==}}))))))
    case Tuple{+u, Tuple{+e, Inr{Tuple{+t, Tuple{+blks, Tuple{+eb, +eu}}}}}}:
      +ew = Bk.start.way(t, f, w, Len(vs), c, eb)
      (c, (Fast(vs, c), (find, (step, (fits, (fast.at(gs, f, w, vs, c, ew, (%eu : {Nt.Fun.find(gs, f) == Some{_} : Maybe<&2, Nt.Fun>}; e)), Inr{(t, (blks, (ew, ((%ew : {Fl.Block{f, _, Len(vs), c} == Ws.Start(t) : Fl.Block}; eb), {==}))))}))))))

# the name of the block is the one that was looked for
def enter.named(+bs: Bls(), +gs: Funs(), +f: Nt.Fn, got: @+x: Fl.Block -> @+g: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>} -> Fo.Got(bs, Nt.Fun.find(gs, f), x), +w: Fl.Way, +vs: Fl.Val, +fs: Fms(), +f0: Nt.Fn, +c: Fl.Code,
  +eb: {Fl.Block.find(bs, f) == Some{Fl.Block{f0, w, Len(vs), c}} : Maybe<&2, Fl.Block>}, +step: {Ss.Block.step(w, Fl.Block.find(bs, f), vs, fs) == Fl.Step.next{Fl.State{c, vs, fs}} : Fl.Step}, i: Fd.Found(Fl.Block{f0, w, Len(vs), c}, f, Fs.Room.most())) -> Enter(bs, gs, f, w, vs, fs):
  match i:
    case Tuple{+fits, +at}:
      +ef = F.at.name(Fl.Block{f0, w, Len(vs), c}, f, at)
      +e1 = {(%ef : {Fl.Block.find(bs, f) == Some{Fl.Block{_, w, Len(vs), c}} : Maybe<&2, Fl.Block>}; eb) : {Fl.Block.find(bs, f) == Some{Fl.Block{f, w, Len(vs), c}} : Maybe<&2, Fl.Block>}}
      enter.got(bs, gs, f, w, vs, fs, c, e1, step, Bk.fits.of(f, w, Len(vs), c, Fs.Room.most(), Bk.name.fits(f0, f, w, Len(vs), c, Fs.Room.most(), ef, fits)), (%ef : Fo.Got(bs, Nt.Fun.find(gs, f), Fl.Block{_, w, Len(vs), c}); got(Fl.Block{f0, w, Len(vs), c})(eb)))

def other.named(+bs: Bls(), +gs: Funs(), +f: Nt.Fn, got: @+x: Fl.Block -> @+g: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>} -> Fo.Got(bs, Nt.Fun.find(gs, f), x), +w: Fl.Way, +d: Bool, +d2: Bool, +f0: Nt.Fn, +n: Nat, +c: Fl.Code, +ew: {w == Fl.Way.fun{d} : Fl.Way},
  +eb: {Fl.Block.find(bs, f) == Some{Fl.Block{f0, Fl.Way.fun{d2}, n, c}} : Maybe<&2, Fl.Block>}, +no: {Nt.Bool.is_eq(d, d2) == False{} : Bool}, i: Fd.Found(Fl.Block{f0, Fl.Way.fun{d2}, n, c}, f, Fs.Room.most())) -> Other(gs, f, w):
  match i:
    case Tuple{_, +at}:
      +ef = F.at.name(Fl.Block{f0, Fl.Way.fun{d2}, n, c}, f, at)
      (d, (d2, (f, (Fl.Code.room(c), (Sn.Gen.code(E.Way.gen(Fl.Way.fun{d2}, n, c)), (ew, (no, Bk.other.found(bs, gs, f, f, d2, n, c, (%ef : Fo.Got(bs, Nt.Fun.find(gs, f), Fl.Block{_, Fl.Way.fun{d2}, n, c}); got(Fl.Block{f0, Fl.Way.fun{d2}, n, c})(eb))))))))))

def entry.of(+bs: Bls(), +gs: Funs(), +fit: Ss.T(Fd.Fit(bs, Fs.Room.most())), +f: Nt.Fn, got: @+x: Fl.Block -> @+g: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>} -> Fo.Got(bs, Nt.Fun.find(gs, f), x), +w: Fl.Way, +vs: Fl.Val, +fs: Fms(), i: Fd.View(w, Fl.Block.find(bs, f), vs, fs)) -> Entry(bs, gs, f, w, vs, fs):
  match i:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{Tuple{+d, Tuple{+d2, Tuple{+f0, Tuple{+n, Tuple{+c, Tuple{+ew, Tuple{+eb, Tuple{+no, _}}}}}}}}}}:
      Inr{Inl{other.named(bs, gs, f, got, w, d, d2, f0, n, c, ew, eb, no, Fd.found(bs, f, Fl.Block{f0, Fl.Way.fun{d2}, n, c}, Fs.Room.most(), fit, eb))}}
    case Inr{Inr{Tuple{+f0, Tuple{+c, Tuple{+eb, +step}}}}}:
      Inr{Inr{enter.named(bs, gs, f, got, w, vs, fs, f0, c, eb, step, Fd.found(bs, f, Fl.Block{f0, w, Len(vs), c}, Fs.Room.most(), fit, eb))}}

# FACT. got: gs has the function of each block of bs that is asked for
def entry(+bs: Bls(), +gs: Funs(), +fit: Ss.T(Fd.Fit(bs, Fs.Room.most())), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Fms(), got: @+x: Fl.Block -> @+g: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>} -> Fo.Got(bs, Nt.Fun.find(gs, f), x)) -> Entry(bs, gs, f, w, vs, fs):
  entry.of(bs, gs, fit, f, got, w, vs, fs, Fd.view(w, Fl.Block.find(bs, f), vs, fs))

# With the other kind of argument
# -------------------------------

def trap.at(+gs: Funs(), +f: Nt.Fn, +d: Bool, +d2: Bool, +f0: Nt.Fn, +m0: Nat, +c0: Nt.Ins, +vs: Fl.Val, +fs: Fms(), +no: {Nt.Bool.is_eq(d, d2) == False{} : Bool}, +found: {Nt.Fun.find(gs, f) == Some{Sl.Fun.of(m0, f0, Sl.Fun.words(d2), c0)} : Maybe<&2, Nt.Fun>},
  o: Ss.Go, +n: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, suits: Ss.T(Ss.Go.suits(o, Ss.Call.block{f, Fl.Way.fun{d}, vs, fs})), +len: {Nv.Wds.length(ws) == Sl.Fun.words(d) : Nat}) -> {Ss.Go.run(n, o, ws, s, gs) == Nt.Res.trap{} : Nt.Res}:
  match o:
    case Ss.Go.jump{+g}:
      K.ff({Ss.Go.run(n, Ss.Go.jump{g}, ws, s, gs) == Nt.Res.trap{} : Nt.Res}, suits)
    case Ss.Go.goto{+w0}:
      Bk.trap.of(m0, n, w0, f, f0, Sl.Fun.words(d2), c0, ws, s, gs, names, found, (%Equal.sym(Nat, Nv.Wds.length(ws), Sl.Fun.words(d), len) : {Nat.is_eq(Sl.Fun.words(d2), _) == False{} : Bool}; Bk.words.not(d, d2, no)))

# FACT
def trap(+gs: Funs(), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Fms(), t: Other(gs, f, w), +o: Ss.Go, +n: Nat, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, Ss.Call.block{f, w, vs, fs})),
  +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +way: Ss.T(Ss.Way.suits(w, vs)), +all: Ss.Here.all(h, Re.Block.trees(w, f, vs, fs), ws)) -> {Ss.Go.run(n, o, ws, Ss.Here.state(h), gs) == Nt.Res.trap{} : Nt.Res}:
  match t:
    case Tuple{+d, Tuple{+d2, Tuple{+f0, Tuple{+m0, Tuple{+c0, Tuple{+ew, Tuple{+no, +found}}}}}}}:
      trap.at(gs, f, d, d2, f0, m0, c0, vs, fs, no, found, o, n, ws, Ss.Here.state(h), names, (%ew : Ss.T(Ss.Go.suits(o, Ss.Call.block{f, _, vs, fs})); suits),
        (%ew : {Nv.Wds.length(ws) == E.Way.words(_, Len(vs)) : Nat}; E.count(w, vs, h, fs, f, ws, good, way, all)))
