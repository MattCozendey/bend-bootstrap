# selection: a call of a block does what Flow does
# ================================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flow/proof.bend as Fp
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./find.bend as F
import ./valid_fun.bend as Vf
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_entry.bend as E
import ./sim_begin.bend as B
import ./sim_found.bend as Fd
import ./sim_code.bend as C

# The function of a block
# -----------------------

def gen.of(g: Sl.Gen, +f: Nt.Fn, +n: Nat) -> {Sl.Gen.fun(g, f, n) == Sl.Fun.of(Vf.Gen.room(g), f, n, Sn.Gen.code(g)) : Nt.Fun}:
  match g:
    case Sl.Gen{_, _}:
      {==}

# the function of the block of the code c
def fun.of(+f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code) -> {Sl.Block.fun(Fl.Block{f, w, n, c}) == Sl.Fun.of(Fl.Code.room(c), f, E.Way.words(w, n), Sn.Gen.code(E.Way.gen(w, n, c))) : Nt.Fun}:
  %Vf.code.room(c, E.Way.env(w, n), E.Way.frame(w, n), E.Way.words(w, n)) : {Sl.Block.fun(Fl.Block{f, w, n, c}) == Sl.Fun.of(_, f, E.Way.words(w, n), Sn.Gen.code(E.Way.gen(w, n, c))) : Nt.Fun}
  Equal.trans(Nt.Fun, Sl.Block.fun(Fl.Block{f, w, n, c}), Sl.Gen.fun(E.Way.gen(w, n, c), f, E.Way.words(w, n)), Sl.Fun.of(Vf.Gen.room(E.Way.gen(w, n, c)), f, E.Way.words(w, n), Sn.Gen.code(E.Way.gen(w, n, c))),
    E.block.fun(f, w, n, c), gen.of(E.Way.gen(w, n, c), f, E.Way.words(w, n)))

def most() -> {Fs.Room.most() == Gc.Ask.most() : U32}:
  {==}

# what a block asks for, the collector grants
def small(+c: Fl.Code, h: Ss.T(Fl.Code.fits(c, U32.to_nat(Fs.Room.most())))) -> Gc.Le(Fl.Code.room(c), U32.to_nat(Gc.Ask.most())):
  %most() : Gc.Le(Fl.Code.room(c), U32.to_nat(_))
  Fp.code.room(c, U32.to_nat(Fs.Room.most()), h)

# The call
# --------

def fine.layout(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps})) -> Gc.Layout.fine(y):
  match fine:
    case Tuple{a, _}:
      a

def fine.named(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps})) -> F.Named(st, ps):
  match fine:
    case Tuple{_, Tuple{a, _}}:
      a

def fine.fit(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps})) -> Ss.T(Fd.Fit(Fs.Prog.blocks(Fs.Prog{st, ps}), Fs.Room.most())):
  match fine:
    case Tuple{_, Tuple{_, ok}}:
      Fd.fit.prog(st, ps, ok)

def found.fun(+f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +fs: List<&2, Nt.Fun>, found: {Nt.Fun.find(fs, f) == Some{Sl.Block.fun(Fl.Block{f, w, n, c})} : Maybe<&2, Nt.Fun>}) ->
  {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(Fl.Code.room(c), f, E.Way.words(w, n), Sn.Gen.code(E.Way.gen(w, n, c)))} : Maybe<&2, Nt.Fun>}:
  %fun.of(f, w, n, c) : {Nt.Fun.find(fs, f) == Some{_} : Maybe<&2, Nt.Fun>}
  found

# the block f0 starts: f0 is f, and its code runs as code.sim says
def block.runs(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +n: Nat, +o: Ss.Go, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +gf: Ss.T(Re.Frames.are_good(fs)), +suits: Ss.T(Ss.Way.suits(w, vs)), +holds: Gc.Holds.all(Re.Block.trees(w, f, vs, fs), m, new, old, ws), +c: Fl.Code, +fits: Ss.T(Fl.Way.fits(w, Fl.Val.length(vs)) && Fl.Code.fits(c, U32.to_nat(Fs.Room.most()))), found: {Nt.Fun.find(F.Prog.funs(y, st, ps), f) == Some{Sl.Block.fun(Fl.Block{f, w, Fl.Val.length(vs), c})} : Maybe<&2, Nt.Fun>},
  asks: Gc.Lim.asks(q, Re.Block.trees(w, f, vs, fs), Fl.Code.room(c))) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Fl.Step.next{Fl.State{c, vs, fs}}, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  +n0 = E.Way.words(w, Fl.Val.length(vs))
  +c0 = Sn.Gen.code(E.Way.gen(w, Fl.Val.length(vs), c))
  +found2 = found.fun(f, w, Fl.Val.length(vs), c, F.Prog.funs(y, st, ps), found)
  +len = E.count(w, vs, Ss.Here{m, r, g, new, old}, fs, f, ws, good, suits, holds)
  %Equal.sym(Nt.Res, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)), Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)), B.go.run(Fl.Code.room(c), o, n, f, names, n0, c0, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps), found2, len)) : Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Fl.Step.next{Fl.State{c, vs, fs}}, _)
  B.begin(Fl.Code.room(c), n, y, q, max, st, ps, fine.layout(y, q, max, st, ps, fine), m, r, g, new, old, live, f, n0, E.few(w, Fl.Val.length(vs), K.and.l(Fl.Way.fits(w, Fl.Val.length(vs)), Fl.Code.fits(c, U32.to_nat(Fs.Room.most())), fits)), small(c, K.and.r(Fl.Way.fits(w, Fl.Val.length(vs)), Fl.Code.fits(c, U32.to_nat(Fs.Room.most())), fits)), c0, found2, ws, len, Re.Block.trees(w, f, vs, fs), holds, asks, Fl.Step.next{Fl.State{c, vs, fs}},
    +p => +h2 => +ws2 => live2 => space2 => all2 => len2 => C.code.sim(c, U32.to_nat(Fs.Room.most()), Ss.Fix{y, q, max, st, ps}, fine, p, K.and.r(Fl.Way.fits(w, Fl.Val.length(vs)), Fl.Code.fits(c, U32.to_nat(Fs.Room.most())), fits),
      Sp.Pt{E.Way.env(w, Fl.Val.length(vs)), E.Way.frame(w, Fl.Val.length(vs)), n0, ws2, h2, vs, fs}, E.start(w, vs, Ss.Fix{y, q, max, st, ps}, Fl.Code.room(c), h2, live2, space2, fs, gf, f, ws2, good, suits, all2)))
