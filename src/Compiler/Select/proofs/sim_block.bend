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

# a lemma of its own, for a variable m: Bend counts when it compares two types with a large number
def room.le(+c: Fl.Code, +m: Nat, h: Ss.T(Fl.Code.fits(c, m))) -> Gc.Le(Fl.Code.room(c), m):
  Fp.code.room(c, m, h)

# what a block asks for, the collector grants
def small(+c: Fl.Code, h: Ss.T(Fl.Code.fits(c, U32.to_nat(Fs.Room.most())))) -> Gc.Le(Fl.Code.room(c), U32.to_nat(Gc.Ask.most())):
  %most() : Gc.Le(Fl.Code.room(c), U32.to_nat(_))
  room.le(c, U32.to_nat(Fs.Room.most()), h)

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

def found.fun.of(+f: Nt.Fn, +f0: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +fs: List<&2, Nt.Fun>, found: {Nt.Fun.find(fs, f) == Some{Sl.Block.fun(Fl.Block{f0, w, n, c})} : Maybe<&2, Nt.Fun>}) ->
  {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(Fl.Code.room(c), f0, E.Way.words(w, n), Sn.Gen.code(E.Way.gen(w, n, c)))} : Maybe<&2, Nt.Fun>}:
  %fun.of(f0, w, n, c) : {Nt.Fun.find(fs, f) == Some{_} : Maybe<&2, Nt.Fun>}
  found

# for a variable m, since Bend would count
def fits.of(+f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +m: U32, h: Ss.T(Fl.Block.fits(Fl.Block{f, w, n, c}, m))) -> Ss.T(Fl.Way.fits(w, n) && Fl.Code.fits(c, U32.to_nat(m))):
  h

def name.fits(+f0: Nt.Fn, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +m: U32, ef: {f0 == f : Nt.Fn}, h: Ss.T(Fl.Block.fits(Fl.Block{f0, w, n, c}, m))) -> Ss.T(Fl.Block.fits(Fl.Block{f, w, n, c}, m)):
  %ef : Ss.T(Fl.Block.fits(Fl.Block{_, w, n, c}, m))
  h

# what a call asks for is the room of the block
def asks.of(+q: Gc.Lim, +xs: Gc.Tree, +b: Maybe<&2, Fl.Block>, +b0: Fl.Block, e: {b == Some{b0} : Maybe<&2, Fl.Block>}, h: Gc.Lim.asks(q, xs, Ss.Find.room(b))) -> Gc.Lim.asks(q, xs, Fs.Block.room(b0)):
  %e : Gc.Lim.asks(q, xs, Ss.Find.room(_))
  h

def found.fun(+f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +fs: List<&2, Nt.Fun>, found: {Nt.Fun.find(fs, f) == Some{Sl.Block.fun(Fl.Block{f, w, n, c})} : Maybe<&2, Nt.Fun>}) ->
  {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(Fl.Code.room(c), f, E.Way.words(w, n), Sn.Gen.code(E.Way.gen(w, n, c)))} : Maybe<&2, Nt.Fun>}:
  %fun.of(f, w, n, c) : {Nt.Fun.find(fs, f) == Some{_} : Maybe<&2, Nt.Fun>}
  found

# the block f0 starts: f0 is f, and its code runs as code.sim says
def block.runs(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +tight: Gc.Regs.room(r, 0n), +n: Nat, +o: Ss.Go, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +gf: Ss.T(Re.Frames.are_good(fs)), +suits: Ss.T(Ss.Way.suits(w, vs)), +holds: Gc.Holds.all(Re.Block.trees(w, f, vs, fs), m, new, old, ws), +c: Fl.Code, +fits: Ss.T(Fl.Way.fits(w, Fl.Val.length(vs)) && Fl.Code.fits(c, U32.to_nat(Fs.Room.most()))), found: {Nt.Fun.find(F.Prog.funs(y, st, ps), f) == Some{Sl.Block.fun(Fl.Block{f, w, Fl.Val.length(vs), c})} : Maybe<&2, Nt.Fun>},
  asks: Gc.Lim.asks(q, Re.Block.trees(w, f, vs, fs), Fl.Code.room(c))) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Fl.Step.next{Fl.State{c, vs, fs}}, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  +n0 = E.Way.words(w, Fl.Val.length(vs))
  +c0 = Sn.Gen.code(E.Way.gen(w, Fl.Val.length(vs), c))
  +found2 = found.fun(f, w, Fl.Val.length(vs), c, F.Prog.funs(y, st, ps), found)
  +len = E.count(w, vs, Ss.Here{m, r, g, new, old}, fs, f, ws, good, suits, holds)
  %Equal.sym(Nt.Res, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)), Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)), B.go.run(Fl.Code.room(c), o, n, f, names, n0, c0, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps), found2, len)) : Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Fl.Step.next{Fl.State{c, vs, fs}}, _)
  B.begin(Fl.Code.room(c), n, y, q, max, st, ps, fine.layout(y, q, max, st, ps, fine), m, r, g, new, old, live, f, n0, E.few(w, Fl.Val.length(vs), C.and.l(Fl.Way.fits(w, Fl.Val.length(vs)), Fl.Code.fits(c, U32.to_nat(Fs.Room.most())), fits)), small(c, C.and.r(Fl.Way.fits(w, Fl.Val.length(vs)), Fl.Code.fits(c, U32.to_nat(Fs.Room.most())), fits)), c0, found2, ws, len, Re.Block.trees(w, f, vs, fs), holds, asks, Fl.Step.next{Fl.State{c, vs, fs}}, tight,
    +p => +h2 => +ws2 => live2 => space2 => all2 => len2 => C.code.sim(c, U32.to_nat(Fs.Room.most()), Ss.Fix{y, q, max, st, ps}, fine, p, C.and.r(Fl.Way.fits(w, Fl.Val.length(vs)), Fl.Code.fits(c, U32.to_nat(Fs.Room.most())), fits),
      Sp.Pt{E.Way.env(w, Fl.Val.length(vs)), E.Way.frame(w, Fl.Val.length(vs)), n0, ws2, h2, vs, fs}, E.start(w, vs, Ss.Fix{y, q, max, st, ps}, Fl.Code.room(c), h2, live2, space2, fs, gf, f, ws2, good, suits, all2)))

def block.named(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +tight: Gc.Regs.room(r, 0n), +n: Nat, +o: Ss.Go, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +gf: Ss.T(Re.Frames.are_good(fs)), +suits: Ss.T(Ss.Way.suits(w, vs)), +holds: Gc.Holds.all(Re.Block.trees(w, f, vs, fs), m, new, old, ws), +c: Fl.Code, fits: Ss.T(Fl.Block.fits(Fl.Block{f, w, Fl.Val.length(vs), c}, Fs.Room.most())), +eb: {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == Some{Fl.Block{f, w, Fl.Val.length(vs), c}} : Maybe<&2, Fl.Block>}, asks: Ss.Call.asks(Ss.Fix{y, q, max, st, ps}, Ss.Call.block{f, w, vs, fs})) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Fl.Step.next{Fl.State{c, vs, fs}}, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  block.runs(y, q, max, st, ps, fine, m, r, g, new, old, live, tight, n, o, f, names, w, vs, fs, ws, good, gf, suits, holds, c, fits.of(f, w, Fl.Val.length(vs), c, Fs.Room.most(), fits), F.found(y, st, ps, fine.named(y, q, max, st, ps, fine), f, Fl.Block{f, w, Fl.Val.length(vs), c}, eb),
    asks.of(q, Re.Block.trees(w, f, vs, fs), Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), Fl.Block{f, w, Fl.Val.length(vs), c}, eb, asks))

# the name of the block is the one that was looked for
def block.goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +tight: Gc.Regs.room(r, 0n), +n: Nat, +o: Ss.Go, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +gf: Ss.T(Re.Frames.are_good(fs)), +suits: Ss.T(Ss.Way.suits(w, vs)), +holds: Gc.Holds.all(Re.Block.trees(w, f, vs, fs), m, new, old, ws), +f0: Nt.Fn, +c: Fl.Code, +eb: {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == Some{Fl.Block{f0, w, Fl.Val.length(vs), c}} : Maybe<&2, Fl.Block>}, asks: Ss.Call.asks(Ss.Fix{y, q, max, st, ps}, Ss.Call.block{f, w, vs, fs}), i: Fd.Found(Fl.Block{f0, w, Fl.Val.length(vs), c}, f, Fs.Room.most())) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Fl.Step.next{Fl.State{c, vs, fs}}, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  match i:
    case Tuple{+fits, +at}:
      +ef = F.at.name(Fl.Block{f0, w, Fl.Val.length(vs), c}, f, at)
      block.named(y, q, max, st, ps, fine, m, r, g, new, old, live, tight, n, o, f, names, w, vs, fs, ws, good, gf, suits, holds, c, name.fits(f0, f, w, Fl.Val.length(vs), c, Fs.Room.most(), ef, fits), (%ef : {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == Some{Fl.Block{_, w, Fl.Val.length(vs), c}} : Maybe<&2, Fl.Block>}; eb), asks)

# A function that is called with the other kind of argument
# ---------------------------------------------------------

def words.not(d: Bool, d2: Bool, no: {Nt.Bool.is_eq(d, d2) == False{} : Bool}) -> {Nat.is_eq(Sl.Fun.words(d2), Sl.Fun.words(d)) == False{} : Bool}:
  match d d2:
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} True{}:
      K.ft({True{} == False{} : Bool}, no)
    case False{} False{}:
      K.ft({True{} == False{} : Bool}, no)

# a call by a word, with a wrong number of words, traps
def trap.of(m0: Nat, +n: Nat, +w0: Nt.Wd, +f: Nt.Fn, +f0: Nt.Fn, +n0: Nat, +c0: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +fn: {Nt.Wd.fn(w0) == Some{f} : Maybe<&2, Nt.Fn>}, +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(m0, f0, n0, c0)} : Maybe<&2, Nt.Fun>},
  +no: {Nat.is_eq(n0, List.length(&2, Nt.Wd, ws)) == False{} : Bool}) -> {Gc.Wd.run(n, w0, ws, s, fs) == Nt.Res.trap{} : Nt.Res}:
  match m0:
    case 0n:
      %Equal.sym(Maybe<&2, Nt.Fn>, Nt.Wd.fn(w0), Some{f}, fn) : {Nt.Res.goto(Nt.Fun.named(fs, _), List.length(&2, Nt.Wd, ws), c => Nt.Ins.run(n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Sl.Fun.of(0n, f0, n0, c0)}, found) : {Nt.Res.goto(_, List.length(&2, Nt.Wd, ws), c => Nt.Ins.run(n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n0, List.length(&2, Nt.Wd, ws)), False{}, no) : {Nt.Res.goto.if(_, c0, c => Nt.Ins.run(n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
      {==}
    case 1n+(+a):
      %Equal.sym(Maybe<&2, Nt.Fn>, Nt.Wd.fn(w0), Some{f}, fn) : {Nt.Res.goto(Nt.Fun.named(fs, _), List.length(&2, Nt.Wd, ws), c => Nt.Ins.run(n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Sl.Fun.of(1n+a, f0, n0, c0)}, found) : {Nt.Res.goto(_, List.length(&2, Nt.Wd, ws), c => Nt.Ins.run(n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n0, List.length(&2, Nt.Wd, ws)), False{}, no) : {Nt.Res.goto.if(_, B.Head.ins(a, f0, n0, c0), c => Nt.Ins.run(n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
      {==}

def block.other(o: Ss.Go, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +n: Nat, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +d: Bool, +d2: Bool, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +way: Ss.T(Ss.Way.suits(Fl.Way.fun{d}, vs)),
  +holds: Gc.Holds.all(Re.Block.trees(Fl.Way.fun{d}, f, vs, fs), m, new, old, ws), suits: Ss.T(Ss.Go.suits(o, Ss.Call.block{f, Fl.Way.fun{d}, vs, fs})), +f0: Nt.Fn, +n1: Nat, +c: Fl.Code, +eb: {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == Some{Fl.Block{f0, Fl.Way.fun{d2}, n1, c}} : Maybe<&2, Fl.Block>}, +no: {Nt.Bool.is_eq(d, d2) == False{} : Bool}, step: {Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.block{f, Fl.Way.fun{d}, vs, fs}) == Fl.Step.stuck{} : Fl.Step}) ->
  Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.block{f, Fl.Way.fun{d}, vs, fs}), Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  match o:
    case Ss.Go.jump{+f1}:
      K.ff(Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.block{f, Fl.Way.fun{d}, vs, fs}), Ss.Go.run(n, Ss.Go.jump{f1}, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))), suits)
    case Ss.Go.goto{+w0}:
      Inr{Inl{((0n, step), Inr{trap.of(Fl.Code.room(c), n, w0, f, f0, Sl.Fun.words(d2), Sn.Gen.code(E.Way.gen(Fl.Way.fun{d2}, n1, c)), ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps), names,
        found.fun.of(f, f0, Fl.Way.fun{d2}, n1, c, F.Prog.funs(y, st, ps), F.found(y, st, ps, fine.named(y, q, max, st, ps, fine), f, Fl.Block{f0, Fl.Way.fun{d2}, n1, c}, eb)),
        (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws), Sl.Fun.words(d), E.count(Fl.Way.fun{d}, vs, Ss.Here{m, r, g, new, old}, fs, f, ws, good, way, holds)) : {Nat.is_eq(Sl.Fun.words(d2), _) == False{} : Bool}; words.not(d, d2, no)))})}}

def other.eq(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +n: Nat, +o: Ss.Go, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +way: Ss.T(Ss.Way.suits(w, vs)), +holds: Gc.Holds.all(Re.Block.trees(w, f, vs, fs), m, new, old, ws),
  +suits: Ss.T(Ss.Go.suits(o, Ss.Call.block{f, w, vs, fs})), +d: Bool, +d2: Bool, +f0: Nt.Fn, +n1: Nat, +c: Fl.Code, +ew: {w == Fl.Way.fun{d} : Fl.Way}, +eb: {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == Some{Fl.Block{f0, Fl.Way.fun{d2}, n1, c}} : Maybe<&2, Fl.Block>}, +no: {Nt.Bool.is_eq(d, d2) == False{} : Bool},
  +step: {Ss.Block.step(w, Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), vs, fs) == Fl.Step.stuck{} : Fl.Step}) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.block{f, w, vs, fs}), Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  %Equal.sym(Fl.Way, w, Fl.Way.fun{d}, ew) : Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.block{f, _, vs, fs}), Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)))
  block.other(o, y, q, max, st, ps, fine, m, r, g, new, old, n, f, names, d, d2, vs, fs, ws, good, (%ew : Ss.T(Ss.Way.suits(_, vs)); way), (%ew : Gc.Holds.all(Re.Block.trees(_, f, vs, fs), m, new, old, ws); holds),
    (%ew : Ss.T(Ss.Go.suits(o, Ss.Call.block{f, _, vs, fs})); suits), f0, n1, c, eb, no, (%ew : {Ss.Block.step(_, Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), vs, fs) == Fl.Step.stuck{} : Fl.Step}; step))

def block.by(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +tight: Gc.Regs.room(r, 0n), +n: Nat, +o: Ss.Go, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +gf: Ss.T(Re.Frames.are_good(fs)), +suits: Ss.T(Ss.Way.suits(w, vs)), +holds: Gc.Holds.all(Re.Block.trees(w, f, vs, fs), m, new, old, ws), +goes: Ss.T(Ss.Go.suits(o, Ss.Call.block{f, w, vs, fs})), asks: Ss.Call.asks(Ss.Fix{y, q, max, st, ps}, Ss.Call.block{f, w, vs, fs}), i: Fd.View(w, Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), vs, fs)) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.block{f, w, vs, fs}), Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  match i:
    case Inl{e}:
      Inl{(0n, e)}
    case Inr{Inl{Tuple{+d, Tuple{+d2, Tuple{+f0, Tuple{+n1, Tuple{+c, Tuple{ew, Tuple{eb, Tuple{no, step}}}}}}}}}}:
      other.eq(y, q, max, st, ps, fine, m, r, g, new, old, n, o, f, names, w, vs, fs, ws, good, suits, holds, goes, d, d2, f0, n1, c, ew, eb, no, step)
    case Inr{Inr{Tuple{+f0, Tuple{+c, Tuple{+eb, step}}}}}:
      %Equal.sym(Fl.Step, Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.block{f, w, vs, fs}), Fl.Step.next{Fl.State{c, vs, fs}}, step) : Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, _, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)))
      block.goes(y, q, max, st, ps, fine, m, r, g, new, old, live, tight, n, o, f, names, w, vs, fs, ws, good, gf, suits, holds, f0, c, eb, asks, Fd.found(Fs.Prog.blocks(Fs.Prog{st, ps}), f, Fl.Block{f0, w, Fl.Val.length(vs), c}, Fs.Room.most(), fine.fit(y, q, max, st, ps, fine), eb))

def block.all(x: Ss.Fix, h: Ss.Here, +fine: Ss.Fix.fine(x), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs)), +live: Ss.Here.tight(x, h), +ws: List<&2, Nt.Wd>, +holds: Ss.Here.all(h, Ss.Call.trees(Ss.Call.block{f, w, vs, fs}), ws),
  +asks: Ss.Call.asks(x, Ss.Call.block{f, w, vs, fs}), +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, Ss.Call.block{f, w, vs, fs})), +n: Nat) ->
  Ss.Ends(x, Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), 3n, n, Ss.Call.step(Ss.Fix.bs(x), Ss.Call.block{f, w, vs, fs}), Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      block.by(y, q, max, st, ps, fine, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, Sh.tight.live(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, live)), Sh.tight.room(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, live), n, o, f, names, w, vs, fs, ws, K.and.r(Ss.Way.suits(w, vs), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good)), K.and.r(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good), K.and.l(Ss.Way.suits(w, vs), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good)), holds, suits, asks,
        Fd.view(w, Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), vs, fs))

def Ss.block(x, fine, f, w, vs, fs, good, h, live, ws, holds, asks, o, names, suits, n):
  block.all(x, h, fine, f, w, vs, fs, good, live, ws, holds, asks, o, names, suits, n)
