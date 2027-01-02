# selection: a call of a block does what Flow does
# ================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flow/proof.bend as Fp
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./find.bend as F
import ./valid_fun.bend as Vf
import ./rel.bend as Re
import ./rel_pure.bend as Rp
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_entry.bend as E
import ./sim_begin.bend as B
import ./sim_found.bend as Fd
import ./sim_code.bend as C
import ./walk_start.bend as Wk
import ./walks.bend as Ws
import ./found.bend as Fo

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

def max.same(a: Nat) -> {Nat.max(a, a) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.max(p, p), p, max.same(p))

# the function of Array.new
def fast.of(+f: Nt.Fn, +n: Nat, +c: Fl.Code) -> {Sl.Fun.fast(Fl.Block{f, Fl.Way.run{}, n, c}) == Sl.Fun.of(Fl.Code.room(c), f, E.Way.words(Fl.Way.run{}, n), Sl.New.fast(Wk.Slow(c, n, 1n+n), Wk.Slow(c, n, 2n+n))) : Nt.Fun}:
  +env = Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{}))
  +a = {Sl.Code.gen(c, env, Nt.Exp.loc{n}, 1n+n) : Sl.Gen}
  +b = {Sl.Code.gen(c, env, Nt.Exp.loc{n}, 2n+n) : Sl.Gen}
  +ab = {Sl.Gen.or(a, b, i => j => Sl.New.fast(i, j)) : Sl.Gen}
  %Sn.code.or(a, b, i => j => Sl.New.fast(i, j)) : {Sl.Gen.fun(ab, f, 1n+n) == Sl.Fun.of(Fl.Code.room(c), f, 1n+n, _) : Nt.Fun}
  %max.same(Fl.Code.room(c)) : {Sl.Gen.fun(ab, f, 1n+n) == Sl.Fun.of(_, f, 1n+n, Sn.Gen.code(ab)) : Nt.Fun}
  %Vf.room.or(a, b, i => j => Sl.New.fast(i, j), Fl.Code.room(c), Fl.Code.room(c), Vf.code.room(c, env, Nt.Exp.loc{n}, 1n+n), Vf.code.room(c, env, Nt.Exp.loc{n}, 2n+n)) : {Sl.Gen.fun(ab, f, 1n+n) == Sl.Fun.of(_, f, 1n+n, Sn.Gen.code(ab)) : Nt.Fun}
  gen.of(ab, f, 1n+n)

# the block f0 starts: f0 is f, and the code c0 of its function runs as body says
def block.runs(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +tight: Gc.Regs.room(r, 0n), +n: Nat, +o: Ss.Go, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +gf: Ss.T(Re.Frames.are_good(fs)), +suits: Ss.T(Ss.Way.suits(w, vs)), +holds: Ah.Holds.all(Re.Block.trees(w, f, vs, fs), m, new, old, ws), +c: Fl.Code, +fits: Ss.T(Fl.Way.fits(w, Fl.Val.length(vs)) && Fl.Code.fits(c, U32.to_nat(Fs.Room.most()))), +c0: Nt.Ins, +found2: {Nt.Fun.find(F.Prog.funs(y, st, ps), f) == Some{Sl.Fun.of(Fl.Code.room(c), f, E.Way.words(w, Fl.Val.length(vs)), c0)} : Maybe<&2, Nt.Fun>}, asks: Gc.Lim.asks(q, Re.Block.trees(w, f, vs, fs), Fl.Code.room(c)),
  body: @+p: Nat -> @+h2: Ss.Here -> @+ws2: List<&2, Nt.Wd> -> Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h2) -> Ss.Here.room(h2, Fl.Code.room(c)) -> Ss.Here.all(h2, Re.Block.trees(w, f, vs, fs), ws2) -> {List.length(&2, Nt.Wd, ws2) == E.Way.words(w, Fl.Val.length(vs)) : Nat} -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, Fl.Step.next{Fl.State{c, vs, fs}}, Nt.Ins.run(p, c0, ws2, Ss.Here.state(h2), F.Prog.funs(y, st, ps)))) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Fl.Step.next{Fl.State{c, vs, fs}}, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  +n0 = E.Way.words(w, Fl.Val.length(vs))
  +len = E.count(w, vs, Ss.Here{m, r, g, new, old}, fs, f, ws, good, suits, holds)
  %Equal.sym(Nt.Res, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)), Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)), B.go.run(Fl.Code.room(c), o, n, f, names, n0, c0, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps), found2, len)) : Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Fl.Step.next{Fl.State{c, vs, fs}}, _)
  B.begin(Fl.Code.room(c), n, y, q, max, st, ps, fine.layout(y, q, max, st, ps, fine), m, r, g, new, old, live, flats, f, n0, E.few(w, Fl.Val.length(vs), C.and.l(Fl.Way.fits(w, Fl.Val.length(vs)), Fl.Code.fits(c, U32.to_nat(Fs.Room.most())), fits)), (%{{==} : {Fs.Room.most() == Gc.Ask.most() : U32}} : Gc.Le(Fl.Code.room(c), U32.to_nat(_)); Fp.code.room(c, U32.to_nat(Fs.Room.most()), C.and.r(Fl.Way.fits(w, Fl.Val.length(vs)), Fl.Code.fits(c, U32.to_nat(Fs.Room.most())), fits))), c0, found2, ws, len, Re.Block.trees(w, f, vs, fs), Rp.block(w, f, vs, fs), holds, asks, Fl.Step.next{Fl.State{c, vs, fs}}, tight, body)

# the functions of the program: a fact of its own, since Bend compares them one by one
def funs.eq(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}) == F.Prog.funs(y, st, ps) : List<&2, Nt.Fun>}:
  K.heads.eq(Nt.Fun, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), F.Prog.funs(y, st, ps), {==})

def start.way(+t: Ws.New, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, e: {Fl.Block{f, w, n, c} == Ws.Start(t) : Fl.Block}) -> {w == Fl.Way.run{} : Fl.Way}:
  Equal.trans(Fl.Way, w, Wk.Block.way(Ws.Start(t)), Fl.Way.run{}, Equal.cong(Fl.Block, Fl.Way, Wk.Block.way, Fl.Block{f, w, n, c}, Ws.Start(t), e), {\{Ws.New: _ => _ => _ => _ => {==}; \{}} : @t2: Ws.New -> {Wk.Block.way(Ws.Start(t2)) == Fl.Way.run{} : Fl.Way}}(t))

def block.named(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +tight: Gc.Regs.room(r, 0n), +n: Nat, +o: Ss.Go, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +gf: Ss.T(Re.Frames.are_good(fs)), +suits: Ss.T(Ss.Way.suits(w, vs)), +holds: Ah.Holds.all(Re.Block.trees(w, f, vs, fs), m, new, old, ws), +c: Fl.Code, +fits: Ss.T(Fl.Block.fits(Fl.Block{f, w, Fl.Val.length(vs), c}, Fs.Room.most())), +eb: {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == Some{Fl.Block{f, w, Fl.Val.length(vs), c}} : Maybe<&2, Fl.Block>}, asks: Ss.Call.asks(Ss.Fix{y, q, max, st, ps}, Ss.Call.block{f, w, vs, fs})) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Fl.Step.next{Fl.State{c, vs, fs}}, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  {\{Tuple: _ => \{Tuple: +e => \{Inl: eu => block.runs(y, q, max, st, ps, fine, m, r, g, new, old, live, flats, tight, n, o, f, names, w, vs, fs, ws, good, gf, suits, holds, c, fits, Sn.Gen.code(E.Way.gen(w, Fl.Val.length(vs), c)), (%fun.of(f, w, Fl.Val.length(vs), c) : {Nt.Fun.find(F.Prog.funs(y, st, ps), f) == Some{_} : Maybe<&2, Nt.Fun>}; (%eu : {Nt.Fun.find(F.Prog.funs(y, st, ps), f) == Some{_} : Maybe<&2, Nt.Fun>}; e)), (%eb : Gc.Lim.asks(q, Re.Block.trees(w, f, vs, fs), Ss.Find.room(_)); asks), +p => +h2 => +ws2 => live2 => space2 => all2 => _ => (%funs.eq(y, q, max, st, ps) : Ss.Ends(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, Fl.Step.next{Fl.State{c, vs, fs}}, Nt.Ins.run(p, Sn.Gen.code(E.Way.gen(w, Fl.Val.length(vs), c)), ws2, Ss.Here.state(h2), _)); C.code.sim(c, U32.to_nat(Fs.Room.most()), Ss.Fix{y, q, max, st, ps}, fine, p, C.and.r(Fl.Way.fits(w, Fl.Val.length(vs)), Fl.Code.fits(c, U32.to_nat(Fs.Room.most())), fits), Sp.Pt{E.Way.env(w, Fl.Val.length(vs)), E.Way.frame(w, Fl.Val.length(vs)), E.Way.words(w, Fl.Val.length(vs)), ws2, h2, vs, fs}, E.start(w, vs, Ss.Fix{y, q, max, st, ps}, Fl.Code.room(c), h2, live2, space2, fs, gf, f, ws2, good, suits, all2)))); \{Inr: \{Tuple: +t => \{Tuple: +blks => \{Tuple: +eb2 => eu => block.runs(y, q, max, st, ps, fine, m, r, g, new, old, live, flats, tight, n, o, f, names, Fl.Way.run{}, vs, fs, ws, good, gf, (%start.way(t, f, w, Fl.Val.length(vs), c, eb2) : Ss.T(Ss.Way.suits(_, vs)); suits), (%start.way(t, f, w, Fl.Val.length(vs), c, eb2) : Ah.Holds.all(Re.Block.trees(_, f, vs, fs), m, new, old, ws); holds), c, (%start.way(t, f, w, Fl.Val.length(vs), c, eb2) : Ss.T(Fl.Way.fits(_, Fl.Val.length(vs)) && Fl.Code.fits(c, U32.to_nat(Fs.Room.most()))); fits), Sl.New.fast(Wk.Slow(c, Fl.Val.length(vs), 1n+Fl.Val.length(vs)), Wk.Slow(c, Fl.Val.length(vs), 2n+Fl.Val.length(vs))), (%fast.of(f, Fl.Val.length(vs), c) : {Nt.Fun.find(F.Prog.funs(y, st, ps), f) == Some{_} : Maybe<&2, Nt.Fun>}; %start.way(t, f, w, Fl.Val.length(vs), c, eb2) : {Nt.Fun.find(F.Prog.funs(y, st, ps), f) == Some{Sl.Fun.fast(Fl.Block{f, _, Fl.Val.length(vs), c})} : Maybe<&2, Nt.Fun>}; (%eu : {Nt.Fun.find(F.Prog.funs(y, st, ps), f) == Some{_} : Maybe<&2, Nt.Fun>}; e)), (%start.way(t, f, w, Fl.Val.length(vs), c, eb2) : Gc.Lim.asks(q, Re.Block.trees(_, f, vs, fs), Fl.Code.room(c)); (%eb : Gc.Lim.asks(q, Re.Block.trees(w, f, vs, fs), Ss.Find.room(_)); asks)), +p2 => +h22 => +ws22 => +live22 => space22 => +all22 => _ => (%funs.eq(y, q, max, st, ps) : Ss.Ends(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p2, Fl.Step.next{Fl.State{c, vs, fs}}, Nt.Ins.run(p2, Sl.New.fast(Wk.Slow(c, Fl.Val.length(vs), 1n+Fl.Val.length(vs)), Wk.Slow(c, Fl.Val.length(vs), 2n+Fl.Val.length(vs))), ws22, Ss.Here.state(h22), _)); Wk.fast(t, Ss.Fix{y, q, max, st, ps}, fine, U32.to_nat(Fs.Room.most()), p2, h22, live22, blks, f, Fl.Val.length(vs), c, (%start.way(t, f, w, Fl.Val.length(vs), c, eb2) : Fo.In(Fs.Prog.blocks(Fs.Prog{st, ps}), Fl.Block{f, _, Fl.Val.length(vs), c}); eb), (%start.way(t, f, w, Fl.Val.length(vs), c, eb2) : {Fl.Block{f, _, Fl.Val.length(vs), c} == Ws.Start(t) : Fl.Block}; eb2), C.and.r(Fl.Way.fits(Fl.Way.run{}, Fl.Val.length(vs)), Fl.Code.fits(c, U32.to_nat(Fs.Room.most())), (%start.way(t, f, w, Fl.Val.length(vs), c, eb2) : Ss.T(Fl.Way.fits(_, Fl.Val.length(vs)) && Fl.Code.fits(c, U32.to_nat(Fs.Room.most()))); fits)), fs, gf, vs, ws22, E.start(Fl.Way.run{}, vs, Ss.Fix{y, q, max, st, ps}, Fl.Code.room(c), h22, live22, space22, fs, gf, f, ws22, good, (%start.way(t, f, w, Fl.Val.length(vs), c, eb2) : Ss.T(Ss.Way.suits(_, vs)); suits), all22), good, {==}, all22))); \{}}; \{}}; \{}}; \{}}}; \{}}; \{}} : @got2: Fo.Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fun.find(F.Prog.funs(y, st, ps), f), Fl.Block{f, w, Fl.Val.length(vs), c}) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Fl.Step.next{Fl.State{c, vs, fs}}, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)))}(Fo.found(y, st, ps, fine.named(y, q, max, st, ps, fine), f, Fl.Block{f, w, Fl.Val.length(vs), c}, eb))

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

def Way.is_run(w: Fl.Way) -> Bool:
  match w:
    case Fl.Way.run{}:
      True{}
    case _:
      False{}

# no function of arrays starts with an argument of its own
def other.found(+bs: List<&2, Fl.Block>, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +f0: Nt.Fn, +d2: Bool, +n1: Nat, +c: Fl.Code, got: Fo.Got(bs, Nt.Fun.find(fs, f), Fl.Block{f0, Fl.Way.fun{d2}, n1, c})) ->
  {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(Fl.Code.room(c), f0, Sl.Fun.words(d2), Sn.Gen.code(E.Way.gen(Fl.Way.fun{d2}, n1, c)))} : Maybe<&2, Nt.Fun>}:
  match got:
    case Tuple{_, Tuple{e, Inl{eu}}}:
      %fun.of(f0, Fl.Way.fun{d2}, n1, c) : {Nt.Fun.find(fs, f) == Some{_} : Maybe<&2, Nt.Fun>}
      (%eu : {Nt.Fun.find(fs, f) == Some{_} : Maybe<&2, Nt.Fun>}; e)
    case Tuple{_, Tuple{_, Inr{Tuple{+t, Tuple{_, Tuple{eb, _}}}}}}:
      K.ff({Nt.Fun.find(fs, f) == Some{Sl.Fun.of(Fl.Code.room(c), f0, Sl.Fun.words(d2), Sn.Gen.code(E.Way.gen(Fl.Way.fun{d2}, n1, c)))} : Maybe<&2, Nt.Fun>}, Equal.cong(Fl.Way, Bool, Way.is_run, Fl.Way.fun{d2}, Fl.Way.run{}, start.way(t, f0, Fl.Way.fun{d2}, n1, c, eb)))

def block.all(x: Ss.Fix, h: Ss.Here, +fine: Ss.Fix.fine(x), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs)), +live: Ss.Here.tight(x, h), +ws: List<&2, Nt.Wd>, +holds: Ss.Here.all(h, Ss.Call.trees(Ss.Call.block{f, w, vs, fs}), ws),
  +asks: Ss.Call.asks(x, Ss.Call.block{f, w, vs, fs}), +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, Ss.Call.block{f, w, vs, fs})), +n: Nat) ->
  Ss.Ends(x, Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), 3n, n, Ss.Call.step(Ss.Fix.bs(x), Ss.Call.block{f, w, vs, fs}), Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      %Equal.sym(List<&2, Nt.Fun>, Ss.Fix.fs(x), F.Prog.funs(y, st, ps), funs.eq(y, q, max, st, ps)) : Ss.Ends(x, Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), 3n, n, Ss.Call.step(Ss.Fix.bs(x), Ss.Call.block{f, w, vs, fs}), Ss.Go.run(n, o, ws, Ss.Here.state(h), _))
      %{{==} : {max == Ss.Fix.max(x) : Nat}} : Ss.Ends(x, Nat.add(3n, Gc.Steps(_)), 3n, n, Ss.Call.step(Ss.Fix.bs(x), Ss.Call.block{f, w, vs, fs}), Ss.Go.run(n, o, ws, Ss.Here.state(h), F.Prog.funs(y, st, ps)))
      %{{==} : {Fs.Prog.blocks(Fs.Prog{st, ps}) == Ss.Fix.bs(x) : List<&2, Fl.Block>}} : Ss.Ends(x, Nat.add(3n, Gc.Steps(max)), 3n, n, Ss.Call.step(_, Ss.Call.block{f, w, vs, fs}), Ss.Go.run(n, o, ws, Ss.Here.state(h), F.Prog.funs(y, st, ps)))
      %{{==} : {Hp.State.of(m, r, g) == Ss.Here.state(h) : Nt.State}} : Ss.Ends(x, Nat.add(3n, Gc.Steps(max)), 3n, n, Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.block{f, w, vs, fs}), Ss.Go.run(n, o, ws, _, F.Prog.funs(y, st, ps)))
      {\{Inl: e => Inl{(0n, e)}; \{Inr: \{Inl: \{Tuple: +d => \{Tuple: +d2 => \{Tuple: +f0 => \{Tuple: +n1 => \{Tuple: +c => \{Tuple: +ew => \{Tuple: eb => \{Tuple: no => step => (%Equal.sym(Fl.Way, w, Fl.Way.fun{d}, ew) : Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.block{f, _, vs, fs}), Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))); {\{Ss.Go.jump: +w2077 => +names2 => suits2 => K.ff(Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.block{f, Fl.Way.fun{d}, vs, fs}), Ss.Go.run(n, Ss.Go.jump{w2077}, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))), suits2); \{Ss.Go.goto: +w0 => +names2 => suits2 => Inr{Inl{((0n, (%ew : {Ss.Block.step(_, Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), vs, fs) == Fl.Step.stuck{} : Fl.Step}; step)), Inr{trap.of(Fl.Code.room(c), n, w0, f, f0, Sl.Fun.words(d2), Sn.Gen.code(E.Way.gen(Fl.Way.fun{d2}, n1, c)), ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps), names2, other.found(Fs.Prog.blocks(Fs.Prog{st, ps}), F.Prog.funs(y, st, ps), f, f0, d2, n1, c, Fo.found(y, st, ps, fine.named(y, q, max, st, ps, fine), f, Fl.Block{f0, Fl.Way.fun{d2}, n1, c}, eb)), (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws), Sl.Fun.words(d), E.count(Fl.Way.fun{d}, vs, Ss.Here{m, r, g, new, old}, fs, f, ws, K.and.r(Ss.Way.suits(w, vs), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good)), (%ew : Ss.T(Ss.Way.suits(_, vs)); K.and.l(Ss.Way.suits(w, vs), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good))), (%ew : Ah.Holds.all(Re.Block.trees(_, f, vs, fs), m, new, old, ws); holds))) : {Nat.is_eq(Sl.Fun.words(d2), _) == False{} : Bool}; {\{True: \{False: no2 => {==}; \{True: no2 => K.ft({True{} == False{} : Bool}, no2); \{}}}; \{False: \{True: no2 => {==}; \{False: no2 => K.ft({True{} == False{} : Bool}, no2); \{}}}; \{}}} : @d3: Bool -> @d22: Bool -> @no2: {Nt.Bool.is_eq(d3, d22) == False{} : Bool} -> {Nat.is_eq(Sl.Fun.words(d22), Sl.Fun.words(d3)) == False{} : Bool}}(d, d2, no)))})}}; \{}}} : @o2: Ss.Go -> @+names2: {Ss.Go.fn(o2) == Some{f} : Maybe<&2, Nt.Fn>} -> @suits2: Ss.T(Ss.Go.suits(o2, Ss.Call.block{f, Fl.Way.fun{d}, vs, fs})) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.block{f, Fl.Way.fun{d}, vs, fs}), Ss.Go.run(n, o2, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)))}(o, names, (%ew : Ss.T(Ss.Go.suits(o, Ss.Call.block{f, _, vs, fs})); suits))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{Inr: \{Tuple: +f0 => \{Tuple: +c => \{Tuple: +eb => step => (%Equal.sym(Fl.Step, Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.block{f, w, vs, fs}), Fl.Step.next{Fl.State{c, vs, fs}}, step) : Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, _, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))); {\{Tuple: +fits => +at => (+ef = F.at.name(Fl.Block{f0, w, Fl.Val.length(vs), c}, f, at); block.named(y, q, max, st, ps, fine, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, Sh.tight.live(x, h, live)), Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, Sh.tight.live(x, h, live)), Sh.tight.room(x, h, live), n, o, f, names, w, vs, fs, ws, K.and.r(Ss.Way.suits(w, vs), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good)), K.and.r(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good), K.and.l(Ss.Way.suits(w, vs), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good)), holds, c, (%ef : Ss.T(Fl.Block.fits(Fl.Block{_, w, Fl.Val.length(vs), c}, Fs.Room.most())); fits), (%ef : {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == Some{Fl.Block{_, w, Fl.Val.length(vs), c}} : Maybe<&2, Fl.Block>}; eb), asks)); \{}} : @i2: Fd.Found(Fl.Block{f0, w, Fl.Val.length(vs), c}, f, Fs.Room.most()) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Fl.Step.next{Fl.State{c, vs, fs}}, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)))}(Fd.found(Fs.Prog.blocks(Fs.Prog{st, ps}), f, Fl.Block{f0, w, Fl.Val.length(vs), c}, Fs.Room.most(), {\{Tuple: _ => \{Tuple: _ => ok => Fd.fit.prog(st, ps, ok); \{}}; \{}} : @fine2: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}) -> Ss.T(Fd.Fit(Fs.Prog.blocks(Fs.Prog{st, ps}), Fs.Room.most()))}(fine), eb))); \{}}; \{}}; \{}}; \{}}}; \{}}} : @i3: Fd.View(w, Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), vs, fs) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.block{f, w, vs, fs}), Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)))}(Fd.view(w, Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), vs, fs))

def Ss.block(x, fine, f, w, vs, fs, good, h, live, ws, holds, asks, o, names, suits, n):
  block.all(x, h, fine, f, w, vs, fs, good, live, ws, holds, asks, o, names, suits, n)
