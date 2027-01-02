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
import ../../../Shared/proofs/arith.bend as A
import ../../../Shared/shared.bend as Sd
import ./rt_norm.bend as Srt_nor
import ./walk_new.bend as Wal
import ./tree_job.bend as Tre
import ./walk_runs.bend as Wal2
import ./terms.bend as Te

# The function of a block
# -----------------------

def gen.of(g: Sl.Gen, +f: Nt.Fn, +n: Nat) -> {Sl.Gen.fun(g, f, n) == Sl.Fun.of(Vf.Gen.room(g), f, n, Sn.Gen.code(g)) : Nt.Fun}:
  match g:
    case Sl.Gen{_, _}:
      {==}

# the function of the block of the code c
def fun.of(+f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code) -> {Sl.Block.fun(Fl.Block{f, w, n, c}) == Sl.Fun.of(Fl.Code.room(c), f, E.Way.words(w, n), Sn.Gen.code(E.Way.gen(w, n, c))) : Nt.Fun}:
  %Vf.code.room(c, E.Way.env(w, n), E.Way.frame(w, n), E.Way.words(w, n)) : {Sl.Block.fun(Fl.Block{f, w, n, c}) == Sl.Fun.of(_, f, E.Way.words(w, n), Sn.Gen.code(E.Way.gen(w, n, c))) : Nt.Fun}
  %gen.of(E.Way.gen(w, n, c), f, E.Way.words(w, n)) : {Sl.Block.fun(Fl.Block{f, w, n, c}) == _ : Nt.Fun}
  E.block.fun(f, w, n, c)

# The call
# --------

def fine.named(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps})) -> F.Named(st, ps):
  match fine:
    case Tuple{_, Tuple{a, _}}:
      a

# the function of Array.new
def fast.of(+f: Nt.Fn, +n: Nat, +c: Fl.Code) -> {Sl.Fun.fast(Fl.Block{f, Fl.Way.run{}, n, c}) == Sl.Fun.of(Fl.Code.room(c), f, E.Way.words(Fl.Way.run{}, n), Sl.New.fast(Wk.Slow(c, n, 1n+n), Wk.Slow(c, n, 2n+n))) : Nt.Fun}:
  +env = Te.of.locs(n)
  +a = {Te.gen.loc(c, env, n) : Sl.Gen}
  +b = {Sl.Code.gen(c, env, Nt.Exp.loc{n}, 2n+n) : Sl.Gen}
  +ab = {Sl.Gen.or(a, b, i => j => Sl.New.fast(i, j)) : Sl.Gen}
  -t1 = Sl.Gen.fun(ab, f, 1n+n)
  %Sn.code.or(a, b, i => j => Sl.New.fast(i, j)) : {t1 == Sl.Fun.of(Fl.Code.room(c), f, 1n+n, _) : Nt.Fun}
  %A.max.same(Fl.Code.room(c)) : {t1 == Sl.Fun.of(_, f, 1n+n, Sn.Gen.code(ab)) : Nt.Fun}
  %Vf.room.or(a, b, i => j => Sl.New.fast(i, j), Fl.Code.room(c), Fl.Code.room(c), Vf.code.room(c, env, Nt.Exp.loc{n}, 1n+n), Vf.code.room(c, env, Nt.Exp.loc{n}, 2n+n)) : {t1 == Sl.Fun.of(_, f, 1n+n, Sn.Gen.code(ab)) : Nt.Fun}
  gen.of(ab, f, 1n+n)

# the block f0 starts: f0 is f, and the code c0 of its function runs as body says
def block.runs(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +tight: Gc.Regs.room(r, 0n), +n: Nat, +o: Ss.Go, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: List<&2, Nt.Wd>, +good: K.Yes(Re.is_good.held(vs)), +gf: K.Yes(Re.Frames.are_good(fs)), +suits: K.Yes(Ss.Way.suits(w, vs)), +holds: Ah.Holds.all(Re.Block.trees(w, f, vs, fs), m, new, old, ws), +c: Fl.Code, +fits: K.Yes(Fl.Way.fits(w, Fl.Val.length(vs)) && Fl.Code.fits(c, U32.to_nat(Fs.Room.most()))), +c0: Nt.Ins, +found2: {Nt.Fun.find(F.Prog.funs(y, st, ps), f) == Some{Sl.Fun.of(Fl.Code.room(c), f, E.words.length(w, vs), c0)} : Maybe<&2, Nt.Fun>}, asks: Gc.Lim.asks(q, Re.Block.trees(w, f, vs, fs), Fl.Code.room(c)),
  body: @+p: Nat -> @+h2: Ss.Here -> @+ws2: List<&2, Nt.Wd> -> Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h2) -> Ss.Here.room(h2, Fl.Code.room(c)) -> Ss.Here.all(h2, Re.Block.trees(w, f, vs, fs), ws2) -> {List.length(&2, Nt.Wd, ws2) == E.words.length(w, vs) : Nat} -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, Te.next.State2(c, vs, fs), Nt.Ins.run(p, c0, ws2, Ss.Here.state(h2), F.Prog.funs(y, st, ps)))) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Te.next.State2(c, vs, fs), Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  +t2 = F.Prog.funs(y, st, ps)
  -t1 = Fl.Code.fits(c, U32.to_nat(Fs.Room.most()))
  +n0 = E.words.length(w, vs)
  +len = E.count(w, vs, Ss.Here{m, r, g, new, old}, fs, f, ws, good, suits, holds)
  %Equal.sym(Nt.Res, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), t2), Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), t2), B.go.run(Fl.Code.room(c), o, n, f, names, n0, c0, ws, Hp.State.of(m, r, g), t2, found2, len)) : Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Te.next.State2(c, vs, fs), _)
  B.begin(Fl.Code.room(c), n, y, q, max, st, ps, Srt_nor.fine.layout(y, q, max, st, ps, fine), m, r, g, new, old, live, flats, f, n0, E.few(w, Fl.Val.length(vs), K.and.l(Fl.Way.fits(w, Fl.Val.length(vs)), t1, fits)), (%{{==} : {Fs.Room.most() == Gc.Ask.most() : U32}} : Gc.Le(Fl.Code.room(c), U32.to_nat(_)); Fp.code.room(c, U32.to_nat(Fs.Room.most()), K.and.r(Fl.Way.fits(w, Fl.Val.length(vs)), t1, fits))), c0, found2, ws, len, Re.Block.trees(w, f, vs, fs), Rp.block(w, f, vs, fs), holds, asks, Te.next.State2(c, vs, fs), tight, body)

# the functions of the program: a fact of its own, since Bend compares them one by one
def funs.eq(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ss.fs.Fix(y, q, max, st, ps) == F.Prog.funs(y, st, ps) : List<&2, Nt.Fun>}:
  K.heads.eq(Nt.Fun, Ss.fs.Fix(y, q, max, st, ps), F.Prog.funs(y, st, ps), {==})

def start.way(+t: Ws.New, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, e: {Fl.Block{f, w, n, c} == Ws.Start(t) : Fl.Block}) -> {w == Fl.Way.run{} : Fl.Way}:
  Equal.trans(Fl.Way, w, Wk.Block.way(Ws.Start(t)), Fl.Way.run{}, (%e : {Wk.Block.way(Fl.Block{f, w, n, c}) == Wk.Block.way(_) : Fl.Way}; {==}), {\{Ws.New: _ => _ => _ => _ => {==}; \{}} : @t2: Ws.New -> {Wk.Block.way(Ws.Start(t2)) == Fl.Way.run{} : Fl.Way}}(t))

# a call by a word, with a wrong number of words, traps
def trap.of(m0: Nat, +n: Nat, +w0: Nt.Wd, +f: Nt.Fn, +f0: Nt.Fn, +n0: Nat, +c0: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +fn: {Nt.Wd.fn(w0) == Some{f} : Maybe<&2, Nt.Fn>}, +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(m0, f0, n0, c0)} : Maybe<&2, Nt.Fun>},
  +no: K.No(Nat.is_eq(n0, List.length(&2, Nt.Wd, ws)))) -> {Gc.Wd.run(n, w0, ws, s, fs) == Nt.Res.trap{} : Nt.Res}:
  match m0:
    case 0n:
      -t1 = List.length(&2, Nt.Wd, ws)
      %Equal.sym(Maybe<&2, Nt.Fn>, Nt.Wd.fn(w0), Some{f}, fn) : {Nt.Res.goto(Nt.Fun.named(fs, _), t1, c => Nt.Ins.run(n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Sl.Fun.of(0n, f0, n0, c0)}, found) : {Nt.Res.goto(_, t1, c => Nt.Ins.run(n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n0, t1), False{}, no) : {Nt.Res.goto.if(_, c0, c => Nt.Ins.run(n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
      {==}
    case 1n+(+a):
      -t2 = List.length(&2, Nt.Wd, ws)
      %Equal.sym(Maybe<&2, Nt.Fn>, Nt.Wd.fn(w0), Some{f}, fn) : {Nt.Res.goto(Nt.Fun.named(fs, _), t2, c => Nt.Ins.run(n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Sl.Fun.of(1n+a, f0, n0, c0)}, found) : {Nt.Res.goto(_, t2, c => Nt.Ins.run(n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n0, t2), False{}, no) : {Nt.Res.goto.if(_, B.Head.ins(a, f0, n0, c0), c => Nt.Ins.run(n, c, ws, s, fs)) == Nt.Res.trap{} : Nt.Res}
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
      K.ff({Nt.Fun.find(fs, f) == Some{Sl.Fun.of(Fl.Code.room(c), f0, Sl.Fun.words(d2), Sn.Gen.code(E.Way.gen(Fl.Way.fun{d2}, n1, c)))} : Maybe<&2, Nt.Fun>}, (%start.way(t, f0, Fl.Way.fun{d2}, n1, c, eb) : {Way.is_run(Fl.Way.fun{d2}) == Way.is_run(_) : Bool}; {==}))

def block.named(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +tight: Gc.Regs.room(r, 0n), +n: Nat, +o: Ss.Go, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: List<&2, Nt.Wd>, +good: K.Yes(Re.is_good.held(vs)), +gf: K.Yes(Re.Frames.are_good(fs)), +suits: K.Yes(Ss.Way.suits(w, vs)), +holds: Ah.Holds.all(Re.Block.trees(w, f, vs, fs), m, new, old, ws), +c: Fl.Code, +fits: K.Yes(Fl.Block.fits(Fl.Block{f, w, Fl.Val.length(vs), c}, Fs.Room.most())), +eb: {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == Some{Fl.Block{f, w, Fl.Val.length(vs), c}} : Maybe<&2, Fl.Block>}, asks: Ss.Call.asks(Ss.Fix{y, q, max, st, ps}, Ss.Call.block{f, w, vs, fs})) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Te.next.State2(c, vs, fs), Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  +t7 = Sn.Gen.code(E.Way.gen(w, Fl.Val.length(vs), c))
  -t6 = Te.next.State2(c, vs, fs)
  +t5 = Sl.New.fast(Wk.Slow(c, Fl.Val.length(vs), 1n+Fl.Val.length(vs)), Wk.Slow(c, Fl.Val.length(vs), 2n+Fl.Val.length(vs)))
  -t4 = Fl.Code.fits(c, U32.to_nat(Fs.Room.most()))
  +t3: Ss.Fix = Ss.Fix{y, q, max, st, ps}
  -t2 = Nt.Fun.find(F.Prog.funs(y, st, ps), f)
  {\{Tuple: _ => \{Tuple: +e => \{Inl: eu => block.runs(y, q, max, st, ps, fine, m, r, g, new, old, live, flats, tight, n, o, f, names, w, vs, fs, ws, good, gf, suits, holds, c, fits, t7, (%fun.of(f, w, Fl.Val.length(vs), c) : {t2 == Some{_} : Maybe<&2, Nt.Fun>}; (%eu : {t2 == Some{_} : Maybe<&2, Nt.Fun>}; e)), (%eb : Gc.Lim.asks(q, Re.Block.trees(w, f, vs, fs), Ss.Find.room(_)); asks), +p => +h2 => +ws2 => live2 => space2 => all2 => _ => (%funs.eq(y, q, max, st, ps) : Ss.Ends(t3, Sn.Code.steps(t3), 1n, p, t6, Nt.Ins.run(p, t7, ws2, Ss.Here.state(h2), _)); C.code.sim(c, U32.to_nat(Fs.Room.most()), t3, fine, p, K.and.r(Fl.Way.fits(w, Fl.Val.length(vs)), t4, fits), Sp.Pt{E.Way.env(w, Fl.Val.length(vs)), E.Way.frame(w, Fl.Val.length(vs)), E.words.length(w, vs), ws2, h2, vs, fs}, E.start(w, vs, t3, Fl.Code.room(c), h2, live2, space2, fs, gf, f, ws2, good, suits, all2)))); \{Inr: \{Tuple: +t => \{Tuple: blks => \{Tuple: +eb2 => eu => (+t1 = start.way(t, f, w, Fl.Val.length(vs), c, eb2); block.runs(y, q, max, st, ps, fine, m, r, g, new, old, live, flats, tight, n, o, f, names, Fl.Way.run{}, vs, fs, ws, good, gf, (%t1 : K.Yes(Ss.Way.suits(_, vs)); suits), (%t1 : Ah.Holds.all(Re.Block.trees(_, f, vs, fs), m, new, old, ws); holds), c, (%t1 : K.Yes(Fl.Way.fits(_, Fl.Val.length(vs)) && t4); fits), t5, (%fast.of(f, Fl.Val.length(vs), c) : {t2 == Some{_} : Maybe<&2, Nt.Fun>}; %t1 : {t2 == Some{Sl.Fun.fast(Fl.Block{f, _, Fl.Val.length(vs), c})} : Maybe<&2, Nt.Fun>}; (%eu : {t2 == Some{_} : Maybe<&2, Nt.Fun>}; e)), (%t1 : Gc.Lim.asks(q, Re.Block.trees(_, f, vs, fs), Fl.Code.room(c)); (%eb : Gc.Lim.asks(q, Re.Block.trees(w, f, vs, fs), Ss.Find.room(_)); asks)), +p2 => +h22 => +ws22 => +live22 => space22 => +all22 => _ => (%funs.eq(y, q, max, st, ps) : Ss.Ends(t3, Sn.Code.steps(t3), 1n, p2, t6, Nt.Ins.run(p2, t5, ws22, Ss.Here.state(h22), _)); Wk.fast(t, t3, fine, U32.to_nat(Fs.Room.most()), p2, h22, live22, blks, f, Fl.Val.length(vs), c, (%t1 : Fo.In(Fs.Prog.blocks(Fs.Prog{st, ps}), Fl.Block{f, _, Fl.Val.length(vs), c}); eb), (%t1 : {Fl.Block{f, _, Fl.Val.length(vs), c} == Ws.Start(t) : Fl.Block}; eb2), K.and.r(Fl.Way.fits(Fl.Way.run{}, Fl.Val.length(vs)), t4, (%t1 : K.Yes(Fl.Way.fits(_, Fl.Val.length(vs)) && t4); fits)), fs, gf, vs, ws22, E.start(Fl.Way.run{}, vs, t3, Fl.Code.room(c), h22, live22, space22, fs, gf, f, ws22, good, (%t1 : K.Yes(Ss.Way.suits(_, vs)); suits), all22), good, {==}, all22)))); \{}}; \{}}; \{}}; \{}}}; \{}}; \{}} : @got2: Fo.Got(Fs.Prog.blocks(Fs.Prog{st, ps}), t2, Fl.Block{f, w, Fl.Val.length(vs), c}) -> Ss.Ends(t3, Nat.add(3n, Gc.Steps(max)), 3n, n, t6, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)))}(Fo.found(y, st, ps, fine.named(y, q, max, st, ps, fine), f, Fl.Block{f, w, Fl.Val.length(vs), c}, eb))

def block.all(x: Ss.Fix, h: Ss.Here, +fine: Ss.Fix.fine(x), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +good: K.Yes(Ss.Way.suits(w, vs) && Re.is_good.held(vs) && Re.Frames.are_good(fs)), +live: Ss.Here.tight(x, h), +ws: List<&2, Nt.Wd>, +holds: Ss.Here.all(h, Ss.Call.trees(Ss.Call.block{f, w, vs, fs}), ws),
  +asks: Ss.Call.asks(x, Ss.Call.block{f, w, vs, fs}), +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +suits: K.Yes(Ss.Go.suits(o, Ss.Call.block{f, w, vs, fs})), +n: Nat) ->
  Ss.Ends(x, Ss.add.max2(x), 3n, n, Ss.Call.step(Ss.Fix.bs(x), Ss.Call.block{f, w, vs, fs}), Ss.run.state(n, o, ws, h, x)):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      +t13 = Fs.Room.most()
      +t10 = Hp.State.of(m, r, g)
      +t9 = Re.is_good.held(vs)
      +t8 = Ss.Way.suits(w, vs)
      -t7: Ss.Call = Ss.Call.block{f, w, vs, fs}
      -t6: Ss.Fix = Ss.Fix{y, q, max, st, ps}
      -t4 = Nat.add(3n, Gc.Steps(max))
      +t3 = F.Prog.funs(y, st, ps)
      -t15 = Ss.Go.run(n, o, ws, Ss.Here.state(h), t3)
      -t5 = Ss.Go.run(n, o, ws, t10, t3)
      +t2 = K.and.l(t8 && t9, Re.Frames.are_good(fs), good)
      +t1 = Fs.Prog.blocks(Fs.Prog{st, ps})
      +t14 = Fl.Block.find(t1, f)
      %Equal.sym(List<&2, Nt.Fun>, Ss.Fix.fs(x), t3, funs.eq(y, q, max, st, ps)) : Ss.Ends(x, Ss.add.max2(x), 3n, n, Ss.Call.step(Ss.Fix.bs(x), t7), Ss.Go.run(n, o, ws, Ss.Here.state(h), _))
      %{{==} : {max == Ss.Fix.max(x) : Nat}} : Ss.Ends(x, Nat.add(3n, Gc.Steps(_)), 3n, n, Ss.Call.step(Ss.Fix.bs(x), t7), t15)
      %{{==} : {t1 == Ss.Fix.bs(x) : List<&2, Fl.Block>}} : Ss.Ends(x, t4, 3n, n, Ss.Call.step(_, t7), t15)
      %{{==} : {t10 == Ss.Here.state(h) : Nt.State}} : Ss.Ends(x, t4, 3n, n, Ss.Call.step(t1, t7), Ss.Go.run(n, o, ws, _, t3))
      {\{Inl: e => Inl{(0n, e)}; \{Inr: \{Inl: \{Tuple: +d => (-t11: Ss.Call = Ss.Call.block{f, Fl.Way.fun{d}, vs, fs}; \{Tuple: +d2 => \{Tuple: +f0 => \{Tuple: +n1 => \{Tuple: +c => \{Tuple: +ew => \{Tuple: eb => \{Tuple: no => step => (%Equal.sym(Fl.Way, w, Fl.Way.fun{d}, ew) : Ss.Ends(t6, t4, 3n, n, Ss.Call.step(t1, Ss.Call.block{f, _, vs, fs}), t5); {\{Ss.Go.jump: w2077 => names2 => suits2 => K.ff(Ss.Ends(t6, t4, 3n, n, Ss.Call.step(t1, t11), Ss.Go.run(n, Ss.Go.jump{w2077}, ws, t10, t3)), suits2); \{Ss.Go.goto: w0 => names2 => suits2 => Inr{Inl{((0n, (%ew : {Ss.Block.step(_, t14, vs, fs) == Fl.Step.stuck{} : Fl.Step}; step)), Inr{trap.of(Fl.Code.room(c), n, w0, f, f0, Sl.Fun.words(d2), Sn.Gen.code(E.Way.gen(Fl.Way.fun{d2}, n1, c)), ws, t10, t3, names2, other.found(t1, t3, f, f0, d2, n1, c, Fo.found(y, st, ps, fine.named(y, q, max, st, ps, fine), f, Fl.Block{f0, Fl.Way.fun{d2}, n1, c}, eb)), (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws), Sl.Fun.words(d), E.count(Fl.Way.fun{d}, vs, Ss.Here{m, r, g, new, old}, fs, f, ws, K.and.r(t8, t9, t2), (%ew : K.Yes(Ss.Way.suits(_, vs)); K.and.l(t8, t9, t2)), (%ew : Ah.Holds.all(Re.Block.trees(_, f, vs, fs), m, new, old, ws); holds))) : K.No(Nat.is_eq(Sl.Fun.words(d2), _)); {\{True: \{False: no2 => {==}; \{True: no2 => K.ft(K.No(True{}), no2); \{}}}; \{False: \{True: no2 => {==}; \{False: no2 => K.ft(K.No(True{}), no2); \{}}}; \{}}} : @d3: Bool -> @d22: Bool -> @no2: K.No(Sd.Bool.is_eq(d3, d22)) -> K.No(Nat.is_eq(Sl.Fun.words(d22), Sl.Fun.words(d3)))}(d, d2, no)))})}}; \{}}} : @o2: Ss.Go -> @+names2: {Ss.Go.fn(o2) == Some{f} : Maybe<&2, Nt.Fn>} -> @suits2: K.Yes(Ss.Go.suits(o2, t11)) -> Ss.Ends(t6, t4, 3n, n, Ss.Call.step(t1, t11), Ss.Go.run(n, o2, ws, t10, t3))}(o, names, (%ew : K.Yes(Ss.Go.suits(o, Ss.Call.block{f, _, vs, fs})); suits))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}}; \{Inr: \{Tuple: +f0 => \{Tuple: +c => (+t12: Fl.Block = Fl.Block{f0, w, Fl.Val.length(vs), c}; \{Tuple: +eb => step => (%Equal.sym(Fl.Step, Ss.Call.step(t1, t7), Te.next.State2(c, vs, fs), step) : Ss.Ends(t6, t4, 3n, n, _, t5); {\{Tuple: fits => at => (+ef = F.at.name(t12, f, at); block.named(y, q, max, st, ps, fine, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, Sh.tight.live(x, h, live)), Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, Sh.tight.live(x, h, live)), Sh.tight.room(x, h, live), n, o, f, names, w, vs, fs, ws, K.and.r(t8, t9, t2), K.and.r(t8 && t9, Re.Frames.are_good(fs), good), K.and.l(t8, t9, t2), holds, c, (%ef : K.Yes(Fl.Block.fits(Fl.Block{_, w, Fl.Val.length(vs), c}, t13)); fits), (%ef : {t14 == Some{Fl.Block{_, w, Fl.Val.length(vs), c}} : Maybe<&2, Fl.Block>}; eb), asks)); \{}} : @i2: Fd.Found(t12, f, t13) -> Ss.Ends(t6, t4, 3n, n, Te.next.State2(c, vs, fs), t5)}(Fd.found(t1, f, t12, t13, {\{Tuple: _ => \{Tuple: _ => ok => (%Equal.sym(List<&2, Fl.Block>, t1, List.append(&2, Fl.Block, F.Prog.rt(), F.Prog.own(st, ps)), F.prog.blocks(st, ps)) : K.Yes(Fd.Fit(_, t13)); Fd.fit.app(F.Prog.rt(), F.Prog.own(st, ps), 100, t13, {==}, {==}, Fd.fit.ok(F.Prog.own(st, ps), t1, ok))); \{}}; \{}} : @fine2: Ss.Fix.fine(t6) -> K.Yes(Fd.Fit(t1, t13))}(fine), eb))); \{}}); \{}}; \{}}; \{}}}; \{}}} : @i3: Fd.View(w, t14, vs, fs) -> Ss.Ends(t6, t4, 3n, n, Ss.Call.step(t1, t7), t5)}(Fd.view(w, t14, vs, fs))

def Ss.block(x, fine, f, w, vs, fs, good, h, live, ws, holds, asks, o, names, suits, n):
  block.all(x, h, fine, f, w, vs, fs, good, live, ws, holds, asks, o, names, suits, n)
