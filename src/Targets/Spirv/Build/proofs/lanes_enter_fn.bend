# The function of a frame that waits has a place in the module
# ============================================================
#
# Place.law of ./lanes_enter_runs.bend. A frame of an offer waits where a block of the program ends, so the program has this block; each block has a function in what the linker gets (./lanes_program.bend), and each function
# of it has a place, by the contract of the linker.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/same.bend as Sa
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/found.bend as Fd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/ins_step.bend as Is
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ./lane_funs.bend as Lf
import ./lanes_enter.bend as E
import ./lanes_enter_deal.bend as Dl
import ./lanes_enter_runs.bend as Rn
import ./lanes_homes.bend as Lh
import ./lanes_program.bend as Pr
import ./lanes_state.bend as S
import ./lanes_tasks_steps.bend as Ts
import ./lanes_words.bend as Lw

def Fns() -> Data:
  List<&2, Nt.Fun>

def Bls() -> Data:
  List<&2, Fl.Block>

# fs has a function with the name f
def Known(+fs: Fns(), +f: Nt.Fn) -> Data:
  {Maybe.is_some(&2, Nt.Fun, Nt.Fun.find(fs, f)) == True{} : Bool}

def or.left(a: Maybe<&2, Nt.Fun>, +b: Maybe<&2, Nt.Fun>, h: {Maybe.is_some(&2, Nt.Fun, a) == True{} : Bool}) -> {Maybe.is_some(&2, Nt.Fun, Maybe.or(&2, Nt.Fun, a, b)) == True{} : Bool}:
  match a:
    case Some{+x}:
      {==}
    case None{}:
      K.ff({Maybe.is_some(&2, Nt.Fun, Maybe.or(&2, Nt.Fun, None{}, b)) == True{} : Bool}, h)

def or.right(a: Maybe<&2, Nt.Fun>, +b: Maybe<&2, Nt.Fun>, h: {Maybe.is_some(&2, Nt.Fun, b) == True{} : Bool}) -> {Maybe.is_some(&2, Nt.Fun, Maybe.or(&2, Nt.Fun, a, b)) == True{} : Bool}:
  match a:
    case Some{+x}:
      {==}
    case None{}:
      h

def left(+as: Fns(), +bs: Fns(), +f: Nt.Fn, h: Known(as, f)) -> Known(List.append(&2, Nt.Fun, as, bs), f):
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(List.append(&2, Nt.Fun, as, bs), f), Maybe.or(&2, Nt.Fun, Nt.Fun.find(as, f), Nt.Fun.find(bs, f)), F.fun.app(as, bs, f)) : {Maybe.is_some(&2, Nt.Fun, _) == True{} : Bool}
  or.left(Nt.Fun.find(as, f), Nt.Fun.find(bs, f), h)

def right(+as: Fns(), +bs: Fns(), +f: Nt.Fn, h: Known(bs, f)) -> Known(List.append(&2, Nt.Fun, as, bs), f):
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(List.append(&2, Nt.Fun, as, bs), f), Maybe.or(&2, Nt.Fun, Nt.Fun.find(as, f), Nt.Fun.find(bs, f)), F.fun.app(as, bs, f)) : {Maybe.is_some(&2, Nt.Fun, _) == True{} : Bool}
  or.right(Nt.Fun.find(as, f), Nt.Fun.find(bs, f), h)

# From a block to a function
# --------------------------

def rel.some(+h: Nt.Home, +all: Bls(), +x: Fl.Block, m: Maybe<&2, Nt.Fun>, r: Fd.Rel(h, all, Some{x}, m)) -> {Maybe.is_some(&2, Nt.Fun, m) == True{} : Bool}:
  match m:
    case Some{+g}:
      {==}
    case None{}:
      Empty.absurd({Maybe.is_some(&2, Nt.Fun, None{}) == True{} : Bool}, r)

def home.known(+bs: Bls(), +f: Nt.Fn, +x: Fl.Block, +e: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>}) -> Known(Sl.Blocks.sel(bs), f):
  rel.some(Sl.Blocks.home(bs), bs, x, Nt.Fun.find(Sl.Blocks.sel(bs), f), (%e : Fd.Rel(Sl.Blocks.home(bs), bs, _, Nt.Fun.find(Sl.Blocks.sel(bs), f)); Fd.rel.home(bs, Sl.Blocks.home(bs), f, {==})))

def parts.pick(m: Maybe<&2, Fl.Block>, +bs: Bls(), +rest: List<&2, Fs.Part>, +f: Nt.Fn, +x: Fl.Block, +e: {Fl.Block.find(bs, f) == m : Maybe<&2, Fl.Block>}, +g: {Maybe.or(&2, Fl.Block, m, Fl.Block.find(Fs.Parts.blocks(rest), f)) == Some{x} : Maybe<&2, Fl.Block>},
  next: {Fl.Block.find(Fs.Parts.blocks(rest), f) == Some{x} : Maybe<&2, Fl.Block>} -> Known(Nt.Parts.funs(Pr.Parts.both(rest)), f)) -> Known(List.append(&2, Nt.Fun, Lh.Funs.both(bs), Nt.Parts.funs(Pr.Parts.both(rest))), f):
  match m:
    case Some{+b}:
      left(Lh.Funs.both(bs), Nt.Parts.funs(Pr.Parts.both(rest)), f, left(Sl.Blocks.sel(bs), Sl.Blocks.each(Lh.Added(bs)), f, home.known(bs, f, b, e)))
    case None{}:
      right(Lh.Funs.both(bs), Nt.Parts.funs(Pr.Parts.both(rest)), f, next(g))

def parts.known(ps: List<&2, Fs.Part>, +f: Nt.Fn, +x: Fl.Block, +g: {Fl.Block.find(Fs.Parts.blocks(ps), f) == Some{x} : Maybe<&2, Fl.Block>}) -> Known(Nt.Parts.funs(Pr.Parts.both(ps)), f):
  match ps:
    case Nil{}:
      K.none.some(Fl.Block, Known(Nt.Parts.funs(Pr.Parts.both(Nil{})), f), x, g)
    case Con{Fs.Part{+h, +bs}, +rest}:
      parts.pick(Fl.Block.find(bs, f), bs, rest, f, x, {==}, (%F.block.app(bs, Fs.Parts.blocks(rest), f) : {_ == Some{x} : Maybe<&2, Fl.Block>}; g), e => parts.known(rest, f, x, e))

def own.pick(m: Maybe<&2, Fl.Block>, +rs: Fns(), +st: Bls(), +ps: List<&2, Fs.Part>, +f: Nt.Fn, +x: Fl.Block, +e: {Fl.Block.find(st, f) == m : Maybe<&2, Fl.Block>}, +g: {Maybe.or(&2, Fl.Block, m, Fl.Block.find(Fs.Parts.blocks(ps), f)) == Some{x} : Maybe<&2, Fl.Block>}) ->
  Known(List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, Sl.Blocks.sel(st)), Nt.Parts.funs(Pr.Parts.both(ps))), f):
  match m:
    case Some{+b}:
      left(List.append(&2, Nt.Fun, rs, Sl.Blocks.sel(st)), Nt.Parts.funs(Pr.Parts.both(ps)), f, right(rs, Sl.Blocks.sel(st), f, home.known(st, f, b, e)))
    case None{}:
      right(List.append(&2, Nt.Fun, rs, Sl.Blocks.sel(st)), Nt.Parts.funs(Pr.Parts.both(ps)), f, parts.known(ps, f, x, g))

def rt.pick(m: Maybe<&2, Fl.Block>, +y: Rt.Layout, +st: Bls(), +ps: List<&2, Fs.Part>, +f: Nt.Fn, +x: Fl.Block, +e: {Fl.Block.find(F.Prog.rt(), f) == m : Maybe<&2, Fl.Block>}, +g: {Maybe.or(&2, Fl.Block, m, Fl.Block.find(F.Prog.own(st, ps), f)) == Some{x} : Maybe<&2, Fl.Block>}) ->
  Known(List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, Rl.Runtime.funs(y), Sl.Blocks.sel(st)), Nt.Parts.funs(Pr.Parts.both(ps))), f):
  match m:
    case Some{+b}:
      left(List.append(&2, Nt.Fun, Rl.Runtime.funs(y), Sl.Blocks.sel(st)), Nt.Parts.funs(Pr.Parts.both(ps)), f, left(Rl.Runtime.funs(y), Sl.Blocks.sel(st), f,
        (%Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(Rl.Runtime.funs(y), f), Some{Sl.Block.fun(b)}, F.in.find(F.Prog.rt(), Rl.Runtime.funs(y), f, b, Lf.rt.in(y), e)) : {Maybe.is_some(&2, Nt.Fun, _) == True{} : Bool}; {==})))
    case None{}:
      own.pick(Fl.Block.find(st, f), Rl.Runtime.funs(y), st, ps, f, x, {==}, (%F.block.app(st, Fs.Parts.blocks(ps), f) : {_ == Some{x} : Maybe<&2, Fl.Block>}; g))

# LEMMA: each block of the program has a function in what the linker gets
def source.known(+y: Rt.Layout, +st: Bls(), +ps: List<&2, Fs.Part>, +f: Nt.Fn, +x: Fl.Block, +g: {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == Some{x} : Maybe<&2, Fl.Block>}) -> Known(Ic.Program.funs(Pr.Source(y, st, ps)), f):
  rt.pick(Fl.Block.find(F.Prog.rt(), f), y, st, ps, f, x, {==}, (%F.block.app(F.Prog.rt(), F.Prog.own(st, ps), f) : {_ == Some{x} : Maybe<&2, Fl.Block>}; g))

# From a function to its place
# ----------------------------

def At(+n: Lr.Nums, +f: Nt.Fn) -> Data:
  Hp.Ex(U32, at => Lr.Place.at(n, f, at))

def body.at(+n: Lr.Nums, +m: Mm.Buffers, o: Cd.Out, +g: Nt.Fn, +k: Nat, h: Ly.BodyIn(n, m, Cd.Out.body(o, g, k))) -> At(n, g):
  match o:
    case Cd.Out{+a, +t, +xs}:
      (+at, (p, _)) = h
      (at, p)

def fun.at(+n: Lr.Nums, +m: Mm.Buffers, d: Nt.Fun, +f: Nt.Fn, +e: {Nt.Fun.is_at(d, f) == True{} : Bool}, h: Ly.BodyIn(n, m, Ly.Fun.here(n, d))) -> At(n, f):
  match d:
    case Nt.Fun{+g, +k, +c}:
      %Sa.fn.eq(g, f, e) : At(n, _)
      body.at(n, m, Lr.Out.here(Lr.Nums.at(n, g), Cd.Ins.code(c, k, Cd.Out{0, k, Nil{}})), g, k, h)

def funs.if(b: Bool, +d: Nt.Fun, +rest: Fns(), +n: Lr.Nums, +m: Mm.Buffers, +f: Nt.Fn, +e: {Nt.Fun.is_at(d, f) == b : Bool}, a: Ly.BodyIn(n, m, Ly.Fun.here(n, d)), k: {Maybe.is_some(&2, Nt.Fun, Nt.Fun.find.if(b, d, _ => Nt.Fun.find(rest, f))) == True{} : Bool}, next: Known(rest, f) -> At(n, f)) -> At(n, f):
  match b:
    case True{}:
      fun.at(n, m, d, f, e, a)
    case False{}:
      next(k)

def funs.at(fs: Fns(), +n: Lr.Nums, +m: Mm.Buffers, +f: Nt.Fn, h: Is.FunsIn(fs, n, m), +k: Known(fs, f)) -> At(n, f):
  match fs h:
    case Nil{} _:
      K.ff(At(n, f), k)
    case Con{+d, +rest} Tuple{a, +r}:
      funs.if(Nt.Fun.is_at(d, f), d, rest, n, m, f, {==}, a, k, z => funs.at(rest, n, m, f, r, z))

# The frame
# ---------

def Block.is(m: Maybe<&2, Fl.Block>) -> Data:
  Hp.Ex(Fl.Block, x => {m == Some{x} : Maybe<&2, Fl.Block>})

def enter.some(k: Nat, m: Maybe<&2, Fl.Block>, +bs: Bls(), +vs: Fl.Val, +hs: Nc.Holes(), +b: Nc.Beside, h: {Nc.Beside.find(k, bs, Fl.Step.enter(m, Fl.Way.frame{}, vs, Nil{}), hs) == Some{b} : Maybe<&2, Nc.Beside>}) -> Block.is(m):
  match k m:
    case _ Some{+x}:
      (x, {==})
    case 0n None{}:
      K.none.some(Nc.Beside, Block.is(None{}), b, h)
    case 1n+_ None{}:
      K.none.some(Nc.Beside, Block.is(None{}), b, h)

def comes.block(+pb: Bls(), o: S.Offer, h: Ts.Fine(pb, o)) -> Block.is(Fl.Block.find(pb, E.Offer.fn(o))):
  match o h:
    case S.Offer{Fl.Frame{+g, +vs}, +b} Tuple{+k, e}:
      enter.some(k, Fl.Block.find(pb, g), pb, Fl.Val.con{Fl.Val.opq{}, vs}, [0n], b, e)

def fine.block(+pb: Bls(), o: S.Offer, h: S.Offer.fine(pb, o)) -> Block.is(Fl.Block.find(pb, E.Offer.fn(o))):
  match o h:
    case S.Offer{Fl.Frame{+g, +vs}, +b} Inl{h0}:
      comes.block(pb, S.Offer{Fl.Frame{g, vs}, b}, Ts.fine.of(pb, S.Offer{Fl.Frame{g, vs}, b}, h0))
    case S.Offer{Fl.Frame{+g, +vs}, +b} Inr{Tuple{_, Tuple{+a, Tuple{e, _}}}}:
      (a, e)

# the marks play no part in it
def Names(+n: Lr.Nums, +ms: Lw.Marks()) -> Lr.Nums:
  Lr.Nums{Lw.Nums.ps(n), Lw.Nums.ls(n), Con{Lr.Mark.at{Nt.Fn.rt{0n}}, ms}}

def moved(n: Lr.Nums, +ms: Lw.Marks(), +f: Nt.Fn, h: At(Names(n, ms), f)) -> At(n, f):
  match n:
    case Lr.Nums{+ps, +ls, +m0}:
      h

def of(q: Ss.Fix, +pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +ds: Mm.Buffers, l: Pr.Loaded(q, pb, n, y, top, two, ms, ds), +f: Nt.Fn, b: Block.is(Fl.Block.find(pb, f))) -> At(n, f):
  match q l b:
    case Ss.Fix{+x, +lim, +max, +st, +ps} Tuple{Tuple{_, +eb}, Tuple{_, Tuple{_, Tuple{+dd, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +bi}}}}}}}}}}} Tuple{+z, +e}:
      moved(n, ms, f, funs.at(Ic.Program.funs(Pr.Source(y, st, ps)), Names(n, ms), ds, f, Is.source_in(Pr.Source(y, st, ps), Names(n, ms), ds, bi), source.known(y, st, ps, f, z, (%eb : {Fl.Block.find(_, f) == Some{z} : Maybe<&2, Fl.Block>}; e))))

# LEMMA
def place() -> Rn.Place.law():
  +q => +pb => +n => +y => +top => +two => +ms => +ds => l => +o => h => of(q, pb, n, y, top, two, ms, ds, l, E.Offer.fn(o), fine.block(pb, o, h))
