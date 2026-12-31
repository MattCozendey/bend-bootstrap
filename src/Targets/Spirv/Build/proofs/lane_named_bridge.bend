# From the program of the state to the one that a lane runs
# =========================================================
#
# N.Loaded of ./lanes_now.bend says which program is in buffer 3 by the blocks q without the new ones. Block.law and the walk take the blocks x that Flow has, with the new ones: x is With(q). From the premises of q come
# Module(x) (./lanes_module.bend) and Fix.fine(x) (./lane_named.bend). What is asked of q beside Ss.Fix.fine: a home has less than 2^20 blocks, and the new blocks fit.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/found.bend as Fo
import ../../../../Compiler/Select/proofs/raw_spec.bend as Raw
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/contracts.bend as Ic
import ../group.bend as Gb
import ./lanes_words.bend as Lw
import ./lanes_program.bend as Pr
import ./lanes_module.bend as Mo
import ./lane_named.bend as Ld
import ./lane_named_both.bend as Lb
import ./lane_named_sel.bend as Se
import ./lane_named_ok.bend as Ok

# the program with its new blocks
def With(q: Ss.Fix) -> Ss.Fix:
  match q:
    case Ss.Fix{y, lim, max, st, ps}:
      Ss.Fix{y, lim, max, st, Ok.News(ps)}

def Asked(q: Ss.Fix) -> Data:
  match q:
    case Ss.Fix{_, _, _, _, +ps}:
      K.P2(Se.Fews(ps), Ok.Fits(ps))

# The names
# ---------

def news.has(ps: Ok.Pts(), +h: Nt.Home) -> {Fs.Parts.has(Ok.News(ps), h) == Fs.Parts.has(ps, h) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+g, +bs}, +rest}:
      Equal.cong(Bool, Bool, z => Bool.or(Nt.Home.is_eq(g, h), z), Fs.Parts.has(Ok.News(rest), h), Fs.Parts.has(rest, h), news.has(rest, h))

def named(ps: Ok.Pts(), +n: F.T(Fs.Parts.are_named(ps)), l: Se.Fews(ps)) -> F.T(Ld.Parts.named(Ok.News(ps))):
  match ps l:
    case Nil{} _:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest} Tuple{+a, b}:
      +t = Gb.Blocks.hoists(bs)
      +ns = Ok.News(rest)
      +t1 = Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))
      +t2 = Bool.not(Fs.Parts.has(ns, h))
      +r = Fo.named.rt(h, bs, rest, n)
      +no = {(%Equal.sym(Bool, Fs.Parts.has(ns, h), Fs.Parts.has(rest, h), news.has(rest, h)) : F.T(Bool.not(_)); Fo.named.no(h, bs, rest, n)) : F.T(t2)}
      +len = List.length(&2, Fl.Block, bs)
      K.and.i(t1 && t2 && Ld.Held(Se.Both(bs, t), h), Ld.Parts.named(ns), K.and.i(t1 && t2, Ld.Held(Se.Both(bs, t), h), K.and.i(t1, t2, r, no), Lb.held(bs, t, h, Fo.named.of(h, bs, rest, n), r, Se.few.le(len, a))), named(rest, Fo.named.rest(h, bs, rest, n), b))

# LEMMA: the premise of Block.law
def fine(q: Ss.Fix, f: Ss.Fix.fine(q), a: Asked(q)) -> Ld.Fix.fine(With(q)):
  match q f a:
    case Ss.Fix{+y, _, _, +st, +ps} Tuple{la, Tuple{Tuple{+s, +n}, +j}} Tuple{+w, ft}:
      (la, ((s, named(ps, n, w)), Ok.ok(st, ps, ((s, n), (w, j)), ft)))

# The functions
# -------------

def parts(qs: Ok.Pts(), +st: Ok.Bs(), +ps: Ok.Pts(), +g: Se.Good(st, ps), +n: F.T(Fs.Parts.are_named(qs)), l: Se.Fews(qs), +j: F.T(Fs.Blocks.are_ok(Fs.Parts.blocks(qs), Fs.Prog.blocks(Fs.Prog{st, ps})))) -> {Raw.Parts.sel(Ok.News(qs)) == Pr.Parts.both(qs) : List<&2, Nt.Part>}:
  match qs l:
    case Nil{} _:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest} Tuple{+a, b}:
      +t = Gb.Blocks.hoists(bs)
      +all = Fs.Prog.blocks(Fs.Prog{st, ps})
      +rs = Fs.Parts.blocks(rest)
      +fs = List.append(&2, Nt.Fun, Sl.Blocks.sel(bs), Sl.Blocks.each(Gb.Blocks.early(bs, t)))
      %Equal.sym(List<&2, Nt.Fun>, Sl.Blocks.sel(Se.Both(bs, t)), fs, Se.home(bs, t, h, st, ps, Fo.named.of(h, bs, rest, n), Fo.named.rt(h, bs, rest, n), a, g, Ok.ok.l(bs, rs, all, j))) : {Con{Nt.Part{h, _}, Raw.Parts.sel(Ok.News(rest))} == Con{Nt.Part{h, fs}, Pr.Parts.both(rest)} : List<&2, Nt.Part>}
      Equal.cong(List<&2, Nt.Part>, List<&2, Nt.Part>, z => Con{Nt.Part{h, fs}, z}, Raw.Parts.sel(Ok.News(rest)), Pr.Parts.both(rest), parts(rest, st, ps, g, Fo.named.rest(h, bs, rest, n), b, Ok.ok.r(bs, rs, all, j)))

# LEMMA: the linker got the functions of x
def source(+y: Rt.Layout, +lim: Gc.Lim, +max: Nat, +st: Ok.Bs(), +ps: Ok.Pts(), +g: Se.Good(st, ps)) -> {Mo.Source.of(With(Ss.Fix{y, lim, max, st, ps})) == Pr.Source(y, st, ps) : Rp.Source}:
  ((_, +n), (+w, +j)) = g
  Equal.cong(List<&2, Nt.Part>, Rp.Source, z => Rp.Source{Rl.Runtime.funs(y), Sl.Blocks.sel(st), z}, Raw.Parts.sel(Ok.News(ps)), Pr.Parts.both(ps), parts(ps, st, ps, g, n, w, Ok.ok.r(st, Fs.Parts.blocks(ps), Fs.Prog.blocks(Fs.Prog{st, ps}), j)))

def env(+x: Rt.Layout, +y: Rt.Layout, +lim: Gc.Lim, +max: Nat, +st: Ok.Bs(), +ps: Ok.Pts(), +g: Se.Good(st, ps), +n: Re.Nums, +top: Nat, +ms: Lw.Marks(), +v: Mm.Buffers, +e: {x == y : Rt.Layout}, h: Hp.Ex(List<&2, Nat>, ds => Ic.ProgEnv(Pr.Source(y, st, ps), ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), ms, v))) -> Mo.Module(n, ms, top, With(Ss.Fix{x, lim, max, st, ps}), v):
  (+ds, pe) = h
  %Equal.sym(Rt.Layout, x, y, e) : Mo.Module(n, ms, top, With(Ss.Fix{_, lim, max, st, ps}), v)
  (ds, (%Equal.sym(Rp.Source, Mo.Source.of(With(Ss.Fix{y, lim, max, st, ps})), Pr.Source(y, st, ps), source(y, lim, max, st, ps, g)) : Ic.ProgEnv(_, ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), ms, v); pe))

# the marks of a program that has some: the first one says so. The words of the state do not see it (../../Link/proofs/alike.bend)
def There(+ms: Lw.Marks()) -> Lw.Marks():
  Con{Re.Mark.at{Nt.Fn.rt{0n}}, ms}

# LEMMA: the program of the state is the module of x
def module(q: Ss.Fix, +blocks: Pr.Blocks(), +n: Re.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +v: Mm.Buffers, f: Ss.Fix.fine(q), a: Asked(q), l: Pr.Loaded(q, blocks, n, y, top, two, ms, v)) -> Mo.Module(n, There(ms), top, With(q), v):
  match q f a l:
    case Ss.Fix{+x, +lim, +max, +st, +ps} Tuple{_, Tuple{+nm, +j}} Tuple{+w, _} Tuple{Tuple{+e, _}, Tuple{_, Tuple{_, h}}}:
      env(x, y, lim, max, st, ps, (nm, (w, j)), n, top, There(ms), v, e, h)
