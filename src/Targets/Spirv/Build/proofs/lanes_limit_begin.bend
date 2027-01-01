# The first lane at a call, for the link
# ======================================
#
# For Keeps.law of ./lanes_limit.bend. Where a state says that the first lane stands at a call (At), the lane is at the start of a function as the hops want it (Begins of ./lanes_ways.bend), and the program of the link has what they ask: LEMMA setting,
# LEMMA begins. The host of the link gives any pages, and the program has asked for nothing

import Base
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/raw_spec.bend as Raw
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/spec.bend as Lk
import ../../Link/proofs/nums.bend as Nu
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/contracts.bend as Ic
import ../../tuning.bend as Tn
import ../../Machine/proofs/group.bend as Sc
import ./lanes_one_holds.bend as Oh
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_turns.bend as Tu
import ./lanes_words.bend as Lw
import ./lanes_program.bend as Pr
import ./lanes_link.bend as Ln
import ./lanes_follow.bend as Fo
import ./lanes_ground.bend as Gd
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy
import ./lanes_hops_begin.bend as Hb
import ./lanes_records.bend as Re
import ./lanes_limit.bend as Lm
import ./alone_more.bend as Mr
import ./alone_wider.bend as Wi
import ./alone_run.bend as Ar

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

# The environment
# ---------------

def Env(g: N.Prog, +x: Ss.Fix, +ds: List<&2, Nat>) -> I.Env:
  match g:
    case N.Prog{_, +n, _, +top, _, +ms}:
      Ln.Env.of(Ln.Fix.source(x), ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), Ln.Marks(ms), Nil{}, Md.Unasked())

# the memory m and the registers r, with those of the lane behind them, and the pages of e
def State(s: S.Space, p: Bl.Where, +m: Bl.Words(), e: Hp.Eng) -> I.St:
  match s p e:
    case S.Space{_, _, _, _, +r, _} Bl.Where{_, +us, _, _, _, _} Hp.Eng{+n, _, _}:
      I.St{m, Ln.Regs(r, us), n}

# what the program of the link has
def Setting(+ev: I.Env, +g: N.Prog, +x: Ss.Fix) -> Data:
  Gc.And(Gc.And({I.Env.xs(ev) == Nil{} : Md.Bytes()}, {I.Env.most(ev) == Md.Unasked() : U32}), Gc.And(Gc.And({Lr.Nums.has_host(I.Env.n(ev)) == True{} : Bool}, {N.Prog.two(g) == Nat.double(I.Env.top(ev)) : Nat}),
    Gc.And(Mr.More(Bl.Lane.fs(x), I.Env.fs(ev)), Gc.And(Iq.Runs(I.Env.fs(ev)), Nu.DistinctKeys(Lk.Source.bodies(I.Env.c(ev)))))))

def funs.in(ds: Mr.Fns(), +fs: Mr.Fns(), h: Mr.More(ds, fs)) -> Gc.Funs.in(ds, fs):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{Nt.Fun{_, _, _}, +rest} Tuple{a, b}:
      (a, funs.in(rest, fs, b))

def host(+ms: Lw.Marks(), +y: Rt.Layout, +st: Bls(), +ps: Pts(), +e: {ms == Pr.Marks(y, st, ps) : Lw.Marks()}) -> {Lr.Marks.has_host(ms) == True{} : Bool}:
  %Equal.sym(Lw.Marks(), ms, Pr.Marks(y, st, ps), e) : {Lr.Marks.has_host(_) == True{} : Bool}
  Ln.host.program(y, st, ps)

def distinct(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, h: Ic.ProgEnv(c, ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), ms, v)) -> Nu.DistinctKeys(Lk.Source.bodies(c)):
  (_, (_, (_, (_, (_, (_, (d, _))))))) = h
  d

def more(+y: Rt.Layout, +st: Bls(), +ps: Pts(), +d: Nu.DistinctKeys(Lk.Source.bodies(Pr.Source(y, st, ps)))) -> Mr.More(Bl.Lane.fs(Ss.Fix{y, Gc.Lim.none{}, 0n, st, ps}), Wi.All(y, st, ps)):
  +as = Wi.app(Rl.Runtime.funs(y), Sl.Blocks.sel(st))
  +qs = Nt.Parts.funs(Pr.Parts.both(ps))
  +old = Nt.Parts.funs(Raw.Parts.sel(ps))
  Wi.more(Wi.app(as, old), Wi.All(y, st, ps), Wi.once(y, st, ps, d), Wi.each.app(as, old, Wi.app(as, qs), Wi.each.left(as, qs), Wi.each.right(as, qs, old, Wi.parts(ps))))

def runtime(+y: Rt.Layout, +st: Bls(), +ps: Pts(), +d: Nu.DistinctKeys(Lk.Source.bodies(Pr.Source(y, st, ps)))) -> Mr.More(Rl.Runtime.funs(y), Wi.All(y, st, ps)):
  +rs = Rl.Runtime.funs(y)
  +ss = Sl.Blocks.sel(st)
  +qs = Nt.Parts.funs(Pr.Parts.both(ps))
  Wi.more(rs, Wi.All(y, st, ps), Wi.once(y, st, ps, d), Wi.each.grow(rs, Wi.app(rs, ss), qs, Wi.each.left(rs, ss)))

# LEMMA
def setting(g: N.Prog, x: Ss.Fix, +v: Mm.Buffers, h: Tu.Prog.has(g, x, v)) -> Hp.Ex(List<&2, Nat>, ds => Gc.And(Setting(Env(g, x, ds), g, x), I.Env.pe(Env(g, x, ds), v))):
  match g x h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Ss.Fix{+z, +lq, +max, +st, +ps} Tuple{Tuple{+ey, _}, Tuple{Tuple{+em, _}, Tuple{Tuple{+et, _}, Tuple{+ds, +pe}}}}:
      +pz = {(%Equal.sym(Rt.Layout, z, y, ey) : Ic.ProgEnv(Pr.Source(_, st, ps), ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), Ln.Marks(ms), v); pe) : Ic.ProgEnv(Pr.Source(z, st, ps), ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), Ln.Marks(ms), v)}
      +d = {distinct(Pr.Source(z, st, ps), ds, top, n, Ln.Marks(ms), v, pz) : Nu.DistinctKeys(Lk.Source.bodies(Pr.Source(z, st, ps)))}
      (ds, ((({==}, {==}), ((host(ms, y, st, ps, em), et), (more(z, st, ps, d), (Wy.runs.of(z, Wi.All(z, st, ps), funs.in(Rl.Runtime.funs(z), Wi.All(z, st, ps), runtime(z, st, ps, d))), d)))), pz))

# The start of a function
# -----------------------

def one.page(+y: Rt.Layout, +n: Nat, +e: {y == Tn.layout() : Rt.Layout}, h: Gc.Le(Rt.Layout.pages(y), n)) -> Gc.Le(1n, n):
  Ar.some(n, (%e : Gc.Le(Rt.Layout.pages(_), n); h))

def Here.eng(h: Ss.Here) -> Hp.Eng:
  match h:
    case Ss.Here{_, _, +g, _, _}:
      g

def least(x: Ss.Fix, p: Bl.Where, h: Ss.Here, +zs: Gc.Tree, +e: {Gd.Fix.layout(x) == Tn.layout() : Rt.Layout}, t: Bl.Lane.tight(x, p, h, zs)) -> Gc.Le(1n, Hp.Eng.pages(Here.eng(h))):
  match x p h t:
    case Ss.Fix{+y, _, _, _, _} Bl.Where{_, _, _, _, _, _} Ss.Here{_, _, +g, _, _} Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{le, _}}}}}}, _}}:
      one.page(y, Hp.Eng.pages(g), e, le)

# what the buffers of the first lane have
def pages.at(+v: Mm.Buffers, +b: U32, h: Hp.Ex(U32, q => Gc.And(Fo.Pages(v, b, q), Gc.Le(U32.to_nat(q), N.Pages.all())))) -> Hp.Ex(U32, q => Fo.Pages(v, b, q)):
  (+q, (p, _)) = h
  (q, p)

def paged(+two: Nat, +v: Mm.Buffers, +m: Bl.Words(), h: Tu.Buffers.fit(0n, two, v, m)) -> Fo.Paged(True{}, two, v):
  ((_, ft), (_, (_, (p1, p2)))) = h
  (Re.fits.wide(Sc.Slice.size(two), ft), (pages.at(v, 1, p1), pages.at(v, 2, p2)))

def bound1(+two: Nat, +v: Mm.Buffers, +m: Bl.Words(), h: Tu.Buffers.fit(0n, two, v, m)) -> Gw.SizeBound(v, 1, Md.Unasked()):
  (_, (_, (_, (p1, _)))) = h
  Hb.bound(Md.Unasked(), {==}, v, 1, pages.at(v, 1, p1))

def bound2(+two: Nat, +v: Mm.Buffers, +m: Bl.Words(), h: Tu.Buffers.fit(0n, two, v, m)) -> Gw.SizeBound(v, 2, Md.Unasked()):
  (_, (_, (_, (_, p2)))) = h
  Hb.bound(Md.Unasked(), {==}, v, 2, pages.at(v, 2, p2))

def ready(+c: Ss.Call, +ds: List<&2, Nat>, +top: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +src: Rp.Source, +w: Nt.Wd, z: S.Cpu, +v: Mm.Buffers, cs: S.Cells, s: S.Space, p: Bl.Where, e: Hp.Eng, +ws: Bl.Words(), +y0: Rt.Layout, +bs: S.Blocks(), +two: Nat,
  +en: {n == Ln.Nums.of(n, ms) : Lr.Nums}, +pe: Ic.ProgEnv(src, ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), Ln.Marks(ms), v), +et: {two == Nat.double(top) : Nat}, +host: {Lr.Marks.has_host(ms) == True{} : Bool},
  h: N.Call.at(n, ms, top, 0n, c, w, z, v, cs, s), wb: Tu.Words.at(N.Prog{bs, n, y0, top, two, ms}, z, v, ws), eg: Tu.Engine.is(0n, p, v, e), rg: Tu.Regs.fit(p, n, v), +bf: Tu.Buffers.fit(0n, two, v, S.Cells.mem(cs)), +one: Gc.Le(1n, Hp.Eng.pages(e))) ->
  Ln.Ready(src, ds, top, n, ms, Nil{}, Md.Unasked(), v, State(s, p, S.Cells.mem(cs), e), Ss.Call.fn(c), ws, z):
  match z cs s p e h wb eg rg bf one:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} S.Cells{+m, +sh, +no, +ls} S.Space{+start, +lim, +base, +old, +r, +lay} Bl.Where{_, +us, _, _, _, _} Hp.Eng{+pg, _, _} h wb Tuple{d, _} rg +bf +one:
      Ln.first(c, ds, top, n, ms, Nil{}, Md.Unasked(), src, w, pc, fp, alt, sp, acc, v, m, sh, no, ls, start, lim, base, old, r, lay, us, ws, pg, en, pe, h, wb, rg, (%et : Tu.Buffers.fit(0n, _, v, m); bf), host, d, bound1(two, v, m, bf), bound2(two, v, m, bf), one)

def joined(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +n: Lr.Nums, +ms: Lr.Marks(), +v: Mm.Buffers, +st: I.St, +f: Nt.Fn, +ws: Bl.Words(), +z: S.Cpu, fr: Wy.Fresh(f, Nat.double(top), v), pg: Fo.Paged(True{}, Nat.double(top), v), h: Ln.Ready(c, ds, top, n, ms, Nil{}, Md.Unasked(), v, st, f, ws, z)) ->
  Wy.Begins(Ln.Env.of(c, ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), Ln.Marks(ms), Nil{}, Md.Unasked()), st, f, ws, z, v):
  (a, (b, r)) = h
  (Oh.stands(Ln.Env.of(c, ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), Ln.Marks(ms), Nil{}, Md.Unasked()), st, v, a), (fr, ((b, pg), r)))

# LEMMA
def begins(g: N.Prog, x: Ss.Fix, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +ws: Bl.Words(), +ds: List<&2, Nat>, +wd: Nt.Wd, +hs: Tu.Prog.has(g, x, v), +pe: I.Env.pe(Env(g, x, ds), v), h: N.Prog.calls(g, 0n, c, wd, z, v, cs, s), wb: Tu.Words.at(g, z, v, ws), eg: Tu.Engine.is(0n, p, v, e), ft: Tu.Fits(0n, g, p, v, S.Cells.mem(cs)), +one: Gc.Le(1n, Hp.Eng.pages(e)), fr: Tu.Fresh(g, c, v)) ->
  Wy.Begins(Env(g, x, ds), State(s, p, S.Cells.mem(cs), e), Ss.Call.fn(c), ws, z, v):
  match g x hs pe h wb ft fr:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Ss.Fix{+a, +lq, +max, +st, +ps} Tuple{Tuple{_, _}, Tuple{Tuple{+em, +en}, Tuple{Tuple{+et, _}, _}}} +pe h wb Tuple{rg, +bf} Tuple{Tuple{bk, _}, sc}:
      joined(Pr.Source(a, st, ps), ds, top, n, ms, v, State(s, p, S.Cells.mem(cs), e), Ss.Call.fn(c), ws, z, (bk, (%et : N.Scan.none(v, _); sc)), (%et : Fo.Paged(True{}, _, v); paged(two, v, S.Cells.mem(cs), bf)),
        ready(c, ds, top, n, ms, Pr.Source(a, st, ps), wd, z, v, cs, s, p, e, ws, y, bs, two, en, pe, et, host(ms, y, st, ps, em), h, wb, eg, rg, bf, one))
