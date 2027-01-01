# Where Ways.law starts for a lane at its call
# ============================================
#
# For Turns.law of ./lanes_turns.bend. Given says that the lane l stands at the call c; Ways.law of ./lanes_ways.bend asks that the machine is before the function of c, in an environment of the link (Begins).
# The source is that of the linked program (Pr.Source), with all its functions: ./lanes_wider_runs.bend carries the runs of Native over. The first lane has a host that gives 65535 pages; another lane is a program without a host (Mark.lane).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as Rg
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as St
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/contracts.bend as Ic
import ../../Machine/proofs/group.bend as Sl
import ./lane_named.bend as Nm
import ./lane_called.bend as Lc
import ./lanes_here_slice.bend as Hs
import ./lanes_records.bend as Rc
import ./lanes_words.bend as Lw
import ./lanes_program.bend as Pr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_follow.bend as Fo
import ./lanes_turns.bend as Tu
import ./lanes_link.bend as Lk
import ./lanes_says.bend as Sy
import ../../Link/proofs/lane_start.bend as Ls
import ./lanes_ways.bend as Wy

def Words() -> Data:
  List<&2, Nt.Wd>

# The pages
# ---------

def page.one(p: Nat, +w: Nat, h: Gc.Le(8n, Nat.mul(p, w))) -> Gc.Le(1n, p):
  match p:
    case 0n:
      K.ff(Gc.Le(1n, 0n), h)
    case 1n+p0:
      K.le.of_zero(p0)

# the pages with which Native runs: those of the piece, for a lane that has one
def Pages(p: Bl.Where, +e: Hp.Eng) -> Nat:
  match p:
    case Bl.Where{_, _, _, _, _, far}:
      Hp.Eng.pages(Bl.Far.eng(far, e))

# a layout whose pages have its old space has a page
def layout.one(+y: Rt.Layout, h: Gc.Layout.fine(y), +o: Gc.Le(8n, Rt.Layout.old(y))) -> Gc.Le(1n, Rt.Layout.pages(y)):
  (_, (_, (_, (+a, _)))) = h
  page.one(Rt.Layout.pages(y), Nt.Page.words(), K.le.trans(8n, Rt.Layout.old(y), Nat.mul(Rt.Layout.pages(y), Nt.Page.words()), o, a))

def far.one(far: Maybe<&2, Nat>, +g: Hp.Eng, +ks: Bl.Spots(), +one: Gc.Le(1n, Hp.Eng.pages(g)), h: Bl.Far.fine(far, g, ks)) -> Gc.Le(1n, Hp.Eng.pages(Bl.Far.eng(far, g))):
  match far h:
    case None{} _:
      one
    case Some{+n} Tuple{_, Tuple{le, _}}:
      K.le.trans(1n, Hp.Eng.pages(g), n, one, le)

# LEMMA: Native has a page at least
def one(x: Ss.Fix, p: Bl.Where, s: S.Space, +m: Words(), +e: Hp.Eng, +zs: Gc.Tree, fine: Nm.Fix.fine(x), la: Bl.Fix.lanes(x), h: Bl.Lane.tight(x, p, Bl.Space.here(s, m, e), zs)) -> Li.Le(1n, Pages(p, e)):
  match x p s fine la h:
    case Ss.Fix{+y, _, _, _, _} Bl.Where{_, _, +ks, _, _, +far} S.Space{_, _, _, _, _, S.Lay{_, _}} Tuple{f, _} Tuple{_, Tuple{_, Tuple{+o, _}}} Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+le, _}}}}}}, Tuple{ff, _}}}:
      far.one(far, e, ks, K.le.trans(1n, Rt.Layout.pages(y), Hp.Eng.pages(e), layout.one(y, f, o), le), ff)

# The first lane
# --------------

def bound(+h: Bool, +v: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, c: St.Counts(h, v, b, i, p)) -> Gw.SizeBound(v, b, Md.Unasked()):
  (+q, (_, (+l, (e, _)))) = c
  (q, (e, (l, Lc.q.most(q, l))))

def some.of(-v: Mm.Buffers, -b: U32, h: Hp.Ex(U32, q => Gc.And(Fo.Pages(v, b, q), Gc.Le(U32.to_nat(q), N.Pages.all())))) -> Hp.Ex(U32, q => Fo.Pages(v, b, q)):
  (+q, (a, _)) = h
  (q, a)

def some.pages(+h: Bool, +v: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, c: St.Counts(h, v, b, i, p)) -> Hp.Ex(U32, q => Fo.Pages(v, b, q)):
  some.of(v, b, Hs.pages(h, v, b, i, p, c))

# The start
# ---------

# the marks of the link, for the lane l
def Marks.of(l: Nat, +ms: Lr.Marks()) -> Lr.Marks():
  match l:
    case 0n:
      ms
    case 1n+_:
      Con{Lr.Mark.lane{}, ms}

# the word of its host: the first lane has one that gives pages, another one has the most pages max
def Most(l: Nat, +max: Nat) -> U32:
  match l:
    case 0n:
      Md.Unasked()
    case 1n+_:
      U32.add(65536, U32.from_nat(max))

def Env(+l: Nat, g: N.Prog, +x: Ss.Fix, +e: Hp.Eng, +ds: List<&2, Nat>) -> I.Env:
  match g:
    case N.Prog{_, +n, _, +top, _, +ms}:
      Lk.Env.of(Lk.Fix.source(x), ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), Lk.Marks(Marks.of(l, ms)), Nil{}, Most(l, Hp.Eng.max(e)))

def State(p: Bl.Where, s: S.Space, +m: Words(), +e: Hp.Eng) -> I.St:
  match p s:
    case Bl.Where{+q, +us, +ks, +w, +k, +far} S.Space{_, _, _, _, +r, _}:
      I.St{m, Lk.Regs(r, us), Pages(Bl.Where{q, us, ks, w, k, far}, e)}

# what Ways.law asks of the environment alone
def Env.ok(+l: Nat, +ev: I.Env) -> Data:
  Gc.And({I.Env.xs(ev) == Nil{} : Md.Bytes()}, Gc.And({Md.Plain(I.Env.most(ev)) == False{} : Bool}, Gc.And({Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, {Sy.Is.first(l) == Lr.Nums.has_host(I.Env.n(ev)) : Bool})))

def Begin(+l: Nat, +g: N.Prog, +x: Ss.Fix, +f: Nt.Fn, +z: S.Cpu, +v: Mm.Buffers, +m: Words(), +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +ws: Words()) -> Data:
  Hp.Ex(List<&2, Nat>, ds => Gc.And(Env.ok(l, Env(l, g, x, e, ds)), Wy.Begins(Env(l, g, x, e, ds), State(p, s, m, e), f, ws, z, v)))

# the parts of Begins, from Ready of ./lanes_link.bend
def begins(+ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Words(), +z: S.Cpu, +v: Mm.Buffers, fr: Wy.Fresh(f, Nat.double(I.Env.top(ev)), v), pa: Fo.Paged(Md.Has.host(I.Env.most(ev)), Nat.double(I.Env.top(ev)), v),
  h: Gc.And(Ls.Stands(ev, st, v), Gc.And(I.Env.pe(ev, v), Hp.Ex(Bool, bank => Hp.Ex(U32, at_f => Gc.And(St.Words(us, I.Env.n(ev), v, 0, Fr.Fp(1n, I.Env.top(ev), bank)), Gc.And(Lr.Place.at(I.Env.n(ev), f, at_f),
    {z == S.Cpu{U32.inc(at_f), Gr.U(Fr.Fp(1n, I.Env.top(ev), bank)), Gr.U(Fr.Alt(1n, I.Env.top(ev), bank)), 1, 4294967295} : S.Cpu}))))))) -> Wy.Begins(ev, st, f, us, z, v):
  (a, (b, c)) = h
  (a, (fr, ((b, pa), c)))

def first.of(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +ms: Lr.Marks(), +x: Ss.Fix, +c: Ss.Call, +w: Nt.Wd, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +m: Words(), +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>,
  +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +lay: S.Lay, +q: Rg.Places, +us: Words(), +ks: Bl.Spots(), +w0: Nat, +k: Nat, +e: Hp.Eng, +ws: Words(), +host: {Lr.Marks.has_host(ms) == True{} : Bool}, +en: {n == Lk.Nums.of(n, ms) : Lr.Nums}, kn: Lk.Known(Lk.Fix.source(x), top, Lw.Nums.ps(n), Lw.Nums.ls(n), ms, v),
  +one: Li.Le(1n, Hp.Eng.pages(e)), h: N.Call.at(n, ms, top, 0n, c, w, S.Cpu{pc, fp, alt, sp, acc}, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, lay}),
  +wb: Tu.Words.at(N.Prog{Nil{}, n, Rt.Layout{0, 0, 0, 0, 0, 0, 0, 0n}, top, 0n, ms}, S.Cpu{pc, fp, alt, sp, acc}, v, ws), rg: Tu.Regs.fit(Bl.Where{Rg.Places{0n, 0n, 0n}, us, Nil{}, 0n, 0n, None{}}, n, v), +bf: Tu.Buffers.fit(0n, Nat.double(top), v, m),
  +d: St.Counts(True{}, v, 1, Nu.n16(), Hp.Eng.pages(e)), +d2: Hp.Ex(Nat, i => Hp.Ex(Nat, p2 => St.Counts(True{}, v, 2, i, p2))), fr: Wy.Fresh(Ss.Call.fn(c), Nat.double(top), v)) ->
  Begin(0n, N.Prog{bs, n, y, top, Nat.double(top), ms}, x, Ss.Call.fn(c), S.Cpu{pc, fp, alt, sp, acc}, v, m, S.Space{start, lim, base, old, r, lay}, Bl.Where{q, us, ks, w0, k, None{}}, e, ws):
  (+ds, +pe) = kn
  ((_, +ft), _) = bf
  (+i2, (+p2, +c2)) = d2
  (ds, (({==}, ({==}, (Equal.sym(Bool, Lr.Marks.has_host(ms), True{}, host), Equal.sym(Bool, Lr.Marks.has_host(ms), True{}, host)))),
    begins(Lk.Env.of(Lk.Fix.source(x), ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), Lk.Marks(ms), Nil{}, Md.Unasked()), I.St{m, Lk.Regs(r, us), Hp.Eng.pages(e)}, Ss.Call.fn(c), ws, S.Cpu{pc, fp, alt, sp, acc}, v, fr,
      (Rc.fits.wide(Sl.Slice.size(Nat.double(top)), ft), (some.pages(True{}, v, 1, Nu.n16(), Hp.Eng.pages(e), d), some.pages(True{}, v, 2, i2, p2, c2))),
      Lk.first(c, ds, top, n, ms, Nil{}, Md.Unasked(), Lk.Fix.source(x), w, pc, fp, alt, sp, acc, v, m, shown, notes, ss, start, lim, base, old, r, lay, us, ws, Hp.Eng.pages(e), en, pe, h, wb, rg, bf, host, d,
        bound(True{}, v, 1, Nu.n16(), Hp.Eng.pages(e), d), bound(True{}, v, 2, i2, p2, c2), one))))
