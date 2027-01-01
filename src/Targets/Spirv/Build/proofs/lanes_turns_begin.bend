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
import ./lanes_turns_most.bend as Mo
import ../../../../Shared/proofs/numop.bend as Qo
import ../../../../Shared/proofs/num.bend as Nmf
import ./lanes_turns_valid.bend as Vl
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../Link/proofs/alike_lane.bend as Al
import ../../../../Shared/proofs/nat.bend as Na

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
      Mo.Most(max)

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
  +d: St.Counts(True{}, v, 1, Nu.n16(), Hp.Eng.pages(e)), +d2: Hp.Ex(Nat, i => Hp.Ex(Nat, p2 => St.Counts(True{}, v, 2, i, p2))), fr: Wy.Fresh(Ss.Call.fn(c), Nat.double(top), v), +w1: S.Control.is(v, 1, 0)) ->
  Begin(0n, N.Prog{bs, n, y, top, Nat.double(top), ms}, x, Ss.Call.fn(c), S.Cpu{pc, fp, alt, sp, acc}, v, m, S.Space{start, lim, base, old, r, lay}, Bl.Where{q, us, ks, w0, k, None{}}, e, ws):
  (+ds, +pe) = kn
  ((_, +ft), _) = bf
  (+i2, (+p2, +c2)) = d2
  (ds, (({==}, ({==}, (Equal.sym(Bool, Lr.Marks.has_host(ms), True{}, host), Equal.sym(Bool, Lr.Marks.has_host(ms), True{}, host)))),
    begins(Lk.Env.of(Lk.Fix.source(x), ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), Lk.Marks(ms), Nil{}, Md.Unasked()), I.St{m, Lk.Regs(r, us), Hp.Eng.pages(e)}, Ss.Call.fn(c), ws, S.Cpu{pc, fp, alt, sp, acc}, v, fr,
      (Rc.fits.wide(Sl.Slice.size(Nat.double(top)), ft), (some.pages(True{}, v, 1, Nu.n16(), Hp.Eng.pages(e), d), some.pages(True{}, v, 2, i2, p2, c2))),
      Lk.first(c, ds, top, n, ms, Nil{}, Md.Unasked(), Lk.Fix.source(x), w, pc, fp, alt, sp, acc, v, m, shown, notes, ss, start, lim, base, old, r, lay, us, ws, Hp.Eng.pages(e), en, pe, h, wb, rg, bf, w1, host, d,
        bound(True{}, v, 1, Nu.n16(), Hp.Eng.pages(e), d), bound(True{}, v, 2, i2, p2, c2), one))))

# Another lane
# ------------

def Away(+ms: Lr.Marks()) -> Lr.Marks():
  Lk.Marks(Con{Lr.Mark.lane{}, ms})

def words.away(+ws: Words(), +pl: Pl.Places, +ls: Lb.Labels, +ms: Lr.Marks(), +v: Mm.Buffers, +b: U32, +i: Nat, h: St.Words(ws, Lr.Nums{pl, ls, ms}, v, b, i)) -> St.Words(ws, Lr.Nums{pl, ls, Away(ms)}, v, b, i):
  Al.words.near(ws, pl, ls, ms, Away(ms), {==}, v, b, i, h)

def bound.away(+most: U32, +no: {Md.Has.host(most) == False{} : Bool}, +h: Bool, +v: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, c: St.Counts(h, v, b, i, p)) -> Gw.SizeBound(v, b, most):
  (+q, (_, (+l, (e, _)))) = c
  (q, (e, (l, (%Equal.sym(Bool, Md.Has.host(most), False{}, no) : Bool.pick(Data, _, Li.Le(q, U32.to_nat(Md.Cap(most))), Unit); Unit{}))))

# the count of the pages of the piece: control says 0 of it
def counts.of(+v: Mm.Buffers, +n: Nat, +u: U32, +o: {U32.is_lt(u, 65536) == True{} : Bool}, e: {W.Size(v, 1) == Some{U32.mul(u, 16384)} : Maybe<&2, U32>}, le: Gc.Le(n, U32.to_nat(u)), c: St.Counts(False{}, v, 1, 16n, 0n)) -> St.Counts(False{}, v, 1, Nu.n16(), n):
  (_, (_, (_, (_, (a, b))))) = c
  (U32.to_nat(u), (le, (Qo.lt.nat(u, 65536, o), ((%Equal.sym(U32, U32.from_nat(U32.to_nat(u)), u, Na.from.to(u)) : {W.Size(v, 1) == Some{U32.mul(_, 16384)} : Maybe<&2, U32>}; e), (a, b)))))

def paged.away(+most: U32, +no: {Md.Has.host(most) == False{} : Bool}, +top: Nat, +v: Mm.Buffers, +ft: {Nmf.fits(Nu.n30(), Sl.Slice.size(Nat.double(top))) == True{} : Bool}, +u: U32, +pa: Fo.Pages(v, 1, u), +i: Nat, +p: Nat, c: St.Counts(False{}, v, 2, i, p)) -> Fo.Paged(Md.Has.host(most), Nat.double(top), v):
  (+q, (_, (_, (+e, _)))) = c
  %Equal.sym(Bool, Md.Has.host(most), False{}, no) : Fo.Paged(_, Nat.double(top), v)
  (Rc.fits.wide(Sl.Slice.size(Nat.double(top)), ft), ((u, pa), (U32.mul(U32.from_nat(q), 16384), e)))

def other.of(+l: Nat, +bs: S.Blocks(), +pl: Pl.Places, +ls: Lb.Labels, +m0: Lr.Marks(), +y: Rt.Layout, +top: Nat, +ms: Lr.Marks(), +x: Ss.Fix, +c: Ss.Call, +w: Nt.Wd, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +m: Words(), +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>,
  +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +lay: S.Lay, +q: Rg.Places, +us: Words(), +ks: Bl.Spots(), +w0: Nat, +k: Nat, +n: Nat, +e: Hp.Eng, +ws: Words(), +host: {Lr.Marks.has_host(ms) == True{} : Bool}, +em: {m0 == ms : Lr.Marks()}, kn: Hp.Ex(List<&2, Nat>, ds => Ic.ProgEnv(Lk.Fix.source(x), ds, top, pl, ls, Away(ms), v)),
  +one: Li.Le(1n, n), h: N.Call.at(Lr.Nums{pl, ls, m0}, ms, top, 1n+l, c, w, S.Cpu{pc, fp, alt, sp, acc}, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, lay}),
  wb: Tu.Words.at(N.Prog{Nil{}, Lr.Nums{pl, ls, m0}, Rt.Layout{0, 0, 0, 0, 0, 0, 0, 0n}, top, 0n, ms}, S.Cpu{pc, fp, alt, sp, acc}, v, ws), rg: Tu.Regs.fit(Bl.Where{Rg.Places{0n, 0n, 0n}, us, Nil{}, 0n, 0n, None{}}, Lr.Nums{pl, ls, m0}, v), bf: Tu.Buffers.fit(1n+l, Nat.double(top), v, m),
  +ma: Gc.Le(Hp.Eng.max(e), N.Pages.all()), pg: Hp.Ex(U32, u => Gc.And(Fo.Pages(v, 1, u), Gc.Le(n, U32.to_nat(u)))), fr: Wy.Fresh(Ss.Call.fn(c), Nat.double(top), v), +w1: S.Control.is(v, 1, 0)) ->
  Begin(1n+l, N.Prog{bs, Lr.Nums{pl, ls, m0}, y, top, Nat.double(top), ms}, x, Ss.Call.fn(c), S.Cpu{pc, fp, alt, sp, acc}, v, m, S.Space{start, lim, base, old, r, lay}, Bl.Where{q, us, ks, w0, k, Some{n}}, e, ws):
  (+ds, +pe) = kn
  (_, (+at, (_, ((+e1, _), (+pl2, (+e2, (_, (_, (mm, ((rr, _), (_, ((_, (((ar, +c2), (z0, _)), +c1)), (_, (+e3, (+calm, _))))))))))))))) = h
  (+bank, ((+f1, +f2), wx)) = wb
  (b1, (b2, b3)) = rg
  ((+sz, +ft), (+r4, _)) = bf
  (+u, ((+o, +ez), +le)) = pg
  +max = Hp.Eng.max(e)
  +no = Mo.no.host(max, ma)
  (ds, (({==}, (Mo.no.plain(max, ma), (no, {==}))),
    begins(Lk.Env.of(Lk.Fix.source(x), ds, top, pl, ls, Away(ms), Nil{}, Mo.Most(max)), I.St{m, Lk.Regs(r, us), n}, Ss.Call.fn(c), ws, S.Cpu{pc, fp, alt, sp, acc}, v, fr, paged.away(Mo.Most(max), no, top, v, ft, u, (o, ez), 18n, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())), c2),
      (Lk.slice(Lk.Fix.source(x), ds, top, pl, ls, Away(ms), Nil{}, Mo.Most(max), v, m, r, us, n, sz, ft, r4, calm, w1,
          words.away(Gc.Regs.words(r), pl, ls, ms, v, 0, 8n, (%em : St.Words(Gc.Regs.words(r), Lr.Nums{pl, ls, _}, v, 0, 8n); rr)), (words.away(us, pl, ls, ms, v, 0, 16n, (%em : St.Words(us, Lr.Nums{pl, ls, _}, v, 0, 16n); b1)), (b2, b3)), words.away(m, pl, ls, ms, v, 1, 0n, mm),
          counts.of(v, n, u, o, ez, le, c1), (words.away(Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), pl, ls, ms, v, 2, 0n, (%em : St.Words(Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), Lr.Nums{pl, ls, _}, v, 2, 0n); ar)), c2), z0,
          bound.away(Mo.Most(max), no, False{}, v, 1, 16n, 0n, c1), bound.away(Mo.Most(max), no, False{}, v, 2, 18n, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())), c2), one),
        (pe, (bank, (at, (words.away(ws, pl, ls, ms, v, 0, Fr.Fp(1n, top, bank), (%em : St.Words(ws, Lr.Nums{pl, ls, _}, v, 0, Fr.Fp(1n, top, bank)); wx)), (pl2, Lk.cpu.of(pc, fp, alt, sp, acc, U32.inc(at), Gr.U(Fr.Fp(1n, top, bank)), Gr.U(Fr.Alt(1n, top, bank)), e2, f1, f2, e1, e3))))))))))

# The start of a lane from Given
# ------------------------------

def host.of(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lr.Marks(), x: Ss.Fix, +v: Mm.Buffers, h: Tu.Prog.has(N.Prog{bs, n, y, top, two, ms}, x, v)) -> {Lr.Marks.has_host(ms) == True{} : Bool}:
  match x h:
    case Ss.Fix{_, _, _, +st, +ps} Tuple{_, Tuple{Tuple{e, _}, _}}:
      %Equal.sym(Lr.Marks(), ms, Pr.Marks(y, st, ps), e) : {Lr.Marks.has_host(_) == True{} : Bool}
      Lk.host.program(y, st, ps)

def known.away(x: Ss.Fix, +top: Nat, +pl: Pl.Places, +ls: Lb.Labels, +ms: Lr.Marks(), +v: Mm.Buffers, fine: Nm.Fix.fine(x), +host: {Lr.Marks.has_host(ms) == True{} : Bool}, h: Lk.Known(Lk.Fix.source(x), top, pl, ls, ms, v)) ->
  Hp.Ex(List<&2, Nat>, ds => Ic.ProgEnv(Lk.Fix.source(x), ds, top, pl, ls, Away(ms), v)):
  match x fine h:
    case Ss.Fix{+y, _, _, +st, +ps} Tuple{+f, _} Tuple{+ds, pe}:
      (ds, Vl.env(y, st, ps, ds, top, pl, ls, ms, v, f, host, pe))

def far.none(+n: Nat, -Q: Data, h: Gc.Alt(Gc.And({0n == 0n : Nat}, {Some{n} == None{} : Maybe<&2, Nat>}), Gc.And(Gc.Le(1n, 0n), Hp.Ex(Nat, k => {Some{n} == Some{k} : Maybe<&2, Nat>})))) -> Q:
  match h:
    case Inl{Tuple{_, e}}:
      K.none.some(Nat, Q, n, Equal.sym(Maybe<&2, Nat>, Some{n}, None{}, e))
    case Inr{Tuple{f, _}}:
      K.ff(Q, f)

def marks.eq(+pl: Pl.Places, +ls: Lb.Labels, +m0: Lr.Marks(), +ms: Lr.Marks(), e: {Lr.Nums{pl, ls, m0} == Lr.Nums{pl, ls, ms} : Lr.Nums}) -> {m0 == ms : Lr.Marks()}:
  Equal.cong(Lr.Nums, Lr.Marks(), n => Lr.Nums.marks(n), Lr.Nums{pl, ls, m0}, Lr.Nums{pl, ls, ms}, e)

def arrays.count(+m: Words(), +pl: Pl.Places, +ls: Lb.Labels, +m0: Lr.Marks(), +v: Mm.Buffers, +host: {Lr.Marks.has_host(m0) == True{} : Bool}, h: St.Arrays(Nt.Mem.get(m, Nt.Flat.at()), Lr.Nums{pl, ls, m0}, v)) -> Hp.Ex(Nat, i => Hp.Ex(Nat, p2 => St.Counts(True{}, v, 2, i, p2))):
  (_, c) = h
  (Nu.n18(), (Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())), St.counts.mine(Lr.Marks.has_host(m0), host, v, 2, Nu.n18(), Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())), c)))

def call.count(+n: Lr.Nums, +ms: Lr.Marks(), +top: Nat, +c: Ss.Call, +w: Nt.Wd, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +m: Words(), +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +lay: S.Lay,
  h: N.Call.at(n, ms, top, 0n, c, w, S.Cpu{pc, fp, alt, sp, acc}, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, lay})) -> St.Arrays(Nt.Mem.get(m, Nt.Flat.at()), n, v):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (((fl, _), _), _)))))))))))) = h
  fl

def fresh.of(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lr.Marks(), +c: Ss.Call, +v: Mm.Buffers, +t: {two == Nat.double(top) : Nat}, h: Tu.Fresh(N.Prog{bs, n, y, top, two, ms}, c, v)) -> Wy.Fresh(Ss.Call.fn(c), Nat.double(top), v):
  ((a, _), b) = h
  (a, (%t : N.Scan.none(v, _); b))

def start.with(l: Nat, +bs: S.Blocks(), +pl: Pl.Places, +ls: Lb.Labels, +m0: Lr.Marks(), +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lr.Marks(), +x: Ss.Fix, +c: Ss.Call, +w: Nt.Wd, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +m: Words(), +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>,
  +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +lay: S.Lay, +q: Rg.Places, +us: Words(), +ks: Bl.Spots(), +w0: Nat, +k: Nat, far: Maybe<&2, Nat>, +e: Hp.Eng, +ws: Words(), +host: {Lr.Marks.has_host(ms) == True{} : Bool}, +em: {m0 == ms : Lr.Marks()}, +t: {two == Nat.double(top) : Nat}, +fine: Nm.Fix.fine(x), kn: Lk.Known(Lk.Fix.source(x), top, pl, ls, ms, v),
  +one: Li.Le(1n, Pages(Bl.Where{q, us, ks, w0, k, far}, e)), +h: N.Call.at(Lr.Nums{pl, ls, m0}, ms, top, l, c, w, S.Cpu{pc, fp, alt, sp, acc}, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, lay}),
  +wb: Tu.Words.at(N.Prog{Nil{}, Lr.Nums{pl, ls, m0}, Rt.Layout{0, 0, 0, 0, 0, 0, 0, 0n}, top, 0n, ms}, S.Cpu{pc, fp, alt, sp, acc}, v, ws), rg: Tu.Regs.fit(Bl.Where{Rg.Places{0n, 0n, 0n}, us, Nil{}, 0n, 0n, None{}}, Lr.Nums{pl, ls, m0}, v), +bf: Tu.Buffers.fit(l, two, v, m),
  wi: Bl.Where.is(l, y, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, lay}, Bl.Where{q, us, ks, w0, k, far}), en: Tu.Engine.is(l, Bl.Where{q, us, ks, w0, k, far}, v, e), fr: Wy.Fresh(Ss.Call.fn(c), Nat.double(top), v), +w1: S.Control.is(v, 1, 0)) ->
  Begin(l, N.Prog{bs, Lr.Nums{pl, ls, m0}, y, top, two, ms}, x, Ss.Call.fn(c), S.Cpu{pc, fp, alt, sp, acc}, v, m, S.Space{start, lim, base, old, r, lay}, Bl.Where{q, us, ks, w0, k, far}, e, ws):
  match l far wi en:
    case 0n None{} _ Tuple{+d, _}:
      +n = {Lr.Nums{pl, ls, m0} : Lr.Nums}
      +h0 = {(%Equal.sym(Lr.Marks(), m0, ms, em) : {Lr.Marks.has_host(_) == True{} : Bool}; host) : {Lr.Marks.has_host(m0) == True{} : Bool}}
      first.of(bs, n, y, top, ms, x, c, w, pc, fp, alt, sp, acc, v, m, shown, notes, ss, start, lim, base, old, r, lay, q, us, ks, w0, k, e, ws, host, Equal.cong(Lr.Marks(), Lr.Nums, a => Lr.Nums{pl, ls, a}, m0, ms, em), kn, one, h, wb, rg, (%t : Tu.Buffers.fit(0n, _, v, m); bf), d,
        arrays.count(m, pl, ls, m0, v, h0, call.count(n, ms, top, c, w, pc, fp, alt, sp, acc, v, m, shown, notes, ss, start, lim, base, old, r, lay, h)), fr, w1)
    case 0n Some{+n} Tuple{_, Tuple{_, Tuple{_, Tuple{_, al}}}} _:
      far.none(n, Begin(0n, N.Prog{bs, Lr.Nums{pl, ls, m0}, y, top, two, ms}, x, Ss.Call.fn(c), S.Cpu{pc, fp, alt, sp, acc}, v, m, S.Space{start, lim, base, old, r, lay}, Bl.Where{q, us, ks, w0, k, Some{n}}, e, ws), al)
    case 1n+_ None{} _ f:
      Empty.absurd(Begin(l, N.Prog{bs, Lr.Nums{pl, ls, m0}, y, top, two, ms}, x, Ss.Call.fn(c), S.Cpu{pc, fp, alt, sp, acc}, v, m, S.Space{start, lim, base, old, r, lay}, Bl.Where{q, us, ks, w0, k, None{}}, e, ws), f)
    case 1n+(+j) Some{+n} _ Tuple{+ma, pg}:
      other.of(j, bs, pl, ls, m0, y, top, ms, x, c, w, pc, fp, alt, sp, acc, v, m, shown, notes, ss, start, lim, base, old, r, lay, q, us, ks, w0, k, n, e, ws, host, em, known.away(x, top, pl, ls, ms, v, fine, host, kn), one, h, wb, rg, (%t : Tu.Buffers.fit(1n+j, _, v, m); bf), ma, pg, fr, w1)

def started(+l: Nat, +bs: S.Blocks(), +pl: Pl.Places, +ls: Lb.Labels, +m0: Lr.Marks(), +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lr.Marks(), +x: Ss.Fix, +c: Ss.Call, +w: Nt.Wd, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +m: Words(), +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>,
  +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +lay: S.Lay, +q: Rg.Places, +us: Words(), +ks: Bl.Spots(), +w0: Nat, +k: Nat, +far: Maybe<&2, Nat>, +e: Hp.Eng, +ws: Words(), +host: {Lr.Marks.has_host(ms) == True{} : Bool}, kn: Gc.And({two == Nat.double(top) : Nat}, Gc.And({Lr.Nums{pl, ls, m0} == Lr.Nums{pl, ls, ms} : Lr.Nums}, Lk.Known(Lk.Fix.source(x), top, pl, ls, ms, v))), +fine: Nm.Fix.fine(x),
  +one: Li.Le(1n, Pages(Bl.Where{q, us, ks, w0, k, far}, e)), +h: N.Call.at(Lr.Nums{pl, ls, m0}, ms, top, l, c, w, S.Cpu{pc, fp, alt, sp, acc}, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, lay}),
  +wb: Tu.Words.at(N.Prog{Nil{}, Lr.Nums{pl, ls, m0}, Rt.Layout{0, 0, 0, 0, 0, 0, 0, 0n}, top, 0n, ms}, S.Cpu{pc, fp, alt, sp, acc}, v, ws), rg: Tu.Regs.fit(Bl.Where{Rg.Places{0n, 0n, 0n}, us, Nil{}, 0n, 0n, None{}}, Lr.Nums{pl, ls, m0}, v), +bf: Tu.Buffers.fit(l, two, v, m),
  wi: Bl.Where.is(l, y, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, lay}, Bl.Where{q, us, ks, w0, k, far}), en: Tu.Engine.is(l, Bl.Where{q, us, ks, w0, k, far}, v, e), fr: Tu.Fresh(N.Prog{bs, Lr.Nums{pl, ls, m0}, y, top, two, ms}, c, v), +w1: S.Control.is(v, 1, 0)) ->
  Begin(l, N.Prog{bs, Lr.Nums{pl, ls, m0}, y, top, two, ms}, x, Ss.Call.fn(c), S.Cpu{pc, fp, alt, sp, acc}, v, m, S.Space{start, lim, base, old, r, lay}, Bl.Where{q, us, ks, w0, k, far}, e, ws):
  (+t, (+en2, kn2)) = kn
  start.with(l, bs, pl, ls, m0, y, top, two, ms, x, c, w, pc, fp, alt, sp, acc, v, m, shown, notes, ss, start, lim, base, old, r, lay, q, us, ks, w0, k, far, e, ws, host, marks.eq(pl, ls, m0, ms, en2), t, fine, kn2, one, h, wb, rg, bf, wi, en, fresh.of(bs, Lr.Nums{pl, ls, m0}, y, top, two, ms, c, v, t, fr), w1)

# LEMMA start
def start(+l: Nat, g: N.Prog, +x: Ss.Fix, +c: Ss.Call, z: S.Cpu, +v: Mm.Buffers, cs: S.Cells, s: S.Space, p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Words(), +o: Ss.Go, +fine: Nm.Fix.fine(x), la: Bl.Fix.lanes(x), h: Tu.Stands(g, x, l, c, z, v, cs, s, p, e, zs, ws, o), fr: Tu.Fresh(g, c, v), +w1: S.Control.is(v, 1, 0)) ->
  Begin(l, g, x, Ss.Call.fn(c), z, v, S.Cells.mem(cs), s, p, e, ws):
  match g z cs s p h:
    case N.Prog{+bs, Lr.Nums{+pl, +ls, +m0}, +y, +top, +two, +ms} S.Cpu{+pc, +fp, +alt, +sp, +acc} S.Cells{+m, +shown, +notes, +ss} S.Space{+a1, +a2, +a3, +a4, +r, +lay} Bl.Where{+q, +us, +ks, +w0, +k, +far} Tuple{+w, Tuple{_, Tuple{Tuple{ca, wa}, Tuple{wi, Tuple{ti, Tuple{_, Tuple{_, Tuple{+ph, Tuple{en, Tuple{rg, bf}}}}}}}}}}:
      started(l, bs, pl, ls, m0, y, top, two, ms, x, c, w, pc, fp, alt, sp, acc, v, m, shown, notes, ss, a1, a2, a3, a4, r, lay, q, us, ks, w0, k, far, e, ws, host.of(bs, Lr.Nums{pl, ls, m0}, y, top, two, ms, x, v, ph), Lk.known(bs, Lr.Nums{pl, ls, m0}, y, top, two, ms, x, v, ph), fine,
        one(x, Bl.Where{q, us, ks, w0, k, far}, S.Space{a1, a2, a3, a4, r, lay}, m, e, zs, fine, la, ti), ca, wa, rg, bf, wi, en, fr, w1)
