# The machine at the start of a function
# ======================================
#
# LAW start: Start.law of ./lanes_hops_law.bend. What the lane knows when it begins (Begins of ./lanes_ways.bend) holds for the buffers m of the model too: control is the one with 0 in the word 1, the code is the same, and the memory and the arrays have the same pages and words.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/floats/numbers.bend as Nq
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32.bend as Un
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/exp.bend as Ex
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_hop.bend as H
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/lane_floor.bend as Fl
import ../../Link/proofs/lane_start.bend as Ln
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ../../Link/proofs/ruled_keep.bend as Kq
import ../../Link/proofs/state.bend as Ls
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_block.bend as Bl
import ./lanes_bulk_scan.bend as Bs
import ./lanes_follow.bend as F
import ./lanes_follow_any.bend as Fa
import ./lanes_follow_plain.bend as Fp
import ./lanes_follow_swells.bend as Sw
import ./lanes_hops_arrive.bend as Ha
import ./lanes_hops_begin.bend as Hb
import ./lanes_hops_fine.bend as Fi
import ./lanes_hops_kept.bend as Hk
import ./lanes_hops_law.bend as Hl
import ./lanes_hops_ready.bend as Rd
import ./lanes_hops_step.bend as Hq
import ./lanes_like.bend as L
import ./lanes_mark_whole.bend as Wh
import ./lanes_now.bend as N
import ./lanes_one.bend as Oe
import ./lanes_one_holds.bend as Oh
import ./lanes_state.bend as S
import ./lanes_ways.bend as Wy

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# Control
# -------

def reads(+m: Mm.Buffers, +v: Mm.Buffers, +b: U32, +i: U32, e: {Mm.Buffers.at(m, b) == Mm.Buffers.at(v, b) : MB()}) -> {Me.Read(m, b, i) == Me.Read(v, b, i) : Mu()}:
  Equal.cong(MB(), Mu(), x => Maybe.bind(&2, Mm.Buffer, U32, x, c => Me.Read.of(c, i)), Mm.Buffers.at(m, b), Mm.Buffers.at(v, b), e)

def sizes(+m: Mm.Buffers, +v: Mm.Buffers, +b: U32, e: {Mm.Buffers.at(m, b) == Mm.Buffers.at(v, b) : MB()}) -> {W.Size(m, b) == W.Size(v, b) : Mu()}:
  Equal.cong(MB(), Mu(), x => W.Size.of(x), Mm.Buffers.at(m, b), Mm.Buffers.at(v, b), e)

def alls(n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +e: {Mm.Buffers.at(m, 0) == Mm.Buffers.at(v, 0) : MB()}) -> Sa.All(~L.Pt, ~L.Wd, L.Pt{m, v, False{}, False{}}, n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Inr{reads(m, v, 0, Gr.U(p), e)}, alls(p, m, v, e))

# y: the buffers of the lane with 0 in the word 1
def ctl(+top: Nat, +y: Mm.Buffers, +m: Mm.Buffers, +e: {Mm.Buffers.at(m, 0) == Mm.Buffers.at(y, 0) : MB()}, +s: Ln.Slice(top, y)) -> Hb.Ctl(Nat.double(top), False{}, False{}, y, m):
  +z = Rd.size.zero(top, y, s)
  (alls(Sl.Slice.size(Nat.double(top)), y, m, Equal.sym(MB(), Mm.Buffers.at(m, 0), Mm.Buffers.at(y, 0), e)), (z, Equal.trans(Mu(), W.Size(m, 0), W.Size(y, 0), Some{Gr.U(Sl.Slice.size(Nat.double(top)))}, sizes(m, y, 0, e), z)))

def slice.move(+top: Nat, +y: Mm.Buffers, +m: Mm.Buffers, +e: {Mm.Buffers.at(m, 0) == Mm.Buffers.at(y, 0) : MB()}, +s: Ln.Slice(top, y)) -> Ln.Slice(top, m):
  (Equal.trans(Mu(), W.Size(m, 0), W.Size(y, 0), Some{Gr.U(Sl.Slice.size(Nat.double(top)))}, sizes(m, y, 0, e), Rd.size.zero(top, y, s)), Rd.fits(top, y, s))

def word.move(+y: Mm.Buffers, +m: Mm.Buffers, +i: U32, +x: U32, +e: {Mm.Buffers.at(m, 0) == Mm.Buffers.at(y, 0) : MB()}, h: S.Control.is(y, i, x)) -> S.Control.is(m, i, x):
  Equal.trans(Mu(), Me.Read(m, 0, i), Me.Read(y, 0, i), Some{x}, reads(m, y, 0, i, e), h)

# The pages
# ---------

def pages.size(+v: Mm.Buffers, +m: Mm.Buffers, +b: U32, +e: F.Size.same(v, m, b), h: Hp.Ex(U32, q => F.Pages(v, b, q))) -> Hp.Ex(U32, q => F.Pages(m, b, q)):
  (+q, (l, z)) = h
  (q, (l, Equal.trans(Mu(), W.Size(m, b), W.Size(v, b), Some{U32.mul(q, 16384)}, e, z)))

def pages.bound(+v: Mm.Buffers, +b: U32, +most: U32, h: Gw.SizeBound(v, b, most)) -> Hp.Ex(U32, q => F.Pages(v, b, q)):
  (+q, (+e, (+l, _))) = h
  (U32.from_nat(q), (Gw.page.small(q, l), e))

# what control of the lane says of the pages holds of those of the model
def told.at(w: Bool, +y: Mm.Buffers, +m: Mm.Buffers, +b: U32, +i: U32, +q: Nat, +l: {Nat.is_lt(q, Nu.n65536()) == True{} : Bool}, +z: {W.Size(m, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Mu()}, +e: {Mm.Buffers.at(m, 0) == Mm.Buffers.at(y, 0) : MB()}, h: {Me.Read(y, 0, i) == Some{Ls.Shown(w, q)} : Mu()}) -> Hb.Told(w, y, m, i, b):
  match w h:
    case True{} h0:
      (U32.from_nat(q), (word.move(y, m, i, U32.from_nat(q), e, h0), (Gw.page.small(q, l), z)))
    case False{} _:
      ((U32.from_nat(q), (Gw.page.small(q, l), z)), reads(m, y, 0, i, e))

def told(+w: Bool, +y: Mm.Buffers, +m: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, +s: F.Size.same(y, m, b), +e: {Mm.Buffers.at(m, 0) == Mm.Buffers.at(y, 0) : MB()}, h: Ls.Counts(w, y, b, i, p)) -> Hb.Told(w, y, m, Ls.At(1n+i), b):
  (+q, (_, (+l, (+z, (_, (+r, _)))))) = h
  told.at(w, y, m, b, Ls.At(1n+i), q, l, Equal.trans(Mu(), W.Size(m, b), W.Size(y, b), Some{U32.mul(U32.from_nat(q), 16384)}, s, z), e, r)

def tolds(+ev: I.Env, +st: I.St, +y: Mm.Buffers, +m: Mm.Buffers, +s1: F.Size.same(y, m, 1), +s2: F.Size.same(y, m, 2), +e: {Mm.Buffers.at(m, 0) == Mm.Buffers.at(y, 0) : MB()}, h: Ln.Holds(ev, st, y)) -> Gc.And(Hb.Told(Lr.Nums.has_host(I.Env.n(ev)), y, m, 34, 1), Hb.Told(Lr.Nums.has_host(I.Env.n(ev)), y, m, 38, 2)):
  ((_, (_, (+c1, (_, +c2)))), _) = h
  (told(Lr.Nums.has_host(I.Env.n(ev)), y, m, 1, 16n, I.St.pg(st), s1, e, c1), told(Lr.Nums.has_host(I.Env.n(ev)), y, m, 2, 18n, Nt.Flat.pages(Nt.Mem.get(I.St.ws(st), Nt.Flat.at())), s2, e, c2))

def bound.two(+ev: I.Env, +st: I.St, +y: Mm.Buffers, h: Ln.Holds(ev, st, y)) -> Hp.Ex(U32, q => F.Pages(y, 2, q)):
  (_, (_, (_, (+b, _)))) = h
  pages.bound(y, 2, I.Env.most(ev), b)

# The state of the model
# ----------------------

# the words of y and v in the other buffers are the same
def one.size(+v: Mm.Buffers, +m: Mm.Buffers, +b: U32, +o: Oe.No(U32.is_eq(b, 0)), +e: F.Size.same(v, m, b)) -> F.Size.same(Wy.One(v), m, b):
  Equal.trans(Mu(), W.Size(m, b), W.Size(v, b), W.Size(Wy.One(v), b), e, Equal.sym(Mu(), W.Size(Wy.One(v), b), W.Size(v, b), sizes(Wy.One(v), v, b, Oe.at(v, b, o))))

def one.words(n: Nat, +v: Mm.Buffers, +m: Mm.Buffers, +b: U32, +e: {Mm.Buffers.at(Wy.One(v), b) == Mm.Buffers.at(v, b) : MB()}, h: S.Words.both(n, v, b, 0n, m, b, 0n)) -> S.Words.both(n, Wy.One(v), b, 0n, m, b, 0n):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+a, +r}:
      (Equal.trans(Mu(), Me.Read(Wy.One(v), b, Gr.U(Nat.add(0n, p))), Me.Read(v, b, Gr.U(Nat.add(0n, p))), Me.Read(m, b, Gr.U(Nat.add(0n, p))), reads(Wy.One(v), v, b, Gr.U(Nat.add(0n, p)), e), a), one.words(p, v, m, b, e, r))

def one.longer(+v: Mm.Buffers, +m: Mm.Buffers, +b: U32, +o: Oe.No(U32.is_eq(b, 0)), h: N.Longer(v, m, b)) -> N.Longer(Wy.One(v), m, b):
  (+n, (+e, +r)) = h
  (n, (Equal.trans(Mu(), W.Size(Wy.One(v), b), W.Size(v, b), Some{n}, sizes(Wy.One(v), v, b, Oe.at(v, b, o)), e), one.words(U32.to_nat(n), v, m, b, Oe.at(v, b, o), r)))

def Code.same(+v: Mm.Buffers, +m: Mm.Buffers, +b: U32) -> Data:
  {Mm.Buffers.at(m, b) == Mm.Buffers.at(v, b) : MB()}

def one.code(+v: Mm.Buffers, +m: Mm.Buffers, +e: Code.same(v, m, 3)) -> Code.same(Wy.One(v), m, 3):
  Equal.trans(MB(), Mm.Buffers.at(m, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(Wy.One(v), 3), e, Equal.sym(MB(), Mm.Buffers.at(Wy.One(v), 3), Mm.Buffers.at(v, 3), Oe.at(v, 3, {==})))

def one.arrays(+v: Mm.Buffers, +m: Mm.Buffers, +e: {Sa.Words.of(Mm.Buffers.at(m, 2)) == Sa.Words.of(Mm.Buffers.at(v, 2)) : Sa.Ws()}) -> {Sa.Words.of(Mm.Buffers.at(Wy.One(v), 2)) == Sa.Words.of(Mm.Buffers.at(m, 2)) : Sa.Ws()}:
  Equal.trans(Sa.Ws(), Sa.Words.of(Mm.Buffers.at(Wy.One(v), 2)), Sa.Words.of(Mm.Buffers.at(v, 2)), Sa.Words.of(Mm.Buffers.at(m, 2)), Equal.cong(MB(), Sa.Ws(), x => Sa.Words.of(x), Mm.Buffers.at(Wy.One(v), 2), Mm.Buffers.at(v, 2), Oe.at(v, 2, {==})), Equal.sym(Sa.Ws(), Sa.Words.of(Mm.Buffers.at(m, 2)), Sa.Words.of(Mm.Buffers.at(v, 2)), e))

# LEMMA: the state of Native stands in the buffers of the model
def stands(+ev: I.Env, +st: I.St, +v: Mm.Buffers, +m: Mm.Buffers, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +bg: F.Begin(v, m), +e2: {Sa.Words.of(Mm.Buffers.at(m, 2)) == Sa.Words.of(Mm.Buffers.at(v, 2)) : Sa.Ws()}, +p1: Hp.Ex(U32, q => F.Pages(v, 1, q)), +h: Ln.Stands(ev, st, Wy.One(v))) -> Ln.Stands(ev, st, m):
  (+e0, (+e3, ((+s1, +l1), (+s2, +l2)))) = bg
  (+s, (+q, +ho)) = h
  +y = {Wy.One(v) : Mm.Buffers}
  +t = tolds(ev, st, y, m, one.size(v, m, 1, {==}, s1), one.size(v, m, 2, {==}, s2), e0, ho)
  Hb.stands.in(ev, st, m, False{}, False{}, y, ep, ctl(I.Env.top(ev), y, m, e0, s), one.longer(v, m, 1, {==}, l1), one.longer(v, m, 2, {==}, l2), one.code(v, m, e3), one.arrays(v, m, e2), pages.size(v, m, 1, s1, p1), pages.size(y, m, 2, one.size(v, m, 2, {==}, s2), bound.two(ev, st, y, ho)),
    K.p2.fst(Hb.Told(Lr.Nums.has_host(I.Env.n(ev)), y, m, 34, 1), Hb.Told(Lr.Nums.has_host(I.Env.n(ev)), y, m, 38, 2), t), K.p2.snd(Hb.Told(Lr.Nums.has_host(I.Env.n(ev)), y, m, 34, 1), Hb.Told(Lr.Nums.has_host(I.Env.n(ev)), y, m, 38, 2), t), slice.move(I.Env.top(ev), y, m, e0, s), word.move(y, m, 1, 0, e0, Rd.quiet.one(I.Env.two(ev), y, q)), word.move(y, m, 5, 0, e0, Rd.quiet.five(I.Env.two(ev), y, q)), (s, (q, ho)))

# The variables
# -------------

def Other() -> Lv.Other:
  Lv.Other{1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}

def live(+a: U32, +fp: U32, +alt: U32, +two: U32, +m: Mm.Buffers, +r: Md.Rest) ->
  {Md.Cfg.on{S.Vars.put(S.Vars.put(S.Cpu.vars(S.Cpu{a, fp, alt, 1, 4294967295}, two), Ma.Run(), 1), Ma.Next(), 1), m, 1n, r} == Md.Cfg.on{Lv.Vars(T.Kept{1, 0, a, fp, alt, 1, two, 4294967295, m}, Other()), m, 1n, r} : Md.Cfg}:
  {==}

def At(+m: Mm.Buffers, +a: U32, +fp: U32, +alt: U32, +two: U32, +d: S.Cpu, +ev: I.Env, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes()) -> Data:
  Aw.At(Hl.From(ev, d, m, ts, gs, xs), m, a, fp, alt, 1, two, 4294967295, gs, xs, Hl.Reqs())

def awake(+m: Mm.Buffers, +a: U32, +fp: Nat, +alt: Nat, +ev: I.Env, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes()) -> At(m, U32.add(a, 1), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(Hq.Two(ev)), S.Cpu{U32.inc(a), Gr.U(fp), Gr.U(alt), 1, 4294967295}, ev, ts, gs, xs):
  %Equal.sym(U32, U32.inc(a), U32.add(a, 1), Ex.u32.inc.add(a)) : At(m, U32.add(a, 1), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(Hq.Two(ev)), S.Cpu{_, Gr.U(fp), Gr.U(alt), 1, 4294967295}, ev, ts, gs, xs)
  %Equal.sym(U32, U32.from_nat(fp), Gr.U(fp), Nm.u32.from(fp)) : At(m, U32.add(a, 1), _, U32.from_nat(alt), U32.from_nat(Hq.Two(ev)), S.Cpu{U32.add(a, 1), Gr.U(fp), Gr.U(alt), 1, 4294967295}, ev, ts, gs, xs)
  %Equal.sym(U32, U32.from_nat(alt), Gr.U(alt), Nm.u32.from(alt)) : At(m, U32.add(a, 1), Gr.U(fp), _, U32.from_nat(Hq.Two(ev)), S.Cpu{U32.add(a, 1), Gr.U(fp), Gr.U(alt), 1, 4294967295}, ev, ts, gs, xs)
  %Equal.sym(U32, U32.from_nat(Hq.Two(ev)), Gr.U(Hq.Two(ev)), Nm.u32.from(Hq.Two(ev))) : At(m, U32.add(a, 1), Gr.U(fp), Gr.U(alt), _, S.Cpu{U32.add(a, 1), Gr.U(fp), Gr.U(alt), 1, 4294967295}, ev, ts, gs, xs)
  (True{}, (0, (1n, (ts, ((Other(), live(U32.add(a, 1), Gr.U(fp), Gr.U(alt), Gr.U(Hq.Two(ev)), m, Md.Rest{ts, gs, xs, Hl.Reqs()})), {==})))))

# The function
# ------------

def and.no(a: Bool, b: Bool, h: {b == False{} : Bool}) -> {(a && b) == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def bulk.is(b: Bool, +u: Nat, +n: Nat, +e: {Nat.is_eq(u, n) == b : Bool}, +h: {Ly.Fn.is_bulk(Nt.Fn.rt{u}) == False{} : Bool}, +g: {Ly.Fn.is_bulk(Nt.Fn.rt{n}) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Ly.Fn.is_bulk(Nt.Fn.rt{n}), False{}, Equal.sym(Bool, Ly.Fn.is_bulk(Nt.Fn.rt{n}), True{}, g), (%K.eq.nat(u, n, e) : {Ly.Fn.is_bulk(Nt.Fn.rt{_}) == False{} : Bool}; h)))
    case False{}:
      {==}

def or.no(a: Bool, b: Bool, +e: {a == False{} : Bool}, +f: {b == False{} : Bool}) -> {(a || b) == False{} : Bool}:
  match a e:
    case True{} e0:
      e0
    case False{} _:
      f

def bulk.no(f: Nt.Fn, h: {Ly.Fn.is_bulk(f) == False{} : Bool}) -> {Ck.Is.bulk(f) == False{} : Bool}:
  match f h:
    case Nt.Fn.rt{+u} +h0:
      or.no(Nat.is_eq(u, 11n), Nat.is_eq(u, 12n), bulk.is(Nat.is_eq(u, 11n), u, 11n, {==}, h0, {==}), bulk.is(Nat.is_eq(u, 12n), u, 12n, {==}, h0, {==}))
    case Nt.Fn.def{_, _, _} _:
      {==}

def marked.no(q: Ck.Rule, +f: Nt.Fn, h: {Ck.Is.bulk(f) == False{} : Bool}) -> {Ck.Marked(q, f) == False{} : Bool}:
  match q:
    case Ck.Rule{_, _, _, _, _, +m}:
      and.no(m, Ck.Is.bulk(f), h)

def code(+q: Ck.Rule, +f: Nt.Fn, +us: Bl.Words(), +ev: I.Env, +c: Nt.Ins, +fb: {Ly.Fn.is_bulk(f) == False{} : Bool}, h: {Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>}) -> {Wr.Code(q, f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>}:
  %Equal.sym(Bool, Ck.Marked(q, f), False{}, marked.no(q, f, bulk.no(f, fb))) : {Nt.Fun.code(Bool.pick(Maybe<&2, Nt.Fun>, _, None{}, Nt.Fun.find(I.Env.fs(ev), f)), List.length(&2, Nt.Wd, us)) == Some{c} : Maybe<&2, Nt.Ins>}
  h

# No scan is open
# ---------------

def long(+top: Nat, +v: Mm.Buffers, h: Ln.Slice(top, v)) -> {U32.is_lt(127, Gr.U(Sl.Slice.size(Nat.double(top)))) == True{} : Bool}:
  (_, +f) = h
  Nq.lt.yes(127n, Sl.Slice.size(Nat.double(top)), {==}, Nq.small(Nu.n30(), Sl.Slice.size(Nat.double(top)), {==}, f), K.le.add(128n, Sl.Slice.links(Nat.double(top))))

def none(+top: Nat, +v: Mm.Buffers, +m: Mm.Buffers, +sv: Ln.Slice(top, v), +sy: Ln.Slice(top, Wy.One(v)), +e: {Mm.Buffers.at(m, 0) == Mm.Buffers.at(Wy.One(v), 0) : MB()}, h: N.Scan.none(v, Nat.double(top))) -> N.Scan.none(m, Nat.double(top)):
  Hb.none.move(Nat.double(top), False{}, False{}, Wy.One(v), m, ctl(top, Wy.One(v), m, e, sy), long(top, v, sv), Hb.none.move(Nat.double(top), False{}, False{}, v, Wy.One(v), Oh.ctl(top, v, sv), long(top, v, sv), h))

def done(+top: Nat, +v: Mm.Buffers, +m: Mm.Buffers, +sv: Ln.Slice(top, v), +sy: Ln.Slice(top, Wy.One(v)), +e: {Mm.Buffers.at(m, 0) == Mm.Buffers.at(Wy.One(v), 0) : MB()}, +r4: {Me.Read(m, 3, 4) == Some{U32.from_nat(Nat.double(top))} : Mu()}, h: N.Scan.none(v, Nat.double(top))) -> Kq.Done(m):
  +sm = {slice.move(top, Wy.One(v), m, e, sy) : Ln.Slice(top, m)}
  Wh.done(top, m, Fl.room(m, top, Rd.size.zero(top, m, sm), Rd.fits(top, m, sm), r4), Bs.held(top, m, sm), none(top, v, m, sv, sy, e, h))

def words(+ev: I.Env, +us: Bl.Words(), +bank: Bool, +v: Mm.Buffers, +m: Mm.Buffers, +sv: Ln.Slice(I.Env.top(ev), v), +sy: Ln.Slice(I.Env.top(ev), Wy.One(v)), +e: {Mm.Buffers.at(m, 0) == Mm.Buffers.at(Wy.One(v), 0) : MB()}, +l: Li.Le(List.length(&2, Nt.Wd, us), I.Env.top(ev)), h: Ls.Words(us, I.Env.n(ev), v, 0, Fr.Fp(1n, I.Env.top(ev), bank))) -> Ls.Words(us, I.Env.n(ev), m, 0, Fr.Fp(1n, I.Env.top(ev), bank)):
  Hb.frame.in(ev, us, bank, Wy.One(v), m, False{}, False{}, ctl(I.Env.top(ev), Wy.One(v), m, e, sy), Rd.fits(I.Env.top(ev), v, sv), l, Hb.frame.in(ev, us, bank, v, Wy.One(v), False{}, False{}, Oh.ctl(I.Env.top(ev), v, sv), Rd.fits(I.Env.top(ev), v, sv), l, h))

# What the lane knows
# -------------------

def back.pages(+v: Mm.Buffers, h: Hp.Ex(U32, q => F.Pages(Wy.One(v), 2, q))) -> Hp.Ex(U32, q => F.Pages(v, 2, q)):
  pages.size(Wy.One(v), v, 2, sizes(v, Wy.One(v), 2, Equal.sym(MB(), Mm.Buffers.at(Wy.One(v), 2), Mm.Buffers.at(v, 2), Oe.at(v, 2, {==}))), h)

def knows(host: Bool, +v: Mm.Buffers, +m: Mm.Buffers, +s: F.Size.same(v, m, 1), h: Hp.Ex(U32, p => F.Pages(v, 1, p))) -> Hk.Knows(host, False{}, m, v):
  match host h:
    case True{} Tuple{+p, Tuple{+l, +z}}:
      (Inr{Inr{(p, ((l, Equal.trans(Mu(), W.Size(m, 1), W.Size(v, 1), Some{U32.mul(p, 16384)}, s, z)), (l, z)))}}, Unit{})
    case False{} _:
      Unit{}

def inv(+ev: I.Env, +st: I.St, +d: S.Cpu, +v: Mm.Buffers, +m: Mm.Buffers, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +s1: F.Size.same(v, m, 1), +pg: F.Paged(Md.Has.host(I.Env.most(ev)), Nat.double(I.Env.top(ev)), v), h: Ln.Stands(ev, st, Wy.One(v))) -> Hq.Inv(ev, False{}, v, Hl.From(ev, d, m, ts, gs, xs)):
  (+s, (+q, +ho)) = h
  +p1 = Hb.paged.any(Md.Has.host(I.Env.most(ev)), Nat.double(I.Env.top(ev)), v, pg)
  ((Rd.slice(I.Env.top(ev), v, s), (Rd.word(v, 5, 0, {==}, Rd.quiet.five(I.Env.two(ev), Wy.One(v), q)), (pg, back.pages(v, bound.two(ev, st, Wy.One(v), ho))))), (knows(Md.Has.host(I.Env.most(ev)), v, m, s1, p1),
    Fi.sound.start(S.Vars.put(S.Vars.put(S.Cpu.vars(d, Gr.U(Hq.Two(ev))), Ma.Run(), 1), Ma.Next(), 1), m, 1n, Md.Rest{ts, gs, xs, Hl.Reqs()}, v, s1, p1)))

# The start
# ---------

def Goal(+ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +c: Nt.Ins, +d: S.Cpu, +v: Mm.Buffers, +q: Ck.Rule, +m: Mm.Buffers, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes()) -> Data:
  Gc.And(Gc.And(Wr.Fit(q, Hl.Env(ev, xs), m), {Wr.Code(q, f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>}), Gc.And(H.Comes(f, us, Hl.Env(ev, xs), H.Low(), st, m, gs, Hl.From(ev, d, m, ts, gs, xs)), Hq.Inv(ev, False{}, v, Hl.From(ev, d, m, ts, gs, xs))))

def comes(+ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +v: Mm.Buffers, +m: Mm.Buffers, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +bank: Bool, +a: U32, +pl: Lr.Place.at(I.Env.n(ev), f, a), +sm: Ln.Stands(ev, st, m), +w: Ls.Words(us, I.Env.n(ev), m, 0, Fr.Fp(1n, I.Env.top(ev), bank))) ->
  H.Comes(f, us, Hl.Env(ev, xs), H.Low(), st, m, gs, Hl.From(ev, S.Cpu{U32.inc(a), Gr.U(Fr.Fp(1n, I.Env.top(ev), bank)), Gr.U(Fr.Alt(1n, I.Env.top(ev), bank)), 1, 4294967295}, m, ts, gs, xs)):
  (bank, (a, (pl, (Ln.state(ev, st, m, bank, us, sm, w), awake(m, a, Fr.Fp(1n, I.Env.top(ev), bank), Fr.Alt(1n, I.Env.top(ev), bank), ev, ts, gs, xs)))))

def goal.of(+ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +c: Nt.Ins, +d: S.Cpu, +v: Mm.Buffers, +q: Ck.Rule, +m: Mm.Buffers, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +bank: Bool, +a: U32, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +ma: Wy.Marked(q), +ru: Iq.Runs(I.Env.fs(ev)), +ec: {Wr.Code(q, f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>}, +bg: F.Begin(v, m),
  +e2: {Sa.Words.of(Mm.Buffers.at(m, 2)) == Sa.Words.of(Mm.Buffers.at(v, 2)) : Sa.Ws()}, +h: Ln.Stands(ev, st, Wy.One(v)), +no: N.Scan.none(v, Nat.double(I.Env.top(ev))), +pe: I.Env.pe(ev, v), +pg: F.Paged(Md.Has.host(I.Env.most(ev)), Nat.double(I.Env.top(ev)), v), +w: Ls.Words(us, I.Env.n(ev), v, 0, Fr.Fp(1n, I.Env.top(ev), bank)), +pl: Lr.Place.at(I.Env.n(ev), f, a),
  +ed: {d == S.Cpu{U32.inc(a), Gr.U(Fr.Fp(1n, I.Env.top(ev), bank)), Gr.U(Fr.Alt(1n, I.Env.top(ev), bank)), 1, 4294967295} : S.Cpu}, s: Ln.Slice(I.Env.top(ev), Wy.One(v)), b: Gc.And({Mm.Buffers.at(m, 0) == Mm.Buffers.at(Wy.One(v), 0) : MB()}, Gc.And(Code.same(v, m, 3), F.Size.same(v, m, 1))), sm: Ln.Stands(ev, st, m)) -> Goal(ev, st, f, us, c, d, v, q, m, ts, gs, xs):
  (+z, +ft) = s
  (+e0, (+e3, +s1)) = b
  (+ms, (+mq, +mh)) = sm
  +sy = {(z, ft) : Ln.Slice(I.Env.top(ev), Wy.One(v))}
  +sv = {Rd.slice(I.Env.top(ev), v, sy) : Ln.Slice(I.Env.top(ev), v)}
  +pm = {Hb.env.move(ev, v, m, e3, pe) : I.Env.pe(ev, m)}
  (((pm, (done(I.Env.top(ev), v, m, sv, sy, e0, Rd.quiet.code(I.Env.two(ev), m, mq), no), (ma, ru))), ec),
    ((%Equal.sym(S.Cpu, d, S.Cpu{U32.inc(a), Gr.U(Fr.Fp(1n, I.Env.top(ev), bank)), Gr.U(Fr.Alt(1n, I.Env.top(ev), bank)), 1, 4294967295}, ed) : H.Comes(f, us, Hl.Env(ev, xs), H.Low(), st, m, gs, Hl.From(ev, _, m, ts, gs, xs));
      comes(ev, st, f, us, v, m, ts, gs, xs, bank, a, pl, (ms, (mq, mh)), words(ev, us, bank, v, m, sv, sy, e0, Hb.args(ev, q, f, us, m, c, pm, ec), w))),
     inv(ev, st, d, v, m, ts, gs, xs, s1, pg, h)))

def same.of(+v: Mm.Buffers, +m: Mm.Buffers, h: F.Begin(v, m)) -> Gc.And({Mm.Buffers.at(m, 0) == Mm.Buffers.at(Wy.One(v), 0) : MB()}, Gc.And(Code.same(v, m, 3), F.Size.same(v, m, 1))):
  (e0, (e3, ((s1, _), _))) = h
  (e0, (e3, s1))

def arrays.of(+two: Nat, +most: U32, +d: S.Cpu, +v: Mm.Buffers, +us: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, h: F.Meets(two, most, False{}, Md.Cfg.on{us, m, b, r}, d, v)) -> {Sa.Words.of(Mm.Buffers.at(m, 2)) == Sa.Words.of(Mm.Buffers.at(v, 2)) : Sa.Ws()}:
  (_, (_, (_, (_, (_, (_, (_, e))))))) = h
  e

def start.at(+ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +c: Nt.Ins, +d: S.Cpu, +v: Mm.Buffers, +q: Ck.Rule, +m: Mm.Buffers, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +ma: Wy.Marked(q), +ru: Iq.Runs(I.Env.fs(ev)), +wc: {Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>}, be: Wy.Begins(ev, st, f, us, d, v), +bg: F.Begin(v, m), +me: F.Meets(Hq.Two(ev), I.Env.most(ev), False{}, Hl.From(ev, d, m, ts, gs, xs), d, v)) -> Goal(ev, st, f, us, c, d, v, q, m, ts, gs, xs):
  (+h, ((+fb, +no), ((+pe, +pg), (+bank, (+a, (+w, (+pl, +ed))))))) = be
  +e2 = {arrays.of(Hq.Two(ev), I.Env.most(ev), d, v, S.Vars.put(S.Vars.put(S.Cpu.vars(d, Gr.U(Hq.Two(ev))), Ma.Run(), 1), Ma.Next(), 1), m, 1n, Md.Rest{ts, gs, xs, Hl.Reqs()}, me) : {Sa.Words.of(Mm.Buffers.at(m, 2)) == Sa.Words.of(Mm.Buffers.at(v, 2)) : Sa.Ws()}}
  goal.of(ev, st, f, us, c, d, v, q, m, ts, gs, xs, bank, a, ep, ma, ru, code(q, f, us, ev, c, fb, wc), bg, e2, h, no, pe, pg, w, pl, ed, Rd.stands.slice(ev, st, Wy.One(v), h), same.of(v, m, bg), stands(ev, st, v, m, ep, bg, e2, Hb.paged.any(Md.Has.host(I.Env.most(ev)), Nat.double(I.Env.top(ev)), v, pg), h))

# LAW Start.law of ./lanes_hops_law.bend
def start() -> Hl.Start.law():
  +ev => +st => +f => +us => +c => +d => +v => +q => +m => +ts => +gs => +xs => +ep => _ => +ma => +ru => +wc => be => +bg => +me => start.at(ev, st, f, us, c, d, v, q, m, ts, gs, xs, ep, ma, ru, wc, be, bg, me)
