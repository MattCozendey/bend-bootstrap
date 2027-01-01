# A lane at its call goes to other buffers
# ========================================
#
# For Comes.law of ./lanes_done_early.bend. Moved says what a turn can read of the buffers m, in the buffers e: the memory may have got longer, and the words of the machine and of a question may differ. LEMMA arrives: a lane that is at its first call in m (Arrives of ./lanes_boots.bend) is there in e.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../tuning.bend as Tn
import ./lanes_areas.bend as Are
import ./lanes_boots.bend as B
import ./lanes_boots_host.bend as Bh
import ./lanes_done_near.bend as Ne
import ./lanes_done_put.bend as Pt
import ./lanes_done_state.bend as Ds
import ./lanes_links.bend as Ln
import ./lanes_live.bend as V
import ./lanes_live_proof.bend as Lv
import ./lanes_next_moved.bend as Mv
import ./lanes_now.bend as N
import ./lanes_part_calm.bend as Pc
import ./lanes_part_grow.bend as Pg
import ./lanes_program.bend as Pr
import ./lanes_scans.bend as Sc
import ./lanes_sees.bend as Se
import ./lanes_shows_call.bend as Sh
import ./lanes_shows_pages.bend as Sp
import ./lanes_shows_words.bend as Sw
import ./lanes_solo_break.bend as Br
import ./lanes_state.bend as S
import ./lanes_wide.bend as Wi
import ./lanes_words.bend as Lw

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mem() -> Data:
  List<&2, Nt.Wd>

# the word of the cap for the mode of now, or the mode is as it was
def Spare(+two: Nat, +m: Mm.Buffers, +e: Mm.Buffers) -> Data:
  Gc.Alt({S.Link(m, two, G.At.mode()) == S.Link(e, two, G.At.mode()) : Mu()}, B.Spare.most(two, e, Me.Read(e, 1, Ne.Spare(Ds.Base()))))

def Moved(+two: Nat, +m: Mm.Buffers, +e: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Ne.Alls(Pt.Tail(two), m, e), Gc.And(S.Control.is(e, 0, 0), S.Control.is(e, 5, 0))), Gc.And(Gc.And(Pg.Memory(m, e), N.Longer(m, e, 1)), Gc.And(Gc.And({Mm.Buffers.at(e, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}, Sw.Same(e, m, 38)), Spare(two, m, e))))

# Words
# -----

def same(+two: Nat, +m: Mm.Buffers, +e: Mm.Buffers, +i: U32, +y: Yes(Ck.In(Pt.Tail(two), U32.to_nat(i))), al: Ne.Alls(Pt.Tail(two), m, e)) -> Sw.Same(e, m, i):
  Equal.sym(Mu(), Me.Read(m, 0, i), Me.Read(e, 0, i), Ne.alls.at(Pt.Tail(two), m, e, i, y, al))

def has(+two: Nat, +n: Lr.Nums, +w: Nt.Wd, +m: Mm.Buffers, +e: Mm.Buffers, +i: Nat, +y: Yes(Ck.In(Pt.Tail(two), U32.to_nat(Ls.At(i)))), +y1: Yes(Ck.In(Pt.Tail(two), U32.to_nat(U32.add(Ls.At(i), 1)))), +al: Ne.Alls(Pt.Tail(two), m, e), h: Ls.Has(n, w, m, 0, i)) -> Ls.Has(n, w, e, 0, i):
  (+lo, (+hi, (r, (a, b)))) = h
  (lo, (hi, (r, (Equal.trans(Mu(), Me.Read(e, 0, Ls.At(i)), Me.Read(m, 0, Ls.At(i)), Some{lo}, same(two, m, e, Ls.At(i), y, al), a), Equal.trans(Mu(), Me.Read(e, 0, U32.add(Ls.At(i), 1)), Me.Read(m, 0, U32.add(Ls.At(i), 1)), Some{hi}, same(two, m, e, U32.add(Ls.At(i), 1), y1, al), b)))))

def slots(n: Nat, +two: Nat, +m: Mm.Buffers, +e: Mm.Buffers, +le: Gc.Le(n, Mv.Slot(two)), +b: S.Words.both(Nat.sub(Sl.Slice.links(two), 50n), m, 0, 50n, e, 0, 50n)) -> Sw.Slots(n, e, m):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Equal.sym(Mu(), Me.Read(m, 0, Gr.U(Nat.add(64n, p))), Me.Read(e, 0, Gr.U(Nat.add(64n, p))), Bh.both.at(Nat.sub(Sl.Slice.links(two), 50n), Nat.add(14n, p), m, 0, 50n, e, K.le.lt(Nat.add(14n, p), Nat.sub(Sl.Slice.links(two), 50n), le), b)), slots(p, two, m, e, K.le.trans(p, 1n+p, Mv.Slot(two), K.le.right(1n, p), le), b))

def far(+two: Nat, +m: Mm.Buffers, +e: Mm.Buffers, al: Ne.Alls(Pt.Tail(two), m, e)) -> Sw.Slots(Mv.Slot(two), e, m):
  (_, (_, (_, (+b, _)))) = al
  slots(Mv.Slot(two), two, m, e, K.le.refl(Mv.Slot(two)), b)

def space(+two: Nat, +n: Lr.Nums, +m: Mm.Buffers, +e: Mm.Buffers, s: S.Space, +c: Ne.Alls(Pt.Tail(two), m, e), h: S.Space.at(n, m, s)) -> S.Space.at(n, e, s):
  match s h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, +full, +end, +next}, _} Tuple{Tuple{r0, Tuple{r1, Tuple{r2, Tuple{r3, Tuple{r4, Tuple{r5, Tuple{r6, Tuple{r7, _}}}}}}}}, Tuple{a, Tuple{b, Tuple{d, Tuple{g, f}}}}}:
      ((has(two, n, Nt.Wd.adr{hp}, m, e, 8n, {==}, {==}, c, r0), (has(two, n, Nt.Wd.adr{l}, m, e, 9n, {==}, {==}, c, r1), (has(two, n, from, m, e, 10n, {==}, {==}, c, r2), (has(two, n, to, m, e, 11n, {==}, {==}, c, r3),
        (has(two, n, Nt.Wd.adr{top}, m, e, 12n, {==}, {==}, c, r4), (has(two, n, Nt.Wd.adr{full}, m, e, 13n, {==}, {==}, c, r5), (has(two, n, Nt.Wd.adr{end}, m, e, 14n, {==}, {==}, c, r6), (has(two, n, next, m, e, 15n, {==}, {==}, c, r7), Unit{})))))))),
        (has(two, n, Nt.Wd.adr{start}, m, e, 20n, {==}, {==}, c, a), (has(two, n, Nt.Wd.adr{old}, m, e, 21n, {==}, {==}, c, b), (has(two, n, Nt.Wd.num{0n}, m, e, 22n, {==}, {==}, c, d), (has(two, n, Nt.Wd.adr{lim}, m, e, 25n, {==}, {==}, c, g), has(two, n, Nt.Wd.adr{base}, m, e, 27n, {==}, {==}, c, f))))))

# The arrays
# ----------

def counts(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +p: Nat, +al: Ne.Alls(Pt.Tail(two), v, w), m: Pg.Memory(v, w), h: Ls.Counts(True{}, v, 1, 16n, p)) -> Ls.Counts(True{}, w, 1, 16n, p):
  (+p1, (+q1, ((+a, (+l1, +s1)), (+le, +r34)))) = m
  (+q, (+pq, (+lq, (+sz, ((+c1, +c2), (_, +c4)))))) = h
  (U32.to_nat(q1), (K.le.trans(p, q, U32.to_nat(q1), pq, Pg.up(p1, q1, v, q, lq, sz, a, le)), ((%Na.lt.to(q1, 65536) : Yes(_); l1), ((%Equal.sym(U32, U32.from_nat(U32.to_nat(q1)), q1, Na.from.to(q1)) : {W.Size(w, 1) == Some{U32.mul(_, 16384)} : Mu()}; s1),
    ((Equal.trans(Mu(), Me.Read(w, 0, 32), Me.Read(v, 0, 32), Some{U32.from_nat(p)}, same(two, v, w, 32, {==}, al), c1), Equal.trans(Mu(), Me.Read(w, 0, 33), Me.Read(v, 0, 33), Some{0}, same(two, v, w, 33, {==}, al), c2)),
      ((%Equal.sym(U32, U32.from_nat(U32.to_nat(q1)), q1, Na.from.to(q1)) : {Me.Read(w, 0, 34) == Some{_} : Mu()}; r34), Equal.trans(Mu(), Me.Read(w, 0, 35), Me.Read(v, 0, 35), Some{0}, same(two, v, w, 35, {==}, al), c4)))))))

def arrays(+two: Nat, +n: Lr.Nums, +m: Mm.Buffers, +e: Mm.Buffers, +k: Mem(), s: S.Space, +al: Ne.Alls(Pt.Tail(two), m, e), +me: Pg.Memory(m, e), +e2: {Mm.Buffers.at(e, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}, +e38: Sw.Same(e, m, 38), h: S.Arrays.at(0n, n, m, k, s)) -> S.Arrays.at(0n, n, e, k, s):
  match s h:
    case S.Space{_, _, _, _, +r, _} Tuple{Tuple{ar, az}, Tuple{+p, Tuple{en, c}}}:
      ((Sp.arrays(Nt.Mem.get(k, Nt.Flat.at()), n, e, m, e2, same(two, m, e, 36, {==}, al), same(two, m, e, 37, {==}, al), e38, same(two, m, e, 39, {==}, al), ar), Sp.zero(e, m, k, k, {==}, e2, az)), (p, (en, counts(two, m, e, p, al, me, c))))

# The call
# --------

def ground(+two: Nat, +n: Lr.Nums, +top: Nat, +m: Mm.Buffers, +e: Mm.Buffers, +al: Ne.Alls(Pt.Tail(two), m, e), h: N.Ground.frame(0n, n, top, m)) -> N.Ground.frame(0n, n, top, e):
  (+t, (+bank, (p, (a, b)))) = h
  (t, (bank, (p, (Sh.now(e, m, 64, U32.add(t, 33), same(two, m, e, 64, {==}, al), a), Sh.now(e, m, 65, Gr.U(Fr.Fp(0n, top, bank)), same(two, m, e, 65, {==}, al), b)))))

def words(ws: Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +m: Mm.Buffers, +e: Mm.Buffers, +g: N.Longer(m, e, 1), h: Lw.Words(ws, n, ms, m, 1, 0n)) -> Lw.Words(ws, n, ms, e, 1, 0n):
  Sc.words.long(ws, Lw.Marked(n, ms), m, e, 0n, g, h)

# LEMMA
def call(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +c: Ss.Call, +w: Nt.Wd, x: S.Cpu, +m: Mm.Buffers, +e: Mm.Buffers, cs: S.Cells, +s: S.Space, +et: {two == Nat.double(top) : Nat}, +wide: Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), top), mv: Moved(two, m, e), h: N.Call.at(n, ms, top, 0n, c, w, x, m, cs, s)) -> N.Call.at(n, ms, top, 0n, c, w, x, e, cs, s):
  match x cs mv h:
    case S.Cpu{+pc, +fp, +alt, +cp, +acc} S.Cells{+k, +shown, +notes, +ss} Tuple{Tuple{+al, Tuple{z0, z5}}, Tuple{Tuple{+me, +g}, Tuple{Tuple{+e2, +e38}, _}}} Tuple{+bank, Tuple{+at, Tuple{+ws, Tuple{regs, Tuple{pl, Tuple{epc, Tuple{wh, Tuple{Tuple{ew, +ho}, Tuple{wo, Tuple{sp, Tuple{Tuple{ti, Tuple{z57, old}}, Tuple{ar, Tuple{fl, Tuple{ea, Tuple{_, Tuple{gr, ba}}}}}}}}}}}}}}}}:
      +le = {(%Sh.long(k, S.Space.lay(s), shown, Ss.Call.trees(c), ws, ho) : Gc.Le(_, top); wide) : Gc.Le(List.length(&2, Nt.Wd, ws), top)}
      (bank, (at, (ws, (regs, (pl, (epc, (Sh.framed(ws, Mv.Slot(two), two, n, e, m, Fr.Fp(1n, top, bank), Ln.halves(two), Are.framed(bank, top, two, List.length(&2, Nt.Wd, ws), et, le), far(two, m, e, al), wh), ((ew, ho), (words(k, n, ms, m, e, g, wo), (space(two, n, m, e, s, al, sp),
        ((ti, (Sh.now(e, m, 57, 0, same(two, m, e, 57, {==}, al), z57), has(two, n, Nt.Wd.adr{N.Space.old(s)}, m, e, 28n, {==}, {==}, al, old))), (arrays(two, n, m, e, k, s, al, me, e2, e38, ar), (fl, (ea, ((z0, z5), (ground(two, n, top, m, e, al, gr), ba))))))))))))))))

# The spare word
# --------------

def pick.same(a: Bool, b: Bool, +e: {U32.from_nat(Bool.pick(Nat, a, 0n, 24n)) == U32.from_nat(Bool.pick(Nat, b, 0n, 24n)) : U32}) -> {Bool.pick(Nat, a, 0n, 24n) == Bool.pick(Nat, b, 0n, 24n) : Nat}:
  match a b e:
    case True{} True{} _:
      {==}
    case False{} False{} _:
      {==}
    case True{} False{} +e0:
      K.ff({0n == 24n : Nat}, Equal.cong(U32, Bool, x => U32.is_eq(x, 24), 0, 24, e0))
    case False{} True{} +e0:
      K.ff({24n == 0n : Nat}, Equal.cong(U32, Bool, x => U32.is_eq(x, 0), 24, 0, e0))

def cap.at(x: S.Space, +y: Rt.Layout, +fx: Ss.Fix, +ey: {y == Tn.layout() : Rt.Layout}, h: N.Root.limits([S.Lane{0n, x}], y, fx, None{})) -> {Se.Cap.at(x) == Ne.Spare(Ds.Base()) : U32}:
  match x h:
    case S.Space{_, _, +base, _, +r, _} Tuple{+eb, _}:
      +e = {(%ey : {base == Rt.Layout.start(_) : Nat}; eb) : {base == Rt.Layout.start(Tn.layout()) : Nat}}
      %Equal.sym(Nat, base, Rt.Layout.start(Tn.layout()), e) : {Gr.U(Nat.add(Nat.double(Nat.sub(_, S.Watch.words())), 1918n)) == Ne.Spare(Ds.Base()) : U32}
      {==}

def spare.new(+y: Rt.Layout, +two: Nat, +k: Mem(), +x: S.Space, +m: Mm.Buffers, +e: Mm.Buffers, +g: N.Longer(m, e, 1), +ca: {Se.Cap.at(x) == Ne.Spare(Ds.Base()) : U32}, h: B.Spare.at(y, two, k, x, m), c: B.Spare.most(two, e, Me.Read(e, 1, Ne.Spare(Ds.Base())))) -> B.Spare.at(y, two, k, x, e):
  (+o, (_, (+sk, +r))) = h
  (+o2, (l2, +r2)) = c
  +a = {Sc.longer(1, m, e, g, Se.Cap.at(x), U32.from_nat(Se.Cap.of(o)), r) : {Me.Read(e, 1, Se.Cap.at(x)) == Some{U32.from_nat(Se.Cap.of(o))} : Mu()}}
  +b = {(%Equal.sym(U32, Se.Cap.at(x), Ne.Spare(Ds.Base()), ca) : {Me.Read(e, 1, _) == Some{U32.from_nat(Se.Cap.of(o2))} : Mu()}; r2) : {Me.Read(e, 1, Se.Cap.at(x)) == Some{U32.from_nat(Se.Cap.of(o2))} : Mu()}}
  +q = {pick.same(U32.is_eq(o, G.Mode.many()) || (U32.is_eq(o, G.Mode.stop()) || U32.is_eq(o, G.Mode.new())), U32.is_eq(o2, G.Mode.many()) || (U32.is_eq(o2, G.Mode.stop()) || U32.is_eq(o2, G.Mode.new())),
    K.some.inj(U32, U32.from_nat(Se.Cap.of(o)), U32.from_nat(Se.Cap.of(o2)), Equal.trans(Mu(), Some{U32.from_nat(Se.Cap.of(o))}, Me.Read(e, 1, Se.Cap.at(x)), Some{U32.from_nat(Se.Cap.of(o2))}, Equal.sym(Mu(), Me.Read(e, 1, Se.Cap.at(x)), Some{U32.from_nat(Se.Cap.of(o))}, a), b))) : {Se.Cap.of(o) == Se.Cap.of(o2) : Nat}}
  (o2, (l2, ((%q : {Nt.Mem.get(k, Nat.sub(Rt.Layout.start(y), 1n)) == Nt.Wd.num{_} : Nt.Wd}; sk), b)))

def spare(+y: Rt.Layout, +two: Nat, +k: Mem(), +x: S.Space, +m: Mm.Buffers, +e: Mm.Buffers, +g: N.Longer(m, e, 1), +ca: {Se.Cap.at(x) == Ne.Spare(Ds.Base()) : U32}, h: B.Spare.at(y, two, k, x, m), c: Spare(two, m, e)) -> B.Spare.at(y, two, k, x, e):
  match h c:
    case +h0 Inr{c0}:
      spare.new(y, two, k, x, m, e, g, ca, h0, c0)
    case Tuple{+o, Tuple{l, Tuple{sk, +r}}} Inl{+c0}:
      (o, (Equal.trans(Mu(), S.Link(e, two, G.At.mode()), S.Link(m, two, G.At.mode()), Some{o}, Equal.sym(Mu(), S.Link(m, two, G.At.mode()), S.Link(e, two, G.At.mode()), c0), l), (sk, Sc.longer(1, m, e, g, Se.Cap.at(x), U32.from_nat(Se.Cap.of(o)), r))))

# The lane
# --------

def link(+two: Nat, +m: Mm.Buffers, +e: Mm.Buffers, +p: Nat, +lt: Yes(Nat.is_lt(p, 4n)), +b: S.Words.both(4n, m, 0, Nat.add(Sl.Slice.links(two), 96n), e, 0, Nat.add(Sl.Slice.links(two), 96n)), h: S.Link.is(m, two, Gr.U(Nat.add(96n, p)), 0)) -> S.Link.is(e, two, Gr.U(Nat.add(96n, p)), 0):
  +o = Sl.Slice.links(two)
  +q = {Equal.trans(U32, U32.add(Gr.U(o), Gr.U(Nat.add(96n, p))), Gr.U(Nat.add(o, Nat.add(96n, p))), Gr.U(Nat.add(Nat.add(o, 96n), p)), Gr.add.nat(o, Nat.add(96n, p)), Equal.cong(Nat, U32, x => Gr.U(x), Nat.add(o, Nat.add(96n, p)), Nat.add(Nat.add(o, 96n), p), Equal.sym(Nat, Nat.add(Nat.add(o, 96n), p), Nat.add(o, Nat.add(96n, p)), K.add.assoc(o, 96n, p)))) :
    {U32.add(Gr.U(o), Gr.U(Nat.add(96n, p))) == Gr.U(Nat.add(Nat.add(o, 96n), p)) : U32}}
  Equal.trans(Mu(), S.Link(e, two, Gr.U(Nat.add(96n, p))), S.Link(m, two, Gr.U(Nat.add(96n, p))), Some{0}, (%Equal.sym(U32, U32.add(Gr.U(o), Gr.U(Nat.add(96n, p))), Gr.U(Nat.add(Nat.add(o, 96n), p)), q) : Sw.Same(e, m, _);
    Equal.sym(Mu(), Me.Read(m, 0, Gr.U(Nat.add(Nat.add(o, 96n), p))), Me.Read(e, 0, Gr.U(Nat.add(Nat.add(o, 96n), p))), Bh.both.at(4n, p, m, 0, Nat.add(o, 96n), e, lt, b))), h)

def scan(+two: Nat, +m: Mm.Buffers, +e: Mm.Buffers, al: Ne.Alls(Pt.Tail(two), m, e), h: N.Scan.none(m, two)) -> N.Scan.none(e, two):
  (_, (_, (_, (_, (+b, _))))) = al
  (c, f) = h
  (link(two, m, e, 0n, {==}, b, c), link(two, m, e, 1n, {==}, b, f))

def wide.or(+bs: S.Blocks(), +s: Fl.Step, +c: Ss.Call, +top: Nat, nv: V.Never(bs, s), co: S.Comes(bs, s, Ss.Call.step(bs, c)), h: Wi.Wide(bs, top, c)) -> Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), top):
  match h:
    case Inr{l}:
      l
    case Inl{+e}:
      Empty.absurd(Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), top), Lv.comes.not(bs, s, nv, (%e : S.Comes(bs, s, _); co)))

def double.of(+ms: Lw.Marks(), +top: Nat, +two: Nat, h: Gc.And({Lr.Marks.has_host(ms) == True{} : Bool}, {two == Nat.double(top) : Nat})) -> {two == Nat.double(top) : Nat}:
  (_, b) = h
  b

def good.of(+bs: S.Blocks(), +c: Ss.Call, h: S.Call.suits(bs, c)) -> Ss.T(Ss.Call.is_good(c)):
  (a, _) = h
  a

def parts(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, +m: Mm.Buffers, +e: Mm.Buffers, nv: V.Never(bs, s), +l: Pr.Loaded(fx, bs, n, y, top, two, ms, v), +ey: {y == Tn.layout() : Rt.Layout}, +mv: Moved(two, m, e), h: B.Arrives(N.Prog{bs, n, y, top, two, ms}, fx, s, z, m)) -> B.Arrives(N.Prog{bs, n, y, top, two, ms}, fx, s, z, e):
  match mv h:
    case Tuple{Tuple{+al, Tuple{+z0, _}}, Tuple{Tuple{+me, +g}, Tuple{_, +sp}}} Tuple{+c, Tuple{Tuple{+k, +co}, Tuple{he, Tuple{+su, Tuple{_, Tuple{sn, Tuple{+mm, Tuple{+x, Tuple{+w, Tuple{ca, Tuple{Tuple{fi, Tuple{re, te}}, Tuple{Tuple{od, Tuple{ro, ss}}, Tuple{pg, Tuple{+li, rs}}}}}}}}}}}}}}:
      +et = {double.of(ms, top, two, Pc.host.at(fx, bs, n, y, top, two, ms, v, l)) : {two == Nat.double(top) : Nat}}
      +good = {good.of(bs, c, su) : Ss.T(Ss.Call.is_good(c))}
      +wd = {wide.or(bs, s, c, top, nv, (k, co), Wi.wide(fx, bs, n, y, top, two, ms, v, l, c, good)) : Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), top)}
      (c, ((k, co), (he, (su, (z0, (scan(two, m, e, al, sn), (mm, (x, (w, (call(n, ms, top, two, c, w, z, m, e, B.One(mm, x), x, et, wd, mv, ca),
        ((fi, (Br.real(y, B.One(mm, x), m, e, Pc.longer(m, e, me), re), Pc.told(n, ms, mm, x, m, e, g, te))), ((od, (ro, spare(y, two, mm, x, m, e, g, cap.at(x, y, fx, ey, li), ss, sp))), (pg, (li, rs))))))))))))))

# LEMMA. v: some buffers that have the program
def arrives(g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, +m: Mm.Buffers, +e: Mm.Buffers, nv: V.Never(N.Prog.blocks(g), s), co: B.Code.there(g, fx, v), +mv: Moved(N.Prog.two(g), m, e), h: B.Arrives(g, fx, s, z, m)) -> B.Arrives(g, fx, s, z, e):
  match g co h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{+l, Tuple{_, Tuple{+ey, _}}} h0:
      parts(bs, n, y, top, two, ms, fx, s, z, v, m, e, nv, l, ey, mv, h0)
