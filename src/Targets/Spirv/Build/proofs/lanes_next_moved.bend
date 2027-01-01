# A call of the walk in the slice of the lane
# ===========================================
#
# u: the buffers of the walk at the call, t: with the notes of the lane, v: what the lane has (Sees of ./lanes_walk_turn.bend). Behind the first 16 words the control is the same, and the words 0, 1 and 5 are 0 in both. LAW moved: the lane
# stands at the same call in v, with the memory Now of ./lanes_next_memory.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as Ar
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/writes.bend as W
import ./lanes_boots_host.bend as Bh
import ./lanes_enter_control.bend as Ec
import ./lanes_gather.bend as Ga
import ./lanes_holds.bend as H
import ./lanes_links.bend as Ln
import ./lanes_next_memory.bend as Nm
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_shows_call.bend as Ca
import ./lanes_shows_pages.bend as Pg
import ../../../../Shared/proofs/nums.bend as Nb
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_shows_top.bend as Tp
import ./lanes_shows_words.bend as Sw
import ./lanes_state.bend as S
import ./lanes_watch.bend as Wa
import ./lanes_words.bend as Lw

def Mu() -> Data:
  Maybe<&2, U32>

# The control
# -----------

def Long(+two: Nat) -> Nat:
  Nat.sub(Sl.Slice.links(two), 16n)

def Control(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(N.Calm(u), Gc.And(N.Calm(v), Sw.Same(v, u, 1))), S.Words.both(Long(two), u, 0, 16n, v, 0, 16n))

# the notes write none of it
def control(n: Nat, +i: Nat, +u: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +e: Sc.Buffer.same(u, t, 0), h: S.Words.both(n, t, 0, i, v, 0, i)) -> S.Words.both(n, u, 0, i, v, 0, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{a, r}:
      (Equal.trans(Mu(), Me.Read(u, 0, Gr.U(Nat.add(i, p))), Me.Read(t, 0, Gr.U(Nat.add(i, p))), Me.Read(v, 0, Gr.U(Nat.add(i, p))), Wa.read0(t, u, e, Gr.U(Nat.add(i, p))), a), control(p, i, u, t, v, e, r))

def at(+two: Nat, +p: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +lt: Gc.Le(1n+p, Long(two)), +h: Control(two, u, v)) -> Sw.Same(v, u, Gr.U(Nat.add(16n, p))):
  (_, b) = h
  Equal.sym(Mu(), Me.Read(u, 0, Gr.U(Nat.add(16n, p))), Me.Read(v, 0, Gr.U(Nat.add(16n, p))), Bh.both.at(Long(two), p, u, 0, 16n, v, K.le.lt(p, Long(two), lt), b))

def Slot(+two: Nat) -> Nat:
  Nat.add(64n, Nat.mul(32n, two))

def slots(n: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +le: Gc.Le(n, Slot(two)), +h: Control(two, u, v)) -> Sw.Slots(n, v, u):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (at(two, Nat.add(48n, p), u, v, le, h), slots(p, two, u, v, K.le.trans(p, 1n+p, Slot(two), K.le.right(1n, p), le), h))

def zero(+u: Mm.Buffers, +v: Mm.Buffers, +i: U32, a: S.Control.is(u, i, 0), b: S.Control.is(v, i, 0)) -> Sw.Same(v, u, i):
  Equal.trans(Mu(), Me.Read(v, 0, i), Some{0}, Me.Read(u, 0, i), b, Equal.sym(Mu(), Me.Read(u, 0, i), Some{0}, a))

def sames(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +h: Control(two, u, v)) -> Sw.Sames(Sw.Regs(), v, u):
  (((a0, a5), ((b0, b5), w1)), _) = h
  (zero(u, v, 0, a0, b0), (w1, (zero(u, v, 5, a5, b5), (at(two, 1n, u, v, {==}, h), (at(two, 3n, u, v, {==}, h), (at(two, 5n, u, v, {==}, h), (at(two, 9n, u, v, {==}, h), (at(two, 13n, u, v, {==}, h),
    (at(two, 17n, u, v, {==}, h), (at(two, 18n, u, v, {==}, h), (at(two, 19n, u, v, {==}, h), (at(two, 20n, u, v, {==}, h), (at(two, 21n, u, v, {==}, h), (at(two, 22n, u, v, {==}, h), (at(two, 23n, u, v, {==}, h), (at(two, 25n, u, v, {==}, h),
      (at(two, 27n, u, v, {==}, h), (at(two, 28n, u, v, {==}, h), (at(two, 29n, u, v, {==}, h), (at(two, 35n, u, v, {==}, h), (at(two, 38n, u, v, {==}, h), (at(two, 39n, u, v, {==}, h), (at(two, 41n, u, v, {==}, h), Unit{})))))))))))))))))))))))

def count(l: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +h: Control(two, u, v)) -> Ca.Count(l, v, u):
  match l:
    case 0n:
      Unit{}
    case 1n+_:
      at(two, 16n, u, v, {==}, h)

# a word of 64 bits. i: its number less 8
def has(+two: Nat, +i: Nat, +n: Lr.Nums, +w: Nt.Wd, +u: Mm.Buffers, +v: Mm.Buffers, +lt: Gc.Le(2n+Nat.double(i), Long(two)), +c: Control(two, u, v), h: Ls.Has(n, w, u, 0, Nat.add(8n, i))) -> Ls.Has(n, w, v, 0, Nat.add(8n, i)):
  (+x, (+y, (r, (a, b)))) = h
  +d = Nat.double(i)
  +l1 = {K.le.trans(1n+d, 2n+d, Long(two), K.le.right(1n, 1n+d), lt) : Gc.Le(1n+d, Long(two))}
  (x, (y, (r, (Equal.trans(Mu(), Me.Read(v, 0, Ls.At(Nat.add(8n, i))), Me.Read(u, 0, Ls.At(Nat.add(8n, i))), Some{x}, (%Equal.sym(U32, Ls.At(Nat.add(8n, i)), Gr.U(Nat.add(16n, d)), Ls.at.u(Nat.add(8n, i))) : Sw.Same(v, u, _); at(two, d, u, v, l1, c)), a),
    Equal.trans(Mu(), Me.Read(v, 0, U32.add(Ls.At(Nat.add(8n, i)), 1)), Me.Read(u, 0, U32.add(Ls.At(Nat.add(8n, i)), 1)), Some{y}, (%Equal.sym(U32, U32.add(Ls.At(Nat.add(8n, i)), 1), Gr.U(1n+Nat.add(16n, d)), Ec.one(Nat.add(8n, i))) : Sw.Same(v, u, _); at(two, 1n+d, u, v, lt, c)), b)))))

def space(+two: Nat, +n: Lr.Nums, +u: Mm.Buffers, +v: Mm.Buffers, s: S.Space, +c: Control(two, u, v), h: S.Space.at(n, u, s)) -> S.Space.at(n, v, s):
  match s h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, +full, +end, +next}, _} Tuple{Tuple{r0, Tuple{r1, Tuple{r2, Tuple{r3, Tuple{r4, Tuple{r5, Tuple{r6, Tuple{r7, _}}}}}}}}, Tuple{a, Tuple{b, Tuple{d, Tuple{e, f}}}}}:
      ((has(two, 0n, n, Nt.Wd.adr{hp}, u, v, {==}, c, r0), (has(two, 1n, n, Nt.Wd.adr{l}, u, v, {==}, c, r1), (has(two, 2n, n, from, u, v, {==}, c, r2), (has(two, 3n, n, to, u, v, {==}, c, r3),
        (has(two, 4n, n, Nt.Wd.adr{top}, u, v, {==}, c, r4), (has(two, 5n, n, Nt.Wd.adr{full}, u, v, {==}, c, r5), (has(two, 6n, n, Nt.Wd.adr{end}, u, v, {==}, c, r6), (has(two, 7n, n, next, u, v, {==}, c, r7), Unit{})))))))),
        (has(two, 12n, n, Nt.Wd.adr{start}, u, v, {==}, c, a), (has(two, 13n, n, Nt.Wd.adr{old}, u, v, {==}, c, b), (has(two, 14n, n, Nt.Wd.num{0n}, u, v, {==}, c, d), (has(two, 17n, n, Nt.Wd.adr{lim}, u, v, {==}, c, e), has(two, 19n, n, Nt.Wd.adr{base}, u, v, {==}, c, f))))))

# The arrays
# ----------

def counts(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +p: Nat, +o: Control(two, u, v), +z: {W.Size(v, 1) == W.Size(u, 1) : Mu()}, h: Ls.Counts(True{}, u, 1, 16n, p)) -> Ls.Counts(True{}, v, 1, 16n, p):
  (+q, (a, (b, (s, ((c1, c2), (c3, c4)))))) = h
  (q, (a, (b, (Equal.trans(Mu(), W.Size(v, 1), W.Size(u, 1), Some{U32.mul(U32.from_nat(q), 16384)}, z, s),
    ((Equal.trans(Mu(), Me.Read(v, 0, 32), Me.Read(u, 0, 32), Some{U32.from_nat(p)}, at(two, 16n, u, v, {==}, o), c1), Equal.trans(Mu(), Me.Read(v, 0, 33), Me.Read(u, 0, 33), Some{0}, at(two, 17n, u, v, {==}, o), c2)),
      (Equal.trans(Mu(), Me.Read(v, 0, 34), Me.Read(u, 0, 34), Some{U32.from_nat(q)}, at(two, 18n, u, v, {==}, o), c3), Equal.trans(Mu(), Me.Read(v, 0, 35), Me.Read(u, 0, 35), Some{0}, at(two, 19n, u, v, {==}, o), c4)))))))

# the buffer of the arrays, and the size of the memory. That of a helper may have got longer: the host gives pages for all lanes
def Firsts(l: Nat, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Gc.And(Sc.Buffer.same(v, u, 2), {W.Size(v, 1) == W.Size(u, 1) : Mu()})
    case 1n+_:
      Gc.And(Sc.Buffer.same(v, u, 2), Hp.Ex(Nat, q => Gc.And({Nat.is_lt(q, Nb.n65536()) == True{} : Bool}, Pg.Size(v, q))))

def arrays(l: Nat, +two: Nat, +n: Lr.Nums, +u: Mm.Buffers, +v: Mm.Buffers, +m: H.Mem(), +k: H.Mem(), s: S.Space, +o: Control(two, u, v), f: Firsts(l, u, v), +e: {Nt.Mem.get(k, Nt.Flat.at()) == Ga.Arr(Nt.Mem.get(m, Nt.Flat.at())) : Nt.Wd}, h: S.Arrays.at(l, n, u, m, s)) -> S.Arrays.at(l, n, v, k, s):
  match l s f h:
    case 0n S.Space{_, _, _, _, +r, _} Tuple{+e2, +z} Tuple{Tuple{ar, az}, Tuple{+p, Tuple{en, c}}}:
      +w = Nt.Mem.get(m, Nt.Flat.at())
      (((%Equal.sym(Nt.Wd, Nt.Mem.get(k, Nt.Flat.at()), Ga.Arr(w), e) : Ls.Arrays(_, n, v); Pg.arrays(w, n, v, u, e2, at(two, 20n, u, v, {==}, o), at(two, 21n, u, v, {==}, o), at(two, 22n, u, v, {==}, o), at(two, 23n, u, v, {==}, o), ar)),
        (%Equal.sym(Nt.Wd, Nt.Mem.get(k, Nt.Flat.at()), Ga.Arr(w), e) : S.Arrays.zero(v, _); Pg.zero(v, u, m, m, {==}, e2, az))), (p, (en, counts(two, u, v, p, o, z, c))))
    case 1n+_ S.Space{_, _, _, _, _, _} Tuple{+e2, z} Tuple{a, b}:
      +w = Nt.Mem.get(m, Nt.Flat.at())
      (Pg.zeros(17n, v, u, e2, a), (%Equal.sym(Nt.Wd, Nt.Mem.get(k, Nt.Flat.at()), Ga.Arr(w), e) : S.Arrays.bare(n, v, _);
        Pg.bare(w, n, v, u, e2, (at(two, 16n, u, v, {==}, o), at(two, 17n, u, v, {==}, o)), (at(two, 18n, u, v, {==}, o), at(two, 19n, u, v, {==}, o)), (at(two, 20n, u, v, {==}, o), at(two, 21n, u, v, {==}, o)), (at(two, 22n, u, v, {==}, o), at(two, 23n, u, v, {==}, o)), z, b)))

def bare(l: Nat, +m: H.Mem(), +k: H.Mem(), +e: {Nt.Mem.get(k, Nt.Flat.at()) == Ga.Arr(Nt.Mem.get(m, Nt.Flat.at())) : Nt.Wd}, h: N.Bare(l, m)) -> N.Bare(l, k):
  match l:
    case 0n:
      Unit{}
    case 1n+_:
      %Equal.sym(Nt.Wd, Nt.Mem.get(k, Nt.Flat.at()), Ga.Arr(Nt.Mem.get(m, Nt.Flat.at())), e) : {Ar.At(Nt.Flat.ws(_), 0n) == Nt.Wd.num{0n} : Nt.Wd}
      h

def halves(+two: Nat) -> {Nat.double(Ln.Halves(two)) == Nat.add(64n, Slot(two)) : Nat}:
  Ln.halves(two)

# The own places
# --------------

# the word j of a place
def half(+a: Nat, +j: Nat) -> {Nat.double(Nat.add(j, a)) == Nat.add(Nat.double(a), Nat.double(j)) : Nat}:
  Equal.trans(Nat, Nat.double(Nat.add(j, a)), Nat.add(Nat.double(j), Nat.double(a)), Nat.add(Nat.double(a), Nat.double(j)), D0.double.add(j, a), K.add.comm(Nat.double(j), Nat.double(a)))

def two.le(+p: Nat, +j: Nat) -> Gc.Le(2n+Nat.double(j), 2n+Nat.double(Nat.add(p, j))):
  Li.le([p, j], [], Li.E.d{Li.E.v{1n}}, Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==})

# only what is read counts: a helper may see more pages than at its call
def reads(q: Maybe<&2, Nt.Wd>, +n: Lr.Nums, +ms: Lw.Marks(), +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +e0: {Me.Read(w, 1, Ls.At(a)) == Me.Read(u, 1, Ls.At(a)) : Mu()}, +e1: {Me.Read(w, 1, U32.add(Ls.At(a), 1)) == Me.Read(u, 1, U32.add(Ls.At(a), 1)) : Mu()}, h: Se.Word.told(q, n, ms, u, a)) -> Se.Word.told(q, n, ms, w, a):
  match q h:
    case None{} _:
      Unit{}
    case Some{+w0} Tuple{+lo, Tuple{+hi, Tuple{i, Tuple{r0, r1}}}}:
      (lo, (hi, (i, (Equal.trans(Mu(), Me.Read(w, 1, Ls.At(a)), Me.Read(u, 1, Ls.At(a)), Some{lo}, e0, r0), Equal.trans(Mu(), Me.Read(w, 1, U32.add(Ls.At(a), 1)), Me.Read(u, 1, U32.add(Ls.At(a), 1)), Some{hi}, e1, r1)))))

def words.told(k: Nat, +j: Nat, +i: Nat, +a: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +t: Mm.Buffers, +v: Mm.Buffers, +le: Gc.Le(Nat.double(Nat.add(k, j)), Nat.double(i)), +b: S.Words.both(Nat.double(i), t, 1, Nat.double(a), v, 1, Nat.double(a)), h: Se.Words.told(k, n, ms, m, t, Nat.add(j, a))) ->
  Se.Words.told(k, n, ms, m, v, Nat.add(j, a)):
  match k h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{x, r}:
      +d = Nat.double(j)
      +q = Nat.add(j, a)
      +l1 = {K.le.trans(2n+d, 2n+Nat.double(Nat.add(p, j)), Nat.double(i), two.le(p, j), le) : Gc.Le(2n+d, Nat.double(i))}
      +l0 = {K.le.trans(1n+d, 2n+d, Nat.double(i), K.le.right(1n, 1n+d), l1) : Gc.Le(1n+d, Nat.double(i))}
      +e0 = {Equal.trans(U32, Ls.At(q), Gr.U(Nat.double(q)), Gr.U(Nat.add(Nat.double(a), d)), Ls.at.u(q), Equal.cong(Nat, U32, x => Gr.U(x), Nat.double(q), Nat.add(Nat.double(a), d), half(a, j))) : {Ls.At(q) == Gr.U(Nat.add(Nat.double(a), d)) : U32}}
      +e1 = {Equal.trans(U32, U32.add(Ls.At(q), 1), Gr.U(1n+Nat.double(q)), Gr.U(Nat.add(Nat.double(a), 1n+d)), Ec.one(q), (%Equal.sym(Nat, Nat.add(Nat.double(a), 1n+d), 1n+Nat.add(Nat.double(a), d), K.add.succ(Nat.double(a), d)) : {Gr.U(1n+Nat.double(q)) == Gr.U(_) : U32};
        Equal.cong(Nat, U32, x => Gr.U(1n+x), Nat.double(q), Nat.add(Nat.double(a), d), half(a, j)))) : {U32.add(Ls.At(q), 1) == Gr.U(Nat.add(Nat.double(a), 1n+d)) : U32}}
      (reads(Nt.Wds.get(m, q), n, ms, t, v, q,
        (%Equal.sym(U32, Ls.At(q), Gr.U(Nat.add(Nat.double(a), d)), e0) : {Me.Read(v, 1, _) == Me.Read(t, 1, _) : Mu()}; Equal.sym(Mu(), Me.Read(t, 1, Gr.U(Nat.add(Nat.double(a), d))), Me.Read(v, 1, Gr.U(Nat.add(Nat.double(a), d))), Bh.both.at(Nat.double(i), d, t, 1, Nat.double(a), v, K.le.lt(d, Nat.double(i), l0), b))),
        (%Equal.sym(U32, U32.add(Ls.At(q), 1), Gr.U(Nat.add(Nat.double(a), 1n+d)), e1) : {Me.Read(v, 1, _) == Me.Read(t, 1, _) : Mu()}; Equal.sym(Mu(), Me.Read(t, 1, Gr.U(Nat.add(Nat.double(a), 1n+d))), Me.Read(v, 1, Gr.U(Nat.add(Nat.double(a), 1n+d))), Bh.both.at(Nat.double(i), 1n+d, t, 1, Nat.double(a), v, K.le.lt(1n+d, Nat.double(i), l1), b))), x),
        words.told(p, 1n+j, i, a, n, ms, m, t, v, (%Equal.sym(Nat, Nat.add(p, 1n+j), 1n+Nat.add(p, j), K.add.succ(p, j)) : Gc.Le(Nat.double(_), Nat.double(i)); le), b, r))

# LEMMA: the slice has the words that the buffers of the walk have in the same places
def spots.told(ps: H.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +t: Mm.Buffers, +v: Mm.Buffers, b: Se.Spots.both(ps, t, v), h: Se.Spots.told(ps, n, ms, m, t)) -> Se.Spots.told(ps, n, ms, m, v):
  match ps b h:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +k}, +rest} Tuple{x, r} Tuple{w, o}:
      (words.told(k, 0n, k, a, n, ms, m, t, v, (%Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : Gc.Le(Nat.double(_), Nat.double(k)); K.le.refl(Nat.double(k))), x, w), spots.told(rest, n, ms, m, t, v, r, o))

# The call
# --------

# what the walk and the slice are to each other
def Two(+l: Nat, +two: Nat, +q: Nat, +y: Rt.Layout, +s: S.Space, +u: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Control(two, u, v), Firsts(l, u, v)), Gc.And(Se.Spots.both(S.Space.spans(y, s), t, v), Gc.And(Wa.Fits16(q), Wa.Pages(v, q))))

# what the buffers say of the two memories
def Real(+n: Lr.Nums, +ms: Lw.Marks(), +shown: H.Spots(), +notes: H.Spots(), +m1: H.Mem(), +m0: H.Mem(), +vs: List<&2, S.Put>, +t: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Se.Spots.told(Nm.Open(shown, notes), n, ms, m1, v), Lw.Words(S.Puts.on(vs, m0), n, ms, t, 1, 0n))

# LEMMA: the slice has all words of the memory
def words(+l: Nat, +two: Nat, +q: Nat, +y: Rt.Layout, +s: S.Space, +ks: H.Spots(), +shown: H.Spots(), +notes: H.Spots(), +m1: H.Mem(), +m0: H.Mem(), +vs: List<&2, S.Put>, +n: Lr.Nums, +ms: Lw.Marks(), +u: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, w: Two(l, two, q, y, s, u, t, v), r: Real(n, ms, shown, notes, m1, m0, vs, t, v), h: Nm.Stood(q, y, s, ks, shown, notes, m1, m0, vs)) ->
  Lw.Words(Nm.Now(q, y, s, shown, notes, m1, m0, vs), n, ms, v, 1, 0n):
  match w r h:
    case Tuple{_, Tuple{b, Tuple{+fq, +pg}}} Tuple{a, +wt} Tuple{_, Tuple{_, Tuple{+li, _}}}:
      +m2 = S.Puts.on(vs, m0)
      Nm.words(q, Nm.Open(shown, notes), S.Space.spans(y, s), m1, m2, n, ms, v, fq, pg, li, a, spots.told(S.Space.spans(y, s), n, ms, m2, t, v, b, Se.spots.told(S.Space.spans(y, s), n, ms, m2, t, t, {==}, wt)))

# the parts of the call that the slice says
def Parts(+n: Lr.Nums, +l: Nat, +u: Mm.Buffers, +m: H.Mem(), +s: S.Space) -> Data:
  Gc.And(Gc.And(S.Space.at(n, u, s), Gc.And(S.Space.is_tight(s), Ls.Has(n, Nt.Wd.adr{N.Space.old(s)}, u, 0, 28n))), Gc.And(S.Arrays.at(l, n, u, m, s), Gc.And(Ah.Flats(m, N.Pages.most()), N.Bare(l, m))))

def parts(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ss.Call, +w: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: N.Call.at(n, ms, top, l, c, w, x, v, S.Cells{m, shown, notes, ss}, s)) -> Parts(n, l, v, m, s):
  match x h:
    case S.Cpu{+pc, +fp, +alt, +cp, +acc} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{sp, Tuple{Tuple{ti, Tuple{_, sd}}, Tuple{ar, Tuple{fl, Tuple{_, Tuple{_, Tuple{_, ba}}}}}}}}}}}}}}}}:
      ((sp, (ti, sd)), (ar, (fl, ba)))

def holds.all(+m: H.Mem(), +k: H.Mem(), +y: S.Lay, +ks: H.Spots(), +shown: H.Spots(), zs: Gc.Tree, ws: List<&2, Nt.Wd>, +kp: H.Keeps(m, y, ks, k, y, shown), +g: Ah.Grows(m, k), h: S.Holds.all(m, y, ks, zs, ws)) -> S.Holds.all(k, y, shown, zs, ws):
  match zs ws h:
    case Gc.Tree.nil{} Nil{} _:
      Unit{}
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      (H.keep(m, y, ks, k, y, shown, x, w, kp, g, a), holds.all(m, k, y, ks, shown, rest, more, kp, g, b))
    case Gc.Tree.nil{} Con{_, _} e:
      match e:
    case Gc.Tree.con{_, _} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} Con{_, _} e:
      match e:
    case Gc.Tree.cell{_, _, _} Nil{} e:
      match e:
    case Gc.Tree.cell{_, _, _} Con{_, _} e:
      match e:

def moved.of(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +l: Nat, +c: Ss.Call, +w: Nt.Wd, +x: S.Cpu, +q: Nat, +y: Rt.Layout, +s: S.Space, +ks: H.Spots(), +shown: H.Spots(), +notes: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +m1: H.Mem(), +m0: H.Mem(), +vs: List<&2, S.Put>, +u: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers,
  +et: {two == Nat.double(top) : Nat}, +wide: Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), top), +e: {Nt.Mem.get(Nm.Now(q, y, s, shown, notes, m1, m0, vs), Nt.Flat.at()) == Ga.Arr(Nt.Mem.get(m0, Nt.Flat.at())) : Nt.Wd}, kp: Nm.Kept(m0, Nm.Now(q, y, s, shown, notes, m1, m0, vs), S.Space.lay(s), ks, shown), wo: Lw.Words(Nm.Now(q, y, s, shown, notes, m1, m0, vs), n, ms, v, 1, 0n),
  co: Gc.And(Control(two, u, v), Firsts(l, u, v)), pa: Parts(n, l, u, m0, s), +h: N.Call.at(n, ms, top, l, c, w, x, u, S.Cells{m0, ks, ns, ss}, s)) -> N.Call.at(n, ms, top, l, c, w, x, v, S.Cells{Nm.Now(q, y, s, shown, notes, m1, m0, vs), shown, notes, ss2}, s):
  match kp co pa:
    case Tuple{_, +kk} Tuple{+o, f} Tuple{Tuple{sp, Tuple{ti, sd}}, Tuple{ar, Tuple{+fl, ba}}}:
      +k = Nm.Now(q, y, s, shown, notes, m1, m0, vs)
      +g = Nm.grows(m0, k, e, fl)
      Ca.move(n, ms, top, two, l, c, w, x, v, u, m0, k, ks, shown, ns, notes, ss, ss2, s, s, Slot(two), et, halves(two), {==}, wide, slots(Slot(two), two, u, v, K.le.refl(Slot(two)), o), sames(two, u, v, o), count(l, two, u, v, o),
        ws => ho => holds.all(m0, k, S.Space.lay(s), ks, shown, Ss.Call.trees(c), ws, kk, g, ho), wo, space(two, n, u, v, s, o, sp), ti, arrays(l, two, n, u, v, m0, k, s, o, f, e, ar), Nm.flats.of(m0, k, N.Pages.most(), e, fl), bare(l, m0, k, e, ba), has(two, 20n, n, Nt.Wd.adr{N.Space.old(s)}, u, v, {==}, o, sd), Ca.helped(n, ms, top, l, c, w, x, u, S.Cells{m0, ks, ns, ss}, s, h), h)

def first(-A: Data, -B: Data, h: Gc.And(A, B)) -> A:
  (a, _) = h
  a

def low(+q: Nat, +y: Rt.Layout, +s: S.Space, +ks: H.Spots(), +shown: H.Spots(), +notes: H.Spots(), +m1: H.Mem(), +m0: H.Mem(), +vs: List<&2, S.Put>, h: Nm.Stood(q, y, s, ks, shown, notes, m1, m0, vs)) -> Gc.Le(2n, Nm.T(q)):
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{Tuple{Tuple{Tuple{_, +a}, _}, _}, _}, _}}}:
      K.le.trans(2n, 4n, Nm.T(q), {==}, a)

# LAW
def moved(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +l: Nat, +c: Ss.Call, +w: Nt.Wd, +x: S.Cpu, +q: Nat, +y: Rt.Layout, +s: S.Space, +ks: H.Spots(), +shown: H.Spots(), +notes: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +m1: H.Mem(), +m0: H.Mem(), +vs: List<&2, S.Put>, +u: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers,
  +et: {two == Nat.double(top) : Nat}, +wide: Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), top), +b: Two(l, two, q, y, s, u, t, v), +r: Real(n, ms, shown, notes, m1, m0, vs, t, v), +d: Nm.Stood(q, y, s, ks, shown, notes, m1, m0, vs), +h: N.Call.at(n, ms, top, l, c, w, x, u, S.Cells{m0, ks, ns, ss}, s)) ->
  N.Call.at(n, ms, top, l, c, w, x, v, S.Cells{Nm.Now(q, y, s, shown, notes, m1, m0, vs), shown, notes, ss2}, s):
  moved.of(n, ms, top, two, l, c, w, x, q, y, s, ks, shown, notes, ns, ss, ss2, m1, m0, vs, u, t, v, et, wide, Nm.arrays(q, y, s, ks, shown, notes, m1, m0, vs, low(q, y, s, ks, shown, notes, m1, m0, vs, d), d), Nm.kept(q, y, s, ks, shown, notes, m1, m0, vs, d),
    words(l, two, q, y, s, ks, shown, notes, m1, m0, vs, n, ms, u, t, v, b, r, d), first(Gc.And(Control(two, u, v), Firsts(l, u, v)), Gc.And(Se.Spots.both(S.Space.spans(y, s), t, v), Gc.And(Wa.Fits16(q), Wa.Pages(v, q))), b), parts(n, ms, top, l, c, w, x, u, m0, ks, ns, ss, s, h), h)
