# The start of the program, after the way back
# ============================================
#
# When no turn is left before the call, the lane stands at it: u has the control of the walk that came here, v is the slice of the lane, with the same memory. LEMMA start: the lane is on its way from the call, and no turn of it is done yet (walk.far of ./lanes_next_call.bend).
# The walk starts at w: the control of u with the other buffers of v.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/frames.bend as Fr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/ins_step.bend as Is
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/group.bend as G
import ./lanes_boots_host.bend as Bh
import ./lanes_halt_settle.bend as Hz
import ./lanes_halts_near.bend as Hn
import ./lanes_holds.bend as H
import ./lanes_next_call.bend as Nc
import ./lanes_next_moved.bend as Mv
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S
import ./lanes_told_words.bend as Tw
import ./lanes_topped.bend as Td2
import ./lanes_topped_cap.bend as Cp
import ./lanes_stands.bend as Sd
import ./lanes_watch.bend as Wa
import ./lanes_words.bend as Lw

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# Where the walk starts
# ---------------------

def Mixed(+u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Sc.Buffer.same(w, u, 0), Gc.And(Sc.Buffer.same(w, v, 1), Gc.And(Sc.Buffer.same(w, v, 2), Sc.Buffer.same(w, v, 3))))

def mixed.of(m: MB(), +u: Mm.Buffers, +v: Mm.Buffers, +n: U32, +e: {Mm.Buffers.at(u, 0) == m : MB()}, +s: {W.Size.of(m) == Some{n} : Mu()}) -> Hp.Ex(Mm.Buffers, w => Mixed(u, v, w)):
  match m e s:
    case None{} _ s:
      K.none.some(U32, Hp.Ex(Mm.Buffers, w => Mixed(u, v, w)), n, s)
    case Some{+d} e _:
      (Mm.Buffers.with(v, 0, d), (Equal.trans(MB(), Mm.Buffers.at(Mm.Buffers.with(v, 0, d), 0), Some{d}, Mm.Buffers.at(u, 0), W.with.same(v, 0, d), Equal.sym(MB(), Mm.Buffers.at(u, 0), Some{d}, e)), (W.with.other(v, 0, d, 1, {==}), (W.with.other(v, 0, d, 2, {==}), W.with.other(v, 0, d, 3, {==})))))

# The words of the memory
# -----------------------

def words(ws: List<&2, Nt.Wd>, +i: Nat, +k: Nat, +n: Lr.Nums, +u: Mm.Buffers, +v: Mm.Buffers, +l: Gc.Le(Nat.add(List.length(&2, Nt.Wd, ws), i), k), +b: S.Words.both(Nat.double(k), u, 1, 0n, v, 1, 0n), h: Ls.Words(ws, n, u, 1, i)) -> Ls.Words(ws, n, v, 1, i):
  match ws l h:
    case Nil{} _ _:
      Unit{}
    case Con{+w, +rest} +l Tuple{x, t}:
      +l1 = {K.le.trans(1n+i, 1n+Nat.add(List.length(&2, Nt.Wd, rest), i), k, K.le.right(List.length(&2, Nt.Wd, rest), i), l) : Gc.Le(1n+i, k)}
      ((%K.add.zero(i) : Ls.Has(n, w, v, 1, _); Tw.has.moved(n, w, u, v, Nat.add(i, 0n), Tw.half(i, k, 0n, u, v, l1, b), Tw.other(i, k, 0n, u, v, l1, b), (%Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : Ls.Has(n, w, u, 1, _); x))),
        words(rest, 1n+i, k, n, u, v, (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i), 1n+Nat.add(List.length(&2, Nt.Wd, rest), i), K.add.succ(List.length(&2, Nt.Wd, rest), i)) : Gc.Le(_, k); l), b, t))

def told(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +u: Mm.Buffers, +v: Mm.Buffers, +b: S.Words.both(Nat.double(List.length(&2, Nt.Wd, m)), u, 1, 0n, v, 1, 0n), h: Lw.Words(m, n, ms, u, 1, 0n)) -> Lw.Words(m, n, ms, v, 1, 0n):
  words(m, 0n, List.length(&2, Nt.Wd, m), Lw.Marked(n, ms), u, v, (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, m), 0n), List.length(&2, Nt.Wd, m), K.add.zero(List.length(&2, Nt.Wd, m))) : Gc.Le(_, List.length(&2, Nt.Wd, m)); K.le.refl(List.length(&2, Nt.Wd, m))), b, h)

# The call
# --------

def says(+u: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, +e: Sc.Buffer.same(w, u, 0), h: S.Control.is(u, i, x)) -> S.Control.is(w, i, x):
  Equal.trans(Mu(), Me.Read(w, 0, i), Me.Read(u, 0, i), Some{x}, Wa.read0(u, w, e, i), h)

def calm(+u: Mm.Buffers, +w: Mm.Buffers, +e: Sc.Buffer.same(w, u, 0), h: N.Calm(u)) -> N.Calm(w):
  (a, c) = h
  (says(u, w, 0, 0, e, a), says(u, w, 5, 0, e, c))

def both(+n: Nat, +i: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +e: Sc.Buffer.same(w, u, 0)) -> S.Words.both(n, w, 0, i, u, 0, i):
  Mv.control(n, i, w, u, u, e, Se.words.refl(n, u, 0, i))

def back(+u: Mm.Buffers, +w: Mm.Buffers, +e: Sc.Buffer.same(w, u, 0)) -> Sc.Buffer.same(u, w, 0):
  Equal.sym(MB(), Mm.Buffers.at(w, 0), Mm.Buffers.at(u, 0), e)

def ground(+n: Lr.Nums, +top: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +e: Sc.Buffer.same(w, u, 0), h: N.Ground.frame(0n, n, top, u)) -> N.Ground.frame(0n, n, top, w):
  match h:
    case Tuple{+t, Tuple{+bank, Tuple{p, Tuple{a, b}}}}:
      (t, (bank, (p, (says(u, w, 64, U32.add(t, 33), e, a), says(u, w, 65, Gr.U(Fr.Fp(0n, top, bank)), e, b)))))

def call(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +c: Ss.Call, +k: Nt.Wd, x: S.Cpu, +u: Mm.Buffers, +w: Mm.Buffers, cs: S.Cells, +s: S.Space, +e: Sc.Buffer.same(w, u, 0), +e2: Sc.Buffer.same(w, u, 2), +z: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, wo: Lw.Words(S.Cells.mem(cs), n, ms, w, 1, 0n), h: N.Call.at(n, ms, top, 0n, c, k, x, u, cs, s)) -> N.Call.at(n, ms, top, 0n, c, k, x, w, cs, s):
  match x cs wo h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} S.Cells{+m, +shown, _, _} wo Tuple{+bank, Tuple{+p, Tuple{+ws, Tuple{r, Tuple{pl, Tuple{ep, Tuple{wh, Tuple{ho, Tuple{_, Tuple{spc, Tuple{Tuple{ti, Tuple{hz, old}}, Tuple{ar, Tuple{fl, Tuple{ea, Tuple{+ca, Tuple{gr, ba}}}}}}}}}}}}}}}}:
      +o = {((ca, (calm(u, w, e, ca), Wa.read0(u, w, e, 1))), both(Mv.Long(two), 16n, w, u, back(u, w, e))) : Mv.Control(two, u, w)}
      (bank, (p, (ws, (r, (pl, (ep, (Hz.words(ws, n, 0, Fr.Fp(1n, top, bank), u, w, e, wh), (ho, (wo, (Mv.space(two, n, u, w, s, o, spc), ((ti, (says(u, w, 57, 0, e, hz), Wa.has0(u, w, e, n, Nt.Wd.adr{N.Space.old(s)}, 28n, old))),
        (Hn.arrays(n, m, s, u, w, both(48n, 16n, u, w, e), e2, z, ar), (fl, (ea, (calm(u, w, e, ca), (ground(n, top, u, w, e, gr), ba))))))))))))))))

# The pages
# ---------

# the count of the pages is the same word in both, and it is the size
def size(+n: Lr.Nums, +m: H.Mem(), +two: Nat, s: S.Space, +u: Mm.Buffers, +v: Mm.Buffers, +b: S.Words.both(Mv.Long(two), u, 0, 16n, v, 0, 16n), cn: N.Counted(v), h: S.Arrays.at(0n, n, u, m, s)) -> {W.Size(v, 1) == W.Size(u, 1) : Mu()}:
  match s cn h:
    case S.Space{_, _, _, _, +r, _} Tuple{+x, Tuple{+z, Tuple{a, Tuple{d, Tuple{_, +e}}}}} Tuple{_, Tuple{+p, Tuple{_, Tuple{+q, Tuple{_, Tuple{_, Tuple{f, Tuple{_, Tuple{g, _}}}}}}}}}:
      +i = {K.some.inj(U32, U32.from_nat(q), x, Equal.trans(Mu(), Some{U32.from_nat(q)}, Me.Read(u, 0, 34), Some{x}, Equal.sym(Mu(), Me.Read(u, 0, 34), Some{U32.from_nat(q)}, g), Equal.trans(Mu(), Me.Read(u, 0, 34), Me.Read(v, 0, 34), Some{x}, Bh.both.at(Mv.Long(two), 18n, u, 0, 16n, v, {==}, b), a))) : {U32.from_nat(q) == x : U32}}
      Equal.trans(Mu(), W.Size(v, 1), Some{z}, W.Size(u, 1), d, Equal.sym(Mu(), W.Size(u, 1), Some{z}, Equal.trans(Mu(), W.Size(u, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Some{z}, f,
        (%Equal.sym(U32, z, U32.mul(x, 16384), e) : {Some{U32.mul(U32.from_nat(q), 16384)} == Some{_} : Mu()}; %i : {Some{U32.mul(U32.from_nat(q), 16384)} == Some{U32.mul(_, 16384)} : Mu()}; {==}))))

# The word of the frames that a collection keeps
# ----------------------------------------------

def is.num(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.num{_}:
      True{}
    case _:
      False{}

def word(q: Maybe<&2, Nt.Wd>, +m: H.Mem(), +a: Nat, +x: Nat, +n: Lr.Nums, +v: Mm.Buffers, +e: {Nt.Wds.get(m, a) == q : Maybe<&2, Nt.Wd>}, +f: {Maybe.default(&2, Nt.Wd, q, Nt.Wd.raw{Nil{}}) == Nt.Wd.num{x} : Nt.Wd}, h: Ls.Words(m, n, v, 1, 0n)) -> Ls.Has(n, Nt.Wd.num{x}, v, 1, a):
  match q e f:
    case None{} _ f:
      K.ff(Ls.Has(n, Nt.Wd.num{x}, v, 1, a), Equal.cong(Nt.Wd, Bool, w => is.num(w), Nt.Wd.raw{Nil{}}, Nt.Wd.num{x}, f))
    case Some{+w} e f:
      %f : Ls.Has(n, _, v, 1, a)
      %K.add.zero(a) : Ls.Has(n, w, v, 1, _)
      Ls.word.get(m, a, n, v, 1, 0n, w, h, Equal.trans(Maybe<&2, Nt.Wd>, List.get(&2, Nt.Wd, m, a), Nt.Wds.get(m, a), Some{w}, Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(m, a), List.get(&2, Nt.Wd, m, a), Rf.wds.get.eq(m, a)), e))

def read(+n: Lr.Nums, +v: Mm.Buffers, +a: Nat, +x: Nat, h: Ls.Has(n, Nt.Wd.num{x}, v, 1, a)) -> {Me.Read(v, 1, Ls.At(a)) == Some{U32.from_nat(x)} : Mu()}:
  match h:
    case (+lo, (+hi, (+r, (+y, _)))):
      %Is.wd.num.lo(n, x, lo, hi, r) : {Me.Read(v, 1, Ls.At(a)) == Some{_} : Mu()}
      y

def late(+b: Nat) -> {Nat.add(Nat.sub(Nat.add(960n, b), 959n), 958n) == Td2.Late(b) : Nat}:
  %K.add.comm(958n, b) : {1n+_ == Td2.Late(b) : Nat}
  {==}

def kept.at(+b: Nat, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +m: H.Mem(), +n: Lr.Nums, +x: Nat, +v: Mm.Buffers, +k: N.Room.keeps(m, S.Space{start, lim, Nat.add(960n, b), old, r, y}, x), +h: Ls.Words(m, n, v, 1, 0n)) -> {Me.Read(v, 1, Se.Cap.at(S.Space{start, lim, Nat.add(960n, b), old, r, y})) == Some{U32.from_nat(x)} : Mu()}:
  %Cp.at(start, lim, b, old, r, y) : {Me.Read(v, 1, _) == Some{U32.from_nat(x)} : Mu()}
  read(n, v, Td2.Late(b), x, word(Nt.Wds.get(m, Td2.Late(b)), m, Td2.Late(b), x, n, v, {==}, (%late(b) : {Nt.Mem.get(m, _) == Nt.Wd.num{x} : Nt.Wd}; k), h))

def kept(s: S.Space, +m: H.Mem(), +n: Lr.Nums, +x: Nat, +v: Mm.Buffers, lo: Gc.Le(960n, Sd.Base(s)), k: N.Room.keeps(m, s, x), h: Ls.Words(m, n, v, 1, 0n)) -> {Me.Read(v, 1, Se.Cap.at(s)) == Some{U32.from_nat(x)} : Mu()}:
  match s lo k:
    case S.Space{+start, +lim, +base, +old, +r, +y} +lo k:
      +b = Nat.sub(base, 960n)
      %K.le.sub(960n, base, lo) : {Me.Read(v, 1, Se.Cap.at(S.Space{start, lim, _, old, r, y})) == Some{U32.from_nat(x)} : Mu()}
      kept.at(b, start, lim, old, r, y, m, n, x, v, (%Equal.sym(Nat, Nat.add(960n, b), base, K.le.sub(960n, base, lo)) : N.Room.keeps(m, S.Space{start, lim, _, old, r, y}, x); k), h)

# The start
# ---------

def mem.at(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ss.Call, +w: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: N.Call.at(n, ms, top, l, c, w, x, v, S.Cells{m, shown, notes, ss}, s)) -> Lw.Words(m, n, ms, v, 1, 0n):
  match x h:
    case S.Cpu{+pc, +fp, +alt, +cp, +acc} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{wo, _}}}}}}}}}:
      wo

def arrays.at(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ss.Call, +w: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: N.Call.at(n, ms, top, l, c, w, x, v, S.Cells{m, shown, notes, ss}, s)) -> S.Arrays.at(l, n, v, m, s):
  match x h:
    case S.Cpu{+pc, +fp, +alt, +cp, +acc} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{ar, _}}}}}}}}}}}}:
      ar

# the mode is one in which a collection keeps the 24 words
def Keeps(+v: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(U32, o => Gc.And(S.Link.is(v, two, G.At.mode(), o), {24n == Se.Cap.of(o) : Nat}))

def calls(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +e: Sc.Buffer.same(w, u, 0), h: N.Calls.in(u, two)) -> N.Calls.in(w, two):
  match h:
    case Tuple{Tuple{a, b}, z}:
      ((Wa.link0(u, w, e, two, G.At.follow(), 0, a), Wa.link0(u, w, e, two, G.At.copy(), 0, b)), Equal.trans(Mu(), W.Size(w, 0), W.Size(u, 0), Some{Gr.U(Sl.Slice.size(two))}, Hz.size(0, u, w, e), z))

def start.at(g: N.Prog, +c: Ss.Call, +k: Nt.Wd, cs: S.Cells, +s: S.Space, +x: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +lo: Gc.Le(960n, Sd.Base(s)), +mx: Mixed(u, v, w), +st: S.Cpu.stands(x, v), +z: S.Control.is(v, 0, 0), +ld: N.Loads.same(S.Cells.mem(cs), u, v, N.Prog.two(g)), +sc: N.Scan.same(u, v, N.Prog.two(g)), +zu: S.Control.is(u, 0, 0), +ca: N.Calls.in(u, N.Prog.two(g)), +cn: N.Counted(v), +ke: Keeps(v, N.Prog.two(g)), +ro: N.Room.keeps(S.Cells.mem(cs), s, 24n),
  +tw: N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, v, N.Prog.two(g), cs, s), +h: N.Prog.calls(g, 0n, c, k, x, u, cs, s)) -> N.Lane.goes.far(Some{N.Far.on{False{}, 0n, False{}}}, g, 0n, None{}, c, Nil{}, cs, s, v):
  match g cs mx ld sc ca cn ke ro tw h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} S.Cells{+m, +ks, +ns, +ss} Tuple{+e0, Tuple{+e1, Tuple{+e2, +e3}}} Tuple{+a1, Tuple{+a2, Tuple{+a3, +a0}}} +sc +ca +cn +ke +ro +tw +h:
      +wv = {told(m, n, ms, u, v, a1, mem.at(n, ms, top, 0n, c, k, x, u, m, ks, ns, ss, s, h)) : Lw.Words(m, n, ms, v, 1, 0n)}
      +z1 = {Equal.trans(Mu(), W.Size(w, 1), W.Size(v, 1), W.Size(u, 1), Hz.size(1, v, w, e1), size(n, m, two, s, u, v, a0, cn, arrays.at(n, ms, top, 0n, c, k, x, u, m, ks, ns, ss, s, h))) : {W.Size(w, 1) == W.Size(u, 1) : Mu()}}
      +u2 = {Equal.trans(MB(), Mm.Buffers.at(w, 2), Mm.Buffers.at(v, 2), Mm.Buffers.at(u, 2), e2, Equal.sym(MB(), Mm.Buffers.at(u, 2), Mm.Buffers.at(v, 2), a2)) : Sc.Buffer.same(w, u, 2)}
      Nc.walk.far(N.Far.on{False{}, 0n, False{}}, N.Prog{bs, n, y, top, two, ms}, 0n, None{}, c, Nil{}, Nil{}, S.Cells{m, ks, ns, ss}, s, m, ks, k, x, w, v, Unit{},
        ((calls(two, u, w, e0, ca), (st, ((e1, (e2, e3)), (Mv.control(Mv.Long(two), 16n, w, u, v, e0, a0), (Mv.control(4n, Nat.add(Sl.Slice.links(two), 96n), w, u, v, e0, sc), Equal.trans(Mu(), Me.Read(v, 0, 0), Some{0}, Me.Read(w, 0, 0), z, Equal.sym(Mu(), Me.Read(w, 0, 0), Some{0}, says(u, w, 0, 0, e0, zu)))))))),
          (call(n, ms, top, two, c, k, x, u, w, S.Cells{m, ks, ns, ss}, s, e0, u2, z1, Tw.kept(m, Lw.Marked(n, ms), v, w, 0n, e1, wv), h), ((((Nil{}, {==}), Se.same.refl(Con{Se.Bottom(), ks}, m)), Cp.now(0n, s, 24n, v, two, kept(s, m, Lw.Marked(n, ms), 24n, v, lo, ro, wv), ke)), (Unit{}, tw)))))

def start.of(+g: N.Prog, +c: Ss.Call, +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +x: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers, +lo: Gc.Le(960n, Sd.Base(s)), mw: Hp.Ex(Mm.Buffers, w => Mixed(u, v, w)), +st: S.Cpu.stands(x, v), +z: S.Control.is(v, 0, 0), +ld: N.Loads.same(S.Cells.mem(cs), u, v, N.Prog.two(g)), +sc: N.Scan.same(u, v, N.Prog.two(g)), +zu: S.Control.is(u, 0, 0), +ca: N.Calls.in(u, N.Prog.two(g)), +cn: N.Counted(v), +ke: Keeps(v, N.Prog.two(g)), +ro: N.Room.keeps(S.Cells.mem(cs), s, 24n),
  +tw: N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, v, N.Prog.two(g), cs, s), +h: N.Prog.calls(g, 0n, c, k, x, u, cs, s)) -> N.Lane.goes.far(Some{N.Far.on{False{}, 0n, False{}}}, g, 0n, None{}, c, Nil{}, cs, s, v):
  (+w, +mx) = mw
  start.at(g, c, k, cs, s, x, u, v, w, lo, mx, st, z, ld, sc, zu, ca, cn, ke, ro, tw, h)

# LEMMA
def start(g: N.Prog, +c: Ss.Call, +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +x: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers, +lo: Gc.Le(960n, Sd.Base(s)), +st: S.Cpu.stands(x, v), +z: S.Control.is(v, 0, 0), +ld: N.Loads.same(S.Cells.mem(cs), u, v, N.Prog.two(g)), +sc: N.Scan.same(u, v, N.Prog.two(g)), +zu: S.Control.is(u, 0, 0), +ca: N.Calls.in(u, N.Prog.two(g)), +cn: N.Counted(v), +ke: Keeps(v, N.Prog.two(g)), +ro: N.Room.keeps(S.Cells.mem(cs), s, 24n),
  +tw: N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, v, N.Prog.two(g), cs, s), +h: N.Prog.calls(g, 0n, c, k, x, u, cs, s)) -> N.Lane.goes.far(Some{N.Far.on{False{}, 0n, False{}}}, g, 0n, None{}, c, Nil{}, cs, s, v):
  match g ca h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{+sn, +zs} +h:
      start.of(N.Prog{bs, n, y, top, two, ms}, c, k, cs, s, x, u, v, lo, mixed.of(Mm.Buffers.at(u, 0), u, v, Gr.U(Sl.Slice.size(two)), {==}, zs), st, z, ld, sc, zu, (sn, zs), cn, ke, ro, tw, h)
