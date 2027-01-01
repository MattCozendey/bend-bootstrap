# All that the lane has at its next call
# ======================================
#
# The walk is at the call e, with the memory m0 and the buffers u (Meets.law of ./lanes_meets.bend); t is u with the forks ys that the lane noted, and v is what the lane has. LAW joined: there is a memory K of the lane and a list zs of what it
# noted, so that the lane stands at e in v with K, and watches the frames xs that it had and those of zs.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/note_code.bend as Nc
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/nums.bend as Nb
import ../../../../Shared/proofs/num.bend as Nb2
import ../../../../Shared/proofs/amount.bend as Am
import ./lanes_apart.bend as Ap
import ./lanes_block.bend as Bl
import ./lanes_gather.bend as Ga
import ./lanes_holds.bend as H
import ./lanes_mixed.bend as Mx
import ./lanes_next_call.bend as Sq
import ./lanes_next_forks.bend as Nk
import ./lanes_next_frames.bend as Nf
import ./lanes_next_memory.bend as Nm
import ./lanes_next_moved.bend as Mo
import ./lanes_next_notes.bend as No
import ./lanes_next_watched.bend as Nw
import ./lanes_now.bend as N
import ./lanes_own_notes.bend as On
import ./lanes_own_view.bend as O
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S
import ./lanes_walk_turn.bend as Wt
import ./lanes_watch.bend as Wa
import ./lanes_words.bend as Lw

# The notes
# ---------

# the notes are all in the buffer 1
def Ones(ps: O.Ps()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Nc.Note{+b, _, _}, rest}:
      Gc.And({b == 1 : U32}, Ones(rest))

def ones.app(ps: O.Ps(), +qs: O.Ps(), h: Ones(ps), g: Ones(qs)) -> Ones(List.append(&2, Nc.Note, ps, qs)):
  match ps h:
    case Nil{} _:
      g
    case Con{Nc.Note{_, _, _}, +rest} Tuple{a, r}:
      (a, ones.app(rest, qs, r, g))

def ones.halves(ys: N.Halfs(), +a: Nat) -> Ones(On.Halves(ys, a)):
  match ys:
    case Nil{}:
      Unit{}
    case Con{N.Half{_, _}, rest}:
      ({==}, ({==}, ones.halves(rest, 1n+a)))

def ones.notes(ys: N.Halfs(), +n: Nat, +s: S.Space) -> Ones(On.Notes(ys, n, s)):
  match ys:
    case Nil{}:
      Unit{}
    case Con{+h, +rest}:
      ones.app(On.Halves(Con{h, rest}, S.Space.watch(s, n)), [On.Cell(Nat.sub(S.Space.watch(s, 0n), 1n), 0, Gr.U(Nat.add(n, 1n+List.length(&2, N.Half, rest))))], ones.halves(Con{h, rest}, S.Space.watch(s, n)), ({==}, Unit{}))

def ones.kept(+ys: N.Halfs(), +n: Nat, +s: S.Space, +ps: O.Ps(), k: Wt.Kept(ys, n, s, ps)) -> Ones(ps):
  %Equal.sym(O.Ps(), ps, On.Notes(ys, n, s), k) : Ones(_)
  ones.notes(ys, n, s)

def mid(m: O.Ms(), +rest: O.Ps(), +z: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: U32, +c: U32, +e: {Me.Write(z, 1, i, x) == m : O.Ms()}, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, k => O.Puts(rest, k)) == Some{u} : O.Ms()}, +o: {U32.is_eq(c, 1) == False{} : Bool},
  next: @+k: Mm.Buffers -> {O.Puts(rest, k) == Some{u} : O.Ms()} -> Sc.Buffer.same(u, k, c)) -> Sc.Buffer.same(u, z, c):
  match m:
    case None{}:
      K.none.some(Mm.Buffers, Sc.Buffer.same(u, z, c), u, h)
    case Some{+k}:
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, c), Mm.Buffers.at(k, c), Mm.Buffers.at(z, c), next(k)(h), Sc.buffer.keep(z, 1, i, x, k, c, o, e))

def puts(ps: O.Ps(), +z: Mm.Buffers, +u: Mm.Buffers, +c: U32, +o: {U32.is_eq(c, 1) == False{} : Bool}, h: {O.Puts(ps, z) == Some{u} : O.Ms()}, g: Ones(ps)) -> Sc.Buffer.same(u, z, c):
  match ps g:
    case Nil{} _:
      %K.some.inj(Mm.Buffers, z, u, h) : Sc.Buffer.same(_, z, c)
      {==}
    case Con{Nc.Note{+b, +i, +x}, +rest} Tuple{+b1, r}:
      mid(Me.Write(z, 1, i, x), rest, z, u, i, x, c, {==}, (%b1 : {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, Me.Write(z, _, i, x), k => O.Puts(rest, k)) == Some{u} : O.Ms()}; h), o, +k => q => puts(rest, k, u, c, o, q, r))

# LEMMA: what the notes do not change
def Silent(+u: Mm.Buffers, +t: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Sc.Buffer.same(u, t, 0), Sc.Buffer.same(t, u, 2)), {W.Size(t, 1) == W.Size(u, 1) : Maybe<&2, U32>})

def silent.of(+u: Mm.Buffers, +t: Mm.Buffers, +ys: N.Halfs(), +n: Nat, +s: S.Space, h: Hp.Ex(O.Ps(), ps => Gc.And(Wt.Kept(ys, n, s, ps), {O.Puts(ps, u) == Some{t} : O.Ms()}))) -> Silent(u, t):
  (+ps, (k, +e)) = h
  +o = {ones.kept(ys, n, s, ps, k) : Ones(ps)}
  ((Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(t, 0), Mm.Buffers.at(u, 0), puts(ps, u, t, 0, {==}, e, o)), puts(ps, u, t, 2, {==}, e, o)), Wt.puts.size(ps, 1, u, t, e))

def silent(+u: Mm.Buffers, +t: Mm.Buffers, +ys: N.Halfs(), +n: Nat, +s: S.Space, h: N.Notes.kept(ys, n, s, u, t)) -> Silent(u, t):
  silent.of(u, t, ys, n, s, Wt.kept.to(ys, n, s, u, t, h))

# The buffers
# -----------

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Mu() -> Data:
  Maybe<&2, U32>

# r is t, but with the memory of v: so the lane has the arrays of the walk, which a helper does not see in v
def Mixed(+t: Mm.Buffers, +v: Mm.Buffers, +r: Mm.Buffers) -> Data:
  Gc.And(Sc.Buffer.same(r, v, 1), Gc.And(Sc.Buffer.same(r, t, 0), Gc.And(Sc.Buffer.same(r, t, 2), Sc.Buffer.same(r, t, 3))))

def mixed.at(d: Mb(), +t: Mm.Buffers, +v: Mm.Buffers, +x: U32, +e: {Mm.Buffers.at(v, 1) == d : Mb()}, h: {W.Size(v, 1) == Some{x} : Mu()}) -> Hp.Ex(Mm.Buffers, r => Mixed(t, v, r)):
  match d:
    case None{}:
      K.none.some(U32, Hp.Ex(Mm.Buffers, r => Mixed(t, v, r)), x, (%e : {W.Size.of(_) == Some{x} : Mu()}; h))
    case Some{+b}:
      (Mm.Buffers.with(t, 1, b), (Equal.trans(Mb(), Mm.Buffers.at(Mm.Buffers.with(t, 1, b), 1), Some{b}, Mm.Buffers.at(v, 1), W.with.same(t, 1, b), Equal.sym(Mb(), Mm.Buffers.at(v, 1), Some{b}, e)), (W.with.other(t, 1, b, 0, {==}), (W.with.other(t, 1, b, 2, {==}), W.with.other(t, 1, b, 3, {==})))))

# The parts of the call
# ---------------------

def told(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ss.Call, +w: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: N.Call.at(n, ms, top, l, c, w, x, v, S.Cells{m, shown, notes, ss}, s)) ->
  Gc.And(Gc.And(Lw.Words(m, n, ms, v, 1, 0n), Gc.And(N.Calm(v), Ah.Flats(m, N.Pages.most()))), Hp.Ex(H.Mem(), ws => Gc.And({w == N.Call.word(c, ws) : Nt.Wd}, S.Holds.all(m, S.Space.lay(s), shown, Ss.Call.trees(c), ws)))):
  match x h:
    case S.Cpu{+pc, +fp, +alt, +cp, +acc} Tuple{_, Tuple{_, Tuple{+ws, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{e, ho}, Tuple{wo, Tuple{_, Tuple{_, Tuple{_, Tuple{fl, Tuple{_, Tuple{cm, Tuple{_, _}}}}}}}}}}}}}}}}:
      ((wo, (cm, fl)), (ws, (e, ho)))

def holds(+c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +good: Ss.T(Ss.Call.is_good(c)), h: Hp.Ex(H.Mem(), ws => Gc.And({w == N.Call.word(c, ws) : Nt.Wd}, S.Holds.all(m, y, shown, Ss.Call.trees(c), ws)))) -> S.Holds(m, y, shown, Re.Frames.tree(S.Call.frames(c)), w):
  (+ws, (+e, +ho)) = h
  %Equal.sym(Nt.Wd, w, N.Call.word(c, ws), e) : S.Holds(m, y, shown, Re.Frames.tree(S.Call.frames(c)), _)
  Nf.word(c, good, ws, m, y, shown, ho)

# The slice
# ---------

def calm(+u: Mm.Buffers, +r: Mm.Buffers, +e: Sc.Buffer.same(r, u, 0), h: N.Calm(u)) -> N.Calm(r):
  match h:
    case Tuple{+a, Tuple{+b, +c}}:
      (Equal.trans(Mu(), Me.Read(r, 0, 0), Me.Read(u, 0, 0), Some{0}, O.buffer.read(r, u, 0, 0, e), a), (Equal.trans(Mu(), Me.Read(r, 0, 1), Me.Read(u, 0, 1), Some{0}, O.buffer.read(r, u, 0, 1, e), b), Equal.trans(Mu(), Me.Read(r, 0, 5), Me.Read(u, 0, 5), Some{0}, O.buffer.read(r, u, 0, 5, e), c)))

def reads(n: Nat, +i: Nat, +b: U32, +u: Mm.Buffers, +r: Mm.Buffers, +e: Sc.Buffer.same(u, r, b)) -> S.Words.both(n, u, b, i, r, b, i):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (O.buffer.read(u, r, b, Gr.U(Nat.add(i, p)), e), reads(p, i, b, u, r, e))

def left(n: Nat, +b: U32, +i: Nat, +j: Nat, +t: Mm.Buffers, +r: Mm.Buffers, +v: Mm.Buffers, +e: Sc.Buffer.same(r, t, b), h: S.Words.both(n, t, b, i, v, b, j)) -> S.Words.both(n, r, b, i, v, b, j):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{a, z}:
      (Equal.trans(Mu(), Me.Read(r, b, Gr.U(Nat.add(i, p))), Me.Read(t, b, Gr.U(Nat.add(i, p))), Me.Read(v, b, Gr.U(Nat.add(j, p))), O.buffer.read(r, t, b, Gr.U(Nat.add(i, p)), e), a), left(p, b, i, j, t, r, v, e, z))

def both.same(+b: U32, +a: Mm.Buffers, +m: Mm.Buffers, +z: Mm.Buffers, e: Sc.Buffer.same(a, m, b), h: Sc.Buffer.same(m, z, b)) -> Sc.Buffer.same(a, z, b):
  Equal.trans(Mb(), Mm.Buffers.at(a, b), Mm.Buffers.at(m, b), Mm.Buffers.at(z, b), e, h)

def link(+u: Mm.Buffers, +r: Mm.Buffers, +two: Nat, +i: U32, +x: U32, +e: Sc.Buffer.same(r, u, 0), h: S.Link.is(u, two, i, x)) -> S.Link.is(r, two, i, x):
  Equal.trans(Mu(), S.Link(r, two, i), S.Link(u, two, i), Some{x}, O.buffer.read(r, u, 0, U32.add(Gr.U(Sl.Slice.links(two)), i), e), h)

def scans(+u: Mm.Buffers, +r: Mm.Buffers, +two: Nat, +e: Sc.Buffer.same(r, u, 0), h: N.Calls.in(u, two)) -> N.Calls.in(r, two):
  ((a, b), z) = h
  ((link(u, r, two, G.At.follow(), 0, e, a), link(u, r, two, G.At.copy(), 0, e, b)), Equal.trans(Mu(), W.Size(r, 0), W.Size(u, 0), Some{Gr.U(Sl.Slice.size(two))}, Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), d => W.Size.of(d), Mm.Buffers.at(r, 0), Mm.Buffers.at(u, 0), e), z))

def arrays(l: Nat, s: S.Space, +t: Mm.Buffers, +r: Mm.Buffers, +v: Mm.Buffers, +e: Sc.Buffer.same(r, t, 2), h: Se.Rest.both(l, s, t, v)) -> Sq.Arrays.same(l, r, v):
  match l s h:
    case 0n S.Space{_, _, _, _, _, _} Tuple{_, Tuple{a, _}}:
      both.same(2, r, t, v, e, a)
    case 1n+_ _ _:
      Unit{}

def zeros(n: Nat, +b: U32, +u: Mm.Buffers, +r: Mm.Buffers, +e: Sc.Buffer.same(r, u, b), h: S.Words.zero(n, u, b)) -> S.Words.zero(n, r, b):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{a, z}:
      (Equal.trans(Mu(), Me.Read(r, b, Gr.U(p)), Me.Read(u, b, Gr.U(p)), Some{0}, O.buffer.read(r, u, b, Gr.U(p), e), a), zeros(p, b, u, r, e, z))

# fewer pages than 65536
def few(+q: Nat, +f: Wa.Fits16(q)) -> {Nat.is_lt(q, Nb.n65536()) == True{} : Bool}:
  %Nb2.fits.eq(Nb.n16(), q, f) : {Nat.is_lt(_, Nb.n65536()) == True{} : Bool}
  Am.to.lt(Nb.n16(), Nb2.from(Nb.n16(), q))

# the arrays and the size of the memory
def firsts(l: Nat, s: S.Space, +u: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +r: Mm.Buffers, +e1: Sc.Buffer.same(r, v, 1), +e2: Sc.Buffer.same(r, t, 2), +e3: Sc.Buffer.same(t, u, 2), +z: {W.Size(t, 1) == W.Size(u, 1) : Mu()}, +q: Nat, +fq: Wa.Fits16(q), +pq: Wa.Pages(v, q), h: Se.Rest.both(l, s, t, v)) -> Mo.Firsts(l, u, r):
  match l s h:
    case 0n S.Space{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{+x, Tuple{+st, Tuple{+sv, _}}}}}:
      (both.same(2, r, t, u, e2, e3), (%Equal.sym(Mb(), Mm.Buffers.at(r, 1), Mm.Buffers.at(v, 1), e1) : {W.Size.of(_) == W.Size(u, 1) : Mu()}; K.trans3(Mu(), W.Size(v, 1), Some{x}, W.Size(t, 1), W.Size(u, 1), sv, Equal.sym(Mu(), W.Size(t, 1), Some{x}, st), z)))
    case 1n+_ S.Space{_, _, _, _, _, _} _:
      (both.same(2, r, t, u, e2, e3), (q, (few(q, fq), (%Equal.sym(Mb(), Mm.Buffers.at(r, 1), Mm.Buffers.at(v, 1), e1) : {W.Size.of(_) == Some{U32.mul(U32.from_nat(q), 16384)} : Mu()}; pq))))

# what r is to the walk and to the slice
def Stands(+l: Nat, +two: Nat, +q: Nat, +y: Rt.Layout, +s: S.Space, +u: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +r: Mm.Buffers) -> Data:
  Gc.And(Mo.Two(l, two, q, y, s, u, t, r), Gc.And(N.Calls.in(r, two), Sq.Seen(l, two, r, v)))

# LEMMA
def stands(+l: Nat, +two: Nat, +q: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +u: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +r: Mm.Buffers, +mx: Mixed(t, v, r), +si: Silent(u, t), vw: Wt.View(l, y, ks, s, t, v, two), +cm: N.Calm(u), sn: N.Calls.in(u, two), a: N.Arrays.none(l, u), +sz: {Me.Read(v, 0, 0) == Me.Read(t, 0, 0) : Maybe<&2, U32>}, +fq: Wa.Fits16(q), +pq: Wa.Pages(v, q)) -> Stands(l, two, q, y, s, u, t, v, r):
  match mx si vw:
    case Tuple{+e1, Tuple{+e0, Tuple{+e2, +e3}}} Tuple{Tuple{+s0, +s2}, +z} Tuple{Tuple{_, Tuple{sp, Tuple{+re, Tuple{+b3, +w}}}}, sc}:
      +ur = {both.same(0, r, t, u, e0, Equal.sym(Mb(), Mm.Buffers.at(u, 0), Mm.Buffers.at(t, 0), s0)) : Sc.Buffer.same(r, u, 0)}
      +ru = {Equal.sym(Mb(), Mm.Buffers.at(r, 0), Mm.Buffers.at(u, 0), ur) : Sc.Buffer.same(u, r, 0)}
      ((((((cm, calm(u, r, ur, cm)), reads(Mo.Long(two), 16n, 0, u, r, ru)), firsts(l, s, u, t, v, r, e1, e2, s2, z, q, fq, pq, re))),
        (Se.spots.moved(S.Space.spans(y, s), t, v, r, Equal.sym(Mb(), Mm.Buffers.at(r, 1), Mm.Buffers.at(v, 1), e1), sp), (fq, (%Equal.sym(Mb(), Mm.Buffers.at(r, 1), Mm.Buffers.at(v, 1), e1) : {W.Size.of(_) == Some{U32.mul(U32.from_nat(q), 16384)} : Mu()}; pq)))),
        (scans(u, r, two, ur, sn), ((e1, (arrays(l, s, t, r, v, e2, re), both.same(3, r, t, v, e3, b3))), (left(Mo.Long(two), 0, 16n, 16n, t, r, v, e0, w), (left(4n, 0, Nat.add(Sl.Slice.links(two), 96n), Nat.add(Sl.Slice.links(two), 96n), t, r, v, e0, sc), Equal.trans(Mu(), Me.Read(v, 0, 0), Me.Read(t, 0, 0), Me.Read(r, 0, 0), sz, Equal.sym(Mu(), Me.Read(r, 0, 0), Me.Read(t, 0, 0), O.buffer.read(r, t, 0, 0, e0))))))))

# r has the memory of v
def told.at(k: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +v: Mm.Buffers, +r: Mm.Buffers, +e: Sc.Buffer.same(r, v, 1), +a: Nat, h: Se.Words.told(k, n, ms, m, v, a)) -> Se.Words.told(k, n, ms, m, r, a):
  match k h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{x, z}:
      (Mo.reads(Nt.Wds.get(m, a), n, ms, v, r, a, O.buffer.read(r, v, 1, Ls.At(a), e), O.buffer.read(r, v, 1, U32.add(Ls.At(a), 1), e), x), told.at(p, n, ms, m, v, r, e, 1n+a, z))

def told.all(ps: H.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +v: Mm.Buffers, +r: Mm.Buffers, +e: Sc.Buffer.same(r, v, 1), h: Se.Spots.told(ps, n, ms, m, v)) -> Se.Spots.told(ps, n, ms, m, r):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +k}, +rest} Tuple{x, z}:
      (told.at(k, n, ms, m, v, r, e, a, x), told.all(rest, n, ms, m, v, r, e, z))

def opened(+ps: H.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +v: Mm.Buffers, +r: Mm.Buffers, +t: Mm.Buffers, mx: Mixed(t, v, r), to: Se.Spots.told(ps, n, ms, m, v)) -> Se.Spots.told(ps, n, ms, m, r):
  (+e, _) = mx
  told.all(ps, n, ms, m, v, r, e, to)

# The call
# --------

def T(+q: Nat) -> Nat:
  No.T(q)

# the place s2 of the lane at the call e, in parts: its list begins behind the word b
def Sp(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +rs: Gc.Regs, +y: S.Lay) -> S.Space:
  No.Sp(start, lim, b, old, rs, y)

# what the cells say of the lane: m1 is the memory of the state
def Cells(+q: Nat, +y: Rt.Layout, +s: S.Space, +ks: H.Spots(), +shown: H.Spots(), +notes: H.Spots(), +m1: H.Mem(), +m0: H.Mem()) -> Data:
  Gc.And(Gc.And(S.Space.fit(y, s), Wa.Apart.spans(y, s)), Gc.And(Hp.Spots.apart(Wa.Area(s), 0n, 4n), Gc.And(Nm.Lie(q, Nm.Open(shown, notes), S.Space.spans(y, s)), Gc.And(Hp.Spots.same(Con{Se.Bottom(), ks}, m1, m0), Hp.Spots.more(ks, shown)))))

def stood(+q: Nat, +y: Rt.Layout, +s: S.Space, +ks: H.Spots(), +shown: H.Spots(), +notes: H.Spots(), +m1: H.Mem(), +m0: H.Mem(), +vs: List<&2, S.Put>, h: Cells(q, y, s, ks, shown, notes, m1, m0), i: S.Puts.in(vs, Wa.Area(s))) -> Nm.Stood(q, y, s, ks, shown, notes, m1, m0, vs):
  match h:
    case Tuple{Tuple{f, +a}, Tuple{b, c}}:
      ((f, Wa.room(y, s, a)), ((i, b), c))

def lie(+q: Nat, +y: Rt.Layout, +s: S.Space, +ks: H.Spots(), +shown: H.Spots(), +notes: H.Spots(), +m1: H.Mem(), +m0: H.Mem(), h: Cells(q, y, s, ks, shown, notes, m1, m0)) -> Nm.Lie(q, Nm.Open(shown, notes), S.Space.spans(y, s)):
  (_, (_, (a, _))) = h
  a

# WHAT THE LANE HAS. r: the buffers of its machine, zs: what it noted since the call before, k: its memory
def Has(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +l: Nat, +e: Ss.Call, +w: Nt.Wd, +x: S.Cpu, +s: S.Space, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m1: H.Mem(), +v: Mm.Buffers, +xs: Nw.Lists(), +ys: N.Halfs(), +kd: Nat, +r: Mm.Buffers, +zs: No.Noteds(), +k: H.Mem()) -> Data:
  Gc.And(Gc.And(Gc.And(N.Calls.in(r, two), Sq.Seen(l, two, r, v)), Gc.And(N.Call.at(n, ms, top, l, e, w, x, r, S.Cells{k, shown, notes, ss}, s), N.Stay(Nm.Open(shown, notes), k, m1))),
    Gc.And(Gc.And(N.Noted.fine(zs, e, kd), {No.Halfs.len(ys) == No.Count(zs) : Nat}), Gc.And(N.Room.now(k, s, Nat.add(Nw.Many(xs), No.Count(zs))), N.Watched.at(List.append(&2, S.Frames(), xs, S.Watched.noted(zs)), k, S.Space.lay(s), shown, S.Space.watch(s, 0n), w, Nf.Len(S.Call.frames(e))))))

def Next(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +l: Nat, +e: Ss.Call, +w: Nt.Wd, +x: S.Cpu, +s: S.Space, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m1: H.Mem(), +v: Mm.Buffers, +xs: Nw.Lists(), +ys: N.Halfs(), +kd: Nat) -> Data:
  Hp.Ex(Mm.Buffers, r => Hp.Ex(No.Noteds(), zs => Hp.Ex(H.Mem(), k => Has(n, ms, top, two, l, e, w, x, s, shown, notes, ss, m1, v, xs, ys, kd, r, zs, k))))

def list(+q: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +rs: Gc.Regs, +ly: S.Lay, +shown: H.Spots(), +notes: H.Spots(), +m1: H.Mem(), +m0: H.Mem(), +vs: List<&2, S.Put>, h: Hp.Spots.same(S.Space.spans(y, Sp(start, lim, b, old, rs, ly)), S.Puts.on(vs, m0), Nm.Now(q, y, Sp(start, lim, b, old, rs, ly), shown, notes, m1, m0, vs))) -> Nw.Room(b, m0, vs, Nm.Now(q, y, Sp(start, lim, b, old, rs, ly), shown, notes, m1, m0, vs)):
  (a, _) = h
  (%K.sub.zero(b) : {Hp.Mem.words(960n, Nm.Now(q, y, Sp(start, lim, b, old, rs, ly), shown, notes, m1, m0, vs), _) == Hp.Mem.words(960n, S.Puts.on(vs, m0), _) : H.Mem()}; a)

# with the list zs and what the notes wrote
def done(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +l: Nat, +e: Ss.Call, +w: Nt.Wd, +x: S.Cpu, +q0: Nat, +q: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +rs: Gc.Regs, +ly: S.Lay, +ks: H.Spots(), +shown: H.Spots(), +notes: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +m1: H.Mem(), +m0: H.Mem(),
  +u: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +r: Mm.Buffers, +xs: Nw.Lists(), +ys: N.Halfs(), +kd: Nat, +zs: No.Noteds(), +et: {two == Nat.double(top) : Nat}, +wide: Gc.Le(Gc.Tree.count(Ss.Call.trees(e)), top), +few: Gc.Le(Nat.add(Nw.Many(xs), No.Count(zs)), 24n), +nf: N.Noted.fine(zs, e, kd), +ln: {No.Halfs.len(ys) == No.Count(zs) : Nat},
  +ca: N.Call.at(n, ms, top, l, e, w, x, u, S.Cells{m0, ks, ns, ss}, Sp(start, lim, b, old, rs, ly)), +fl: Ah.Flats(m0, N.Pages.most()), +ho: S.Holds(m0, ly, ks, Re.Frames.tree(S.Call.frames(e)), w), +wa: N.Watched.at(xs, m0, ly, ks, S.Space.watch(Sp(start, lim, b, old, rs, ly), 0n), w, Nf.Len(S.Call.frames(e))),
  +ce: Cells(q, y, Sp(start, lim, b, old, rs, ly), ks, shown, notes, m1, m0), +to: Se.Spots.told(Nm.Open(shown, notes), n, ms, m1, r), st: Stands(l, two, q, y, Sp(start, lim, b, old, rs, ly), u, t, v, r), h: No.Done(zs, Nw.Many(xs), Sp(start, lim, b, old, rs, ly), n, ms, Nf.Len(S.Call.frames(e)), m0, w, t, q0)) ->
    Next(n, ms, top, two, l, e, w, x, Sp(start, lim, b, old, rs, ly), shown, notes, ss2, m1, v, xs, ys, kd):
  match st h:
    case Tuple{+tw, Tuple{sc, se}} Tuple{+vs, Tuple{+k0, Tuple{Tuple{+ek, Tuple{+vi, vm}}, Tuple{li, Tuple{rm, Tuple{wo, _}}}}}}:
      +s = Sp(start, lim, b, old, rs, ly)
      +d = {stood(q, y, s, ks, shown, notes, m1, m0, vs, ce, vi) : Nm.Stood(q, y, s, ks, shown, notes, m1, m0, vs)}
      +k = {Nm.Now(q, y, s, shown, notes, m1, m0, vs) : H.Mem()}
      +ar = {Nm.arrays(q, y, s, ks, shown, notes, m1, m0, vs, Mo.low(q, y, s, ks, shown, notes, m1, m0, vs, d), d) : {Nt.Mem.get(k, Nt.Flat.at()) == Ga.Arr(Nt.Mem.get(m0, Nt.Flat.at())) : Nt.Wd}}
      +lie = {lie(q, y, s, ks, shown, notes, m1, m0, ce) : Nm.Lie(q, Nm.Open(shown, notes), S.Space.spans(y, s))}
      +ls = {list(q, y, start, lim, b, old, rs, ly, shown, notes, m1, m0, vs, Nm.own(q, Nm.Open(shown, notes), S.Space.spans(y, s), m1, S.Puts.on(vs, m0), lie)) : Nw.Room(b, m0, vs, k)}
      (r, (zs, (k, (((sc, se), (Mo.moved(n, ms, top, two, l, e, w, x, q, y, s, ks, shown, notes, ns, ss, ss2, m1, m0, vs, u, t, r, et, wide, tw, (to, (%ek : Lw.Words(_, n, ms, t, 1, 0n); wo)), d, ca),
        Mx.back(Nm.Open(shown, notes), k, m1, Nm.back(Nm.Open(shown, notes), m1, k, Nm.open(q, Nm.Open(shown, notes), S.Space.spans(y, s), m1, S.Puts.on(vs, m0), lie))))),
          ((nf, ln), (Nw.room(Nat.add(Nw.Many(xs), No.Count(zs)), start, lim, b, old, rs, ly, m0, vs, k, ls, (%ek : N.Room.now(_, s, Nat.add(Nw.Many(xs), No.Count(zs))); rm)),
            Nw.all(xs, zs, kd, start, lim, b, old, rs, ly, m0, vs, k, ks, shown, e, w, few, ls, (Nm.kept(q, y, s, ks, shown, notes, m1, m0, vs, d), (Nm.grows(m0, k, ar, fl), ho)), vm, wa, (%ek : No.Listed(zs, _, S.Space.watch(s, Nw.Many(xs)), Nf.Len(S.Call.frames(e)), m0, w); li), nf)))))))

# What is given
# -------------

# the walk at its call, and the notes of the lane
def Walk(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +l: Nat, +e: Ss.Call, +w: Nt.Wd, +x: S.Cpu, +q0: Nat, +s: S.Space, +ks: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +m0: H.Mem(), +u: Mm.Buffers, +t: Mm.Buffers, +xs: Nw.Lists(), +ys: N.Halfs(), +hs: N.Halfs(), +kd: Nat) -> Data:
  Gc.And(Gc.And(N.Call.at(n, ms, top, l, e, w, x, u, S.Cells{m0, ks, ns, ss}, s), Gc.And(N.Calls.in(u, two), N.Arrays.none(l, u))), Gc.And(Gc.And(Bl.Forks.at(hs, n, e, m0, w, kd), N.Halves.start(ys, hs)),
    Gc.And(Gc.And(N.Watched.at(xs, m0, S.Space.lay(s), ks, S.Space.watch(s, 0n), w, Nf.Len(S.Call.frames(e))), N.Room.now(m0, s, Nw.Many(xs))), Gc.And(N.Notes.kept(ys, Nw.Many(xs), s, u, t), Gc.And(Wa.Fits16(q0), Wa.Pages(u, q0))))))

def forked(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +l: Nat, +e: Ss.Call, +w: Nt.Wd, +x: S.Cpu, +q0: Nat, +q: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +rs: Gc.Regs, +ly: S.Lay, +ks: H.Spots(), +shown: H.Spots(), +notes: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +m1: H.Mem(), +m0: H.Mem(),
  +u: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +r: Mm.Buffers, +xs: Nw.Lists(), +ys: N.Halfs(), +kd: Nat, +et: {two == Nat.double(top) : Nat}, +wide: Gc.Le(Gc.Tree.count(Ss.Call.trees(e)), top), +few: Gc.Le(Nat.add(Nw.Many(xs), No.Halfs.len(ys)), 24n), +lg: Gc.Le(Nat.add(960n, b), T(q0)),
  +ca: N.Call.at(n, ms, top, l, e, w, x, u, S.Cells{m0, ks, ns, ss}, Sp(start, lim, b, old, rs, ly)), +fl: Ah.Flats(m0, N.Pages.most()), +wo: Lw.Words(m0, n, ms, u, 1, 0n), +ho: S.Holds(m0, ly, ks, Re.Frames.tree(S.Call.frames(e)), w), +wa: N.Watched.at(xs, m0, ly, ks, S.Space.watch(Sp(start, lim, b, old, rs, ly), 0n), w, Nf.Len(S.Call.frames(e))), +rm: N.Room.now(m0, Sp(start, lim, b, old, rs, ly), Nw.Many(xs)),
  +kp: N.Notes.kept(ys, Nw.Many(xs), Sp(start, lim, b, old, rs, ly), u, t), +fq: Wa.Fits16(q0), +pg: Wa.Pages(u, q0), +ce: Cells(q, y, Sp(start, lim, b, old, rs, ly), ks, shown, notes, m1, m0), +to: Se.Spots.told(Nm.Open(shown, notes), n, ms, m1, r), +st: Stands(l, two, q, y, Sp(start, lim, b, old, rs, ly), u, t, v, r), h: Nk.Out(ys, e, n, ms, m0, w, kd)) ->
    Next(n, ms, top, two, l, e, w, x, Sp(start, lim, b, old, rs, ly), shown, notes, ss2, m1, v, xs, ys, kd):
  (+zs, (+nf, +hd)) = h
  +ln = {No.heads.len(ys, zs, n, ms, Nf.Len(S.Call.frames(e)), m0, w, hd) : {No.Halfs.len(ys) == No.Count(zs) : Nat}}
  +fw = {(%ln : Gc.Le(Nat.add(Nw.Many(xs), _), 24n); few) : Gc.Le(Nat.add(Nw.Many(xs), No.Count(zs)), 24n)}
  done(n, ms, top, two, l, e, w, x, q0, q, y, start, lim, b, old, rs, ly, ks, shown, notes, ns, ss, ss2, m1, m0, u, t, v, r, xs, ys, kd, zs, et, wide, fw, nf, ln, ca, fl, ho, wa, ce, to, st,
    No.notes(ys, zs, Nw.Many(xs), start, lim, b, old, rs, ly, n, ms, Nf.Len(S.Call.frames(e)), m0, w, u, t, q0, fq, lg, hd, fw, rm, (wo, pg), kp))

def at.call(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +l: Nat, +e: Ss.Call, +w: Nt.Wd, +x: S.Cpu, +q0: Nat, +q: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +rs: Gc.Regs, +ly: S.Lay, +ks: H.Spots(), +shown: H.Spots(), +notes: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +m1: H.Mem(), +m0: H.Mem(),
  +u: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +xs: Nw.Lists(), +ys: N.Halfs(), +hs: N.Halfs(), +kd: Nat, +et: {two == Nat.double(top) : Nat}, +wide: Gc.Le(Gc.Tree.count(Ss.Call.trees(e)), top), +good: Ss.T(Ss.Call.is_good(e)), +few: Gc.Le(Nat.add(Nw.Many(xs), No.Halfs.len(ys)), 24n), +lg: Gc.Le(Nat.add(960n, b), T(q0)),
  +ca: N.Call.at(n, ms, top, l, e, w, x, u, S.Cells{m0, ks, ns, ss}, Sp(start, lim, b, old, rs, ly)), sn: N.Calls.in(u, two), an: N.Arrays.none(l, u), +fk: Bl.Forks.at(hs, n, e, m0, w, kd), hs0: N.Halves.start(ys, hs), +wa: N.Watched.at(xs, m0, ly, ks, S.Space.watch(Sp(start, lim, b, old, rs, ly), 0n), w, Nf.Len(S.Call.frames(e))), +rm: N.Room.now(m0, Sp(start, lim, b, old, rs, ly), Nw.Many(xs)),
  +kp: N.Notes.kept(ys, Nw.Many(xs), Sp(start, lim, b, old, rs, ly), u, t), +fq0: Wa.Fits16(q0), +pg0: Wa.Pages(u, q0), +fq: Wa.Fits16(q), +pq: Wa.Pages(v, q), +sz: {Me.Read(v, 0, 0) == Me.Read(t, 0, 0) : Maybe<&2, U32>}, vw: Wt.View(l, y, ks, Sp(start, lim, b, old, rs, ly), t, v, two), +ce: Cells(q, y, Sp(start, lim, b, old, rs, ly), ks, shown, notes, m1, m0), +to: Se.Spots.told(Nm.Open(shown, notes), n, ms, m1, v),
  rx: Hp.Ex(Mm.Buffers, r => Mixed(t, v, r)), tc: Gc.And(Gc.And(Lw.Words(m0, n, ms, u, 1, 0n), Gc.And(N.Calm(u), Ah.Flats(m0, N.Pages.most()))), Hp.Ex(H.Mem(), ws => Gc.And({w == N.Call.word(e, ws) : Nt.Wd}, S.Holds.all(m0, ly, ks, Ss.Call.trees(e), ws))))) ->
    Next(n, ms, top, two, l, e, w, x, Sp(start, lim, b, old, rs, ly), shown, notes, ss2, m1, v, xs, ys, kd):
  match rx tc:
    case Tuple{+r, +mx} Tuple{Tuple{+wo, Tuple{+cm, +fl}}, hh}:
      +s = Sp(start, lim, b, old, rs, ly)
      +ho = {holds(e, w, m0, ly, ks, good, hh) : S.Holds(m0, ly, ks, Re.Frames.tree(S.Call.frames(e)), w)}
      forked(n, ms, top, two, l, e, w, x, q0, q, y, start, lim, b, old, rs, ly, ks, shown, notes, ns, ss, ss2, m1, m0, u, t, v, r, xs, ys, kd, et, wide, few, lg, ca, fl, wo, ho, wa, rm, kp, fq0, pg0, ce, opened(Nm.Open(shown, notes), n, ms, m1, v, r, t, mx, to),
        stands(l, two, q, y, ks, s, u, t, v, r, mx, silent(u, t, ys, Nw.Many(xs), s, kp), vw, cm, sn, an, sz, fq, pq), Nk.forks(ys, hs, e, n, ms, m0, ks, s, w, kd, hs0, fk, ho))

# LAW
def joined(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +l: Nat, +e: Ss.Call, +w: Nt.Wd, +x: S.Cpu, +q0: Nat, +q: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +rs: Gc.Regs, +ly: S.Lay, +ks: H.Spots(), +shown: H.Spots(), +notes: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +m1: H.Mem(), +m0: H.Mem(),
  +u: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +xs: Nw.Lists(), +ys: N.Halfs(), +hs: N.Halfs(), +kd: Nat, +et: {two == Nat.double(top) : Nat}, +wide: Gc.Le(Gc.Tree.count(Ss.Call.trees(e)), top), +good: Ss.T(Ss.Call.is_good(e)), +few: Gc.Le(Nat.add(Nw.Many(xs), No.Halfs.len(ys)), 24n), +lg: Gc.Le(Nat.add(960n, b), T(q0)),
  wk: Walk(n, ms, top, two, l, e, w, x, q0, Sp(start, lim, b, old, rs, ly), ks, ns, ss, m0, u, t, xs, ys, hs, kd), +fq: Wa.Fits16(q), +pq: Wa.Pages(v, q), +sz: {Me.Read(v, 0, 0) == Me.Read(t, 0, 0) : Maybe<&2, U32>}, vw: Wt.View(l, y, ks, Sp(start, lim, b, old, rs, ly), t, v, two), +ce: Cells(q, y, Sp(start, lim, b, old, rs, ly), ks, shown, notes, m1, m0), +to: Se.Spots.told(Nm.Open(shown, notes), n, ms, m1, v)) ->
    Next(n, ms, top, two, l, e, w, x, Sp(start, lim, b, old, rs, ly), shown, notes, ss2, m1, v, xs, ys, kd):
  match wk:
    case Tuple{Tuple{+ca, Tuple{sn, an}}, Tuple{Tuple{+fk, hs0}, Tuple{Tuple{+wa, +rm}, Tuple{+kp, Tuple{+fq0, +pg0}}}}}:
      at.call(n, ms, top, two, l, e, w, x, q0, q, y, start, lim, b, old, rs, ly, ks, shown, notes, ns, ss, ss2, m1, m0, u, t, v, xs, ys, hs, kd, et, wide, good, few, lg, ca, sn, an, fk, hs0, wa, rm, kp, fq0, pg0, fq, pq, sz, vw, ce, to, mixed.at(Mm.Buffers.at(v, 1), t, v, U32.mul(U32.from_nat(q), 16384), {==}, pq), told(n, ms, top, l, e, w, x, u, m0, ks, ns, ss, Sp(start, lim, b, old, rs, ly), ca))
