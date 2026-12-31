import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/columns.bend as C
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/places.bend as Pl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/cells.bend as Ce
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as Rr
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/report_text.bend as Rt
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/idle_pass.bend as Ip
import ../../Machine/proofs/idle_loop.bend as Il
import ../../Machine/proofs/idle_end.bend as Ie
import ../../Machine/proofs/idle_run.bend as Ir
import ../../Machine/proofs/idle_reads.bend as Ird
import ../../Machine/proofs/idle_first.bend as If
import ../../Machine/proofs/idle_start.bend as Is
import ../../Machine/proofs/idle_begin.bend as Ib
import ../../Machine/proofs/epoch.bend as Ep
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_links.bend as Ln
import ./lanes_idle_run.bend as Ru
import ./lanes_idle_board.bend as Rb
import ./lanes_idle_whole.bend as Wh
import ./lanes_idle_apart.bend as Ap

# A lane without work, with what the others keep
# ==============================================
#
# ./lanes_idle_whole.bend for the word jn of control, which is in the slice of another lane, before the counts. All premises are of the memory at the start of the lane.

def Xs() -> Data:
  List<&2, U32>

# Numbers
# -------

# the slices of all lanes have 30 bits
def Fits(+two: Nat) -> Data:
  Sc.Yes(Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))))

def many(+two: Nat) -> Li.Le(64n, Nat.mul(64n, Sl.Slice.size(two))):
  K.le.trans(64n, Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), {==}, K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two))))

def twice.is(+a: Nat) -> {Nat.double(a) == Nat.add(a, a) : Nat}:
  Li.eq([a], [], Li.E.d{Li.E.v{0n}}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Unit{}, {==}, {==})

def twice.more(+a: Nat, +h: Li.Le(64n, a)) -> Li.Le(Nat.add(a, 64n), Nat.double(a)):
  %Equal.sym(Nat, Nat.double(a), Nat.add(a, a), twice.is(a)) : Li.Le(Nat.add(a, 64n), _)
  Li.lin([a], [Li.Hy{1n, Li.Ex.k{64n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{64n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, {==}, (h, {==}))

def twice.fits(+a: Nat, +f: Sc.Yes(Nu.fits(Nm.n30(), a))) -> Sc.Yes(Nu.fits(Nm.n32(), Nat.double(a))):
  Nu.fits.more(Nm.n31(), 1n, Nat.double(a), No.fits.double(a, Nm.n30(), f))

def fits.all(+two: Nat, +f: Fits(two), +j: Nat, +h: Li.Le(j, Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n))) -> Sc.Yes(Nu.fits(Nm.n32(), j)):
  Nu.fits.le(Nm.n32(), j, Nat.double(Nat.mul(64n, Sl.Slice.size(two))), K.le.trans(j, Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), Nat.double(Nat.mul(64n, Sl.Slice.size(two))), h, twice.more(Nat.mul(64n, Sl.Slice.size(two)), many(two))), twice.fits(Nat.mul(64n, Sl.Slice.size(two)), f))

def slice.in(+two: Nat, +l: Nat, +l64: Li.Le(1n+l, 64n)) -> Li.Le(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.size(two)), Nat.mul(64n, Sl.Slice.size(two))):
  %K.add.comm(Sl.Slice.size(two), Nat.mul(l, Sl.Slice.size(two))) : Li.Le(_, Nat.mul(64n, Sl.Slice.size(two)))
  Ap.times(1n+l, 64n, Sl.Slice.size(two), l64)

def slice.fits(+two: Nat, +l: Nat, +f: Fits(two), +l64: Li.Le(1n+l, 64n)) -> Sc.Yes(Nu.fits(Nm.n32(), Nat.add(Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.size(two)))):
  fits.all(two, f, Nat.add(Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.size(two)), K.le.trans(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.size(two)), Nat.mul(64n, Sl.Slice.size(two)), Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), slice.in(two, l, l64), K.le.add(Nat.mul(64n, Sl.Slice.size(two)), 64n)))

# a word behind the machine of the first lane
def root(+two: Nat, +i: Nat) -> {U32.add(Gr.U(Nat.double(Ln.Halves(two))), Gr.U(i)) == Gr.U(Nat.add(Sl.Slice.links(two), i)) : U32}:
  %Ln.halves(two) : {U32.add(Gr.U(Nat.double(Ln.Halves(two))), Gr.U(i)) == Gr.U(Nat.add(_, i)) : U32}
  Equal.sym(U32, Gr.U(Nat.add(Nat.double(Ln.Halves(two)), i)), U32.add(Gr.U(Nat.double(Ln.Halves(two))), Gr.U(i)), Gr.nat(Nat.double(Ln.Halves(two)), i))

def links.in(+two: Nat, +i: Nat, +h: Li.Le(1n+i, 128n)) -> Li.Le(1n+Nat.add(Sl.Slice.links(two), i), Sl.Slice.size(two)):
  Li.lin([Sl.Slice.links(two), i], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{128n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, {==}, (h, {==}))

# the slice of the first lane is before that of the lane l
def before(+two: Nat, +l: Nat, +j: Nat, +l1: Li.Le(1n, l), +h: Li.Le(1n+j, Sl.Slice.size(two))) -> Ap.Out(l, two, j):
  Inl{K.le.trans(1n+j, Sl.Slice.size(two), Nat.mul(l, Sl.Slice.size(two)), h, (%K.add.zero(Sl.Slice.size(two)) : Li.Le(_, Nat.mul(l, Sl.Slice.size(two))); Ap.times(1n, l, Sl.Slice.size(two), l1)))}

# the counts are behind it
def count.out(+two: Nat, +l: Nat, +l64: Li.Le(1n+l, 64n)) -> Ap.Out(l, two, Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l)):
  Inr{K.le.trans(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.size(two)), Nat.mul(64n, Sl.Slice.size(two)), Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l), slice.in(two, l, l64), K.le.add(Nat.mul(64n, Sl.Slice.size(two)), l))}

def swap.back(+s: U32, +q: U32) -> {U32.add(s, U32.sub(q, s)) == q : U32}:
  Equal.trans(U32, U32.add(s, U32.sub(q, s)), U32.add(U32.sub(q, s), s), q, Gr.comm(s, U32.sub(q, s)), Gr.back(q, s))

# where the count of the lane is
def count.is(+two: Nat, +l: Nat) -> {Ie.Count.at(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), Gr.U(two)) == Gr.U(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l)) : U32}:
  +q = U32.add(U32.mul(G.Lanes(), U32.add(256, O.Left(Gr.U(two), 5n))), Gr.U(l))
  Equal.trans(U32, Ie.Count.at(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), Gr.U(two)), q, Gr.U(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l)), swap.back(Gr.U(Nat.mul(l, Sl.Slice.size(two))), q),
    (%Equal.sym(U32, U32.mul(G.Lanes(), U32.add(256, O.Left(Gr.U(two), 5n))), Gr.U(Nat.mul(64n, Sl.Slice.size(two))), Pl.start(64n, two, {==})) : {U32.add(_, Gr.U(l)) == Gr.U(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l)) : U32};
      Equal.sym(U32, Gr.U(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l)), U32.add(Gr.U(Nat.mul(64n, Sl.Slice.size(two))), Gr.U(l)), Gr.nat(Nat.mul(64n, Sl.Slice.size(two)), l))))

# a word of the first lane that goes with the bank
def at.pieces(b: Bool) -> {U32.add(G.At.pieces(), Me.Bit(b)) == Gr.U(Nat.add(52n, A.One(b))) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def at.free.said(b: Bool) -> {U32.add(G.At.free.said(), Me.Bit(b)) == Gr.U(Nat.add(107n, A.One(b))) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def at.epochs(b: Bool) -> {U32.add(G.At.epochs(), Me.Bit(b)) == Gr.U(Nat.add(50n, A.One(b))) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def bank.in(b: Bool, +c: Nat, +h: Li.Le(2n+c, 128n)) -> Li.Le(1n+Nat.add(c, A.One(b)), 128n):
  match b:
    case True{}:
      (%K.add.comm(1n, c) : Li.Le(1n+_, 128n); h)
    case False{}:
      (%Equal.sym(Nat, Nat.add(c, 0n), c, K.add.zero(c)) : Li.Le(1n+_, 128n); K.le.trans(1n+c, 2n+c, 128n, K.le.succ(1n+c, 1n+c, K.le.refl(1n+c)), h))

# What the lane leaves
# --------------------

# e: its epoch. made: as before. y0: its status. bk: its parity. br: its board for the next dispatch
def Left(+b: Bool, +e: U32, +made: U32, +y0: U32, +bk: U32, +br: U32) -> V.Cells():
  [V.Cell{1n, 17, Ar.Num{0}}, V.Cell{1n, 44, Ar.Num{0}}, V.Cell{1n, 45, Ar.Num{0}}, V.Cell{1n, 47, Ar.Num{e}}, V.Cell{1n, 104, Ar.Num{0}}, V.Cell{1n, 86, Ar.Num{made}}, V.Cell{0n, 0, Ar.Num{y0}}, V.Cell{1n, 48, Ar.Num{bk}}, V.Cell{1n, Rt.Board(b), Ar.Num{br}}]

# the run ends, and the word j of control is as before
def Got(+m: Maybe<&2, Me.St>, +ps: V.Cells(), +two: Nat, +l: Nat, +bs: Mm.Buffers, +j: U32) -> Data:
  Sigma<&2, &2, Xs(), ws => Sigma<&2, &2, Mm.Buffers, ds => K.P2({m == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, K.P2(V.All(ps, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds), Ce.Kept(bs, ds, 0, j)))>>

def left.n0(b: Bool, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +en: U32, +jo: U32, +sp: U32, +rd: U32, +q48: U32, +ct: U32, +y0: U32, +w: Rt.Recs, +fl: U32, +ep: U32, +old: U32, +p: U32, +l: Nat, +two: Nat, +o1: U32, +o2: U32, +o3: U32, +o4: U32) -> {V.Find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 17) == Some{Ar.Num{0}} : Maybe<&2, Ar.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def left.n1(b: Bool, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +en: U32, +jo: U32, +sp: U32, +rd: U32, +q48: U32, +ct: U32, +y0: U32, +w: Rt.Recs, +fl: U32, +ep: U32, +old: U32, +p: U32, +l: Nat, +two: Nat, +o1: U32, +o2: U32, +o3: U32, +o4: U32) -> {V.Find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 44) == Some{Ar.Num{0}} : Maybe<&2, Ar.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def left.n2(b: Bool, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +en: U32, +jo: U32, +sp: U32, +rd: U32, +q48: U32, +ct: U32, +y0: U32, +w: Rt.Recs, +fl: U32, +ep: U32, +old: U32, +p: U32, +l: Nat, +two: Nat, +o1: U32, +o2: U32, +o3: U32, +o4: U32) -> {V.Find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 45) == Some{Ar.Num{0}} : Maybe<&2, Ar.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def left.n3(b: Bool, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +en: U32, +jo: U32, +sp: U32, +rd: U32, +q48: U32, +ct: U32, +y0: U32, +w: Rt.Recs, +fl: U32, +ep: U32, +old: U32, +p: U32, +l: Nat, +two: Nat, +o1: U32, +o2: U32, +o3: U32, +o4: U32) -> {V.Find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 47) == Some{Ar.Num{ep}} : Maybe<&2, Ar.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def left.n5(b: Bool, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +en: U32, +jo: U32, +sp: U32, +rd: U32, +q48: U32, +ct: U32, +y0: U32, +w: Rt.Recs, +fl: U32, +ep: U32, +old: U32, +p: U32, +l: Nat, +two: Nat, +o1: U32, +o2: U32, +o3: U32, +o4: U32) -> {V.Find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 86) == Some{Ar.Num{Rt.Rec(w, 11n)}} : Maybe<&2, Ar.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def left.n6(b: Bool, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +en: U32, +jo: U32, +sp: U32, +rd: U32, +q48: U32, +ct: U32, +y0: U32, +w: Rt.Recs, +fl: U32, +ep: U32, +old: U32, +p: U32, +l: Nat, +two: Nat, +o1: U32, +o2: U32, +o3: U32, +o4: U32) -> {V.Find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 0n, 0) == Some{Ar.Num{y0}} : Maybe<&2, Ar.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def left.n7(b: Bool, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +en: U32, +jo: U32, +sp: U32, +rd: U32, +q48: U32, +ct: U32, +y0: U32, +w: Rt.Recs, +fl: U32, +ep: U32, +old: U32, +p: U32, +l: Nat, +two: Nat, +o1: U32, +o2: U32, +o3: U32, +o4: U32) -> {V.Find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 48) == Some{Ar.Num{U32.xor(q48, 1)}} : Maybe<&2, Ar.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def left.n8(b: Bool, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +en: U32, +jo: U32, +sp: U32, +rd: U32, +q48: U32, +ct: U32, +y0: U32, +w: Rt.Recs, +fl: U32, +ep: U32, +old: U32, +p: U32, +l: Nat, +two: Nat, +o1: U32, +o2: U32, +o3: U32, +o4: U32) -> {V.Find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, Rt.Board(b)) == Some{Ar.Num{Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep)}} : Maybe<&2, Ar.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# two looks at one run: at the word j, and at the word that it still has to say
def got(+m: Maybe<&2, Me.St>, +b: Bool, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +en: U32, +jo: U32, +sp: U32, +rd: U32, +q48: U32, +ct: U32, +y0: U32, +w: Rt.Recs, +fl: U32, +ep: U32, +old: U32, +p: U32, +l: Nat, +two: Nat, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +bs: Mm.Buffers, +j: U32, +h: V.Holds(1n, 104, 0, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs), x: Ru.Done(m, Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), bs, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 0, j), y: Ru.Done(m, Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), bs, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, 104))) -> Got(m, Left(b, ep, Rt.Rec(w, 11n), y0, U32.xor(q48, 1), Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep)), two, l, bs, j):
  match x y:
    case Tuple{+ws, Tuple{+ds, Tuple{+run, Tuple{+al, Tuple{_, +kp}}}}} Tuple{+us, Tuple{+es, Tuple{+go, Tuple{_, Tuple{_, Tuple{+k2, _}}}}}}:
      (ws, (ds, (run, ((V.find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 17, Ar.Num{0}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds, al, left.n0(b, v0, v1, v2, v3, v4, en, jo, sp, rd, q48, ct, y0, w, fl, ep, old, p, l, two, o1, o2, o3, o4)), (V.find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 44, Ar.Num{0}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds, al, left.n1(b, v0, v1, v2, v3, v4, en, jo, sp, rd, q48, ct, y0, w, fl, ep, old, p, l, two, o1, o2, o3, o4)), (V.find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 45, Ar.Num{0}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds, al, left.n2(b, v0, v1, v2, v3, v4, en, jo, sp, rd, q48, ct, y0, w, fl, ep, old, p, l, two, o1, o2, o3, o4)), (V.find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 47, Ar.Num{ep}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds, al, left.n3(b, v0, v1, v2, v3, v4, en, jo, sp, rd, q48, ct, y0, w, fl, ep, old, p, l, two, o1, o2, o3, o4)), (((%Ie.same.buffers(ws, us, ds, es, m, run, go) : {Me.Read(_, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, 104)) == Some{0} : Maybe<&2, U32>}; Equal.trans(Maybe<&2, U32>, Me.Read(es, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, 104)), Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, 104)), Some{0}, k2, K.p2.fst({Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, 104)) == Some{0} : Maybe<&2, U32>}, {Ar.Has(Ln.Areas(Ln.Halves(two)), 1n, 104) == True{} : Bool}, h))), {==}), (V.find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 86, Ar.Num{Rt.Rec(w, 11n)}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds, al, left.n5(b, v0, v1, v2, v3, v4, en, jo, sp, rd, q48, ct, y0, w, fl, ep, old, p, l, two, o1, o2, o3, o4)), (V.find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 0n, 0, Ar.Num{y0}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds, al, left.n6(b, v0, v1, v2, v3, v4, en, jo, sp, rd, q48, ct, y0, w, fl, ep, old, p, l, two, o1, o2, o3, o4)), (V.find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 48, Ar.Num{U32.xor(q48, 1)}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds, al, left.n7(b, v0, v1, v2, v3, v4, en, jo, sp, rd, q48, ct, y0, w, fl, ep, old, p, l, two, o1, o2, o3, o4)), (V.find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, Rt.Board(b), Ar.Num{Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep)}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds, al, left.n8(b, v0, v1, v2, v3, v4, en, jo, sp, rd, q48, ct, y0, w, fl, ep, old, p, l, two, o1, o2, o3, o4)), Unit{}))))))))), kp))))
