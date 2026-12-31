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
import ../../Machine/proofs/park_pass.bend as Pp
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
  Inr{Inl{K.le.trans(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.size(two)), Nat.mul(64n, Sl.Slice.size(two)), Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l), slice.in(two, l, l64), K.le.add(Nat.mul(64n, Sl.Slice.size(two)), l))}}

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

# e: its epoch. made: as before. y0: its status. bk: its parity. br: its board for the next dispatch. ob: the one that it had. fg: whether its piece is full
def Left(+b: Bool, +e: U32, +made: U32, +y0: U32, +bk: U32, +br: U32, +ob: U32, +fg: U32) -> V.Cells():
  [V.Cell{1n, 17, Ar.Num{0}}, V.Cell{1n, 44, Ar.Num{0}}, V.Cell{1n, 45, Ar.Num{0}}, V.Cell{1n, 47, Ar.Num{e}}, V.Cell{1n, 104, Ar.Num{0}}, V.Cell{1n, 86, Ar.Num{made}}, V.Cell{0n, 0, Ar.Num{y0}}, V.Cell{1n, 48, Ar.Num{bk}}, V.Cell{1n, Rt.Board(b), Ar.Num{br}}, V.Cell{1n, Rt.Board(Bool.not(b)), Ar.Num{ob}}, V.Cell{1n, 87, Ar.Num{fg}}]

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

def left.n10(b: Bool, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +en: U32, +jo: U32, +sp: U32, +rd: U32, +q48: U32, +ct: U32, +y0: U32, +w: Rt.Recs, +fl: U32, +ep: U32, +old: U32, +p: U32, +l: Nat, +two: Nat, +o1: U32, +o2: U32, +o3: U32, +o4: U32) -> {V.Find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 87) == Some{Ar.Num{fl}} : Maybe<&2, Ar.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# three looks at one run: at the word j, at the word that it still has to say, and at the board that it had
def has.own(b: Bool, +two: Nat) -> {Ar.Has(Ln.Areas(Ln.Halves(two)), 1n, Rt.Board(Bool.not(b))) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def got(+m: Maybe<&2, Me.St>, +b: Bool, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +en: U32, +jo: U32, +sp: U32, +rd: U32, +q48: U32, +ct: U32, +y0: U32, +w: Rt.Recs, +fl: U32, +ep: U32, +old: U32, +p: U32, +l: Nat, +two: Nat, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +ob: U32, +bs: Mm.Buffers, +j: U32, +h: V.Holds(1n, 104, 0, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs), +hb: V.Holds(1n, Rt.Board(Bool.not(b)), ob, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs), x: Ru.Done(m, Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), bs, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 0, j), y: Ru.Done(m, Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), bs, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, 104)), z: Ru.Done(m, Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), bs, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, Rt.Board(Bool.not(b))))) -> Got(m, Left(b, ep, Rt.Rec(w, 11n), y0, U32.xor(q48, 1), Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), ob, fl), two, l, bs, j):
  match x y z:
    case Tuple{+ws, Tuple{+ds, Tuple{+run, Tuple{+al, Tuple{_, +kp}}}}} Tuple{+us, Tuple{+es, Tuple{+go, Tuple{_, Tuple{_, Tuple{+k2, _}}}}}} Tuple{+u3, Tuple{+e3, Tuple{+g3, Tuple{_, Tuple{_, Tuple{+k3, _}}}}}}:
      (ws, (ds, (run, ((V.find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 17, Ar.Num{0}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds, al, left.n0(b, v0, v1, v2, v3, v4, en, jo, sp, rd, q48, ct, y0, w, fl, ep, old, p, l, two, o1, o2, o3, o4)), (V.find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 44, Ar.Num{0}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds, al, left.n1(b, v0, v1, v2, v3, v4, en, jo, sp, rd, q48, ct, y0, w, fl, ep, old, p, l, two, o1, o2, o3, o4)), (V.find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 45, Ar.Num{0}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds, al, left.n2(b, v0, v1, v2, v3, v4, en, jo, sp, rd, q48, ct, y0, w, fl, ep, old, p, l, two, o1, o2, o3, o4)), (V.find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 47, Ar.Num{ep}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds, al, left.n3(b, v0, v1, v2, v3, v4, en, jo, sp, rd, q48, ct, y0, w, fl, ep, old, p, l, two, o1, o2, o3, o4)), (((%Ie.same.buffers(ws, us, ds, es, m, run, go) : {Me.Read(_, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, 104)) == Some{0} : Maybe<&2, U32>}; Equal.trans(Maybe<&2, U32>, Me.Read(es, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, 104)), Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, 104)), Some{0}, k2, K.p2.fst({Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, 104)) == Some{0} : Maybe<&2, U32>}, {Ar.Has(Ln.Areas(Ln.Halves(two)), 1n, 104) == True{} : Bool}, h))), {==}), (V.find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 86, Ar.Num{Rt.Rec(w, 11n)}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds, al, left.n5(b, v0, v1, v2, v3, v4, en, jo, sp, rd, q48, ct, y0, w, fl, ep, old, p, l, two, o1, o2, o3, o4)), (V.find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 0n, 0, Ar.Num{y0}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds, al, left.n6(b, v0, v1, v2, v3, v4, en, jo, sp, rd, q48, ct, y0, w, fl, ep, old, p, l, two, o1, o2, o3, o4)), (V.find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 48, Ar.Num{U32.xor(q48, 1)}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds, al, left.n7(b, v0, v1, v2, v3, v4, en, jo, sp, rd, q48, ct, y0, w, fl, ep, old, p, l, two, o1, o2, o3, o4)), (V.find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, Rt.Board(b), Ar.Num{Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep)}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds, al, left.n8(b, v0, v1, v2, v3, v4, en, jo, sp, rd, q48, ct, y0, w, fl, ep, old, p, l, two, o1, o2, o3, o4)), (((%Ie.same.buffers(ws, u3, ds, e3, m, run, g3) : {Me.Read(_, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, Rt.Board(Bool.not(b)))) == Some{ob} : Maybe<&2, U32>}; Equal.trans(Maybe<&2, U32>, Me.Read(e3, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, Rt.Board(Bool.not(b)))), Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, Rt.Board(Bool.not(b)))), Some{ob}, k3, K.p2.fst({Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, Rt.Board(Bool.not(b)))) == Some{ob} : Maybe<&2, U32>}, {Ar.Has(Ln.Areas(Ln.Halves(two)), 1n, Rt.Board(Bool.not(b))) == True{} : Bool}, hb))), has.own(b, two)), (V.find(Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), 1n, 87, Ar.Num{fl}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds, al, left.n10(b, v0, v1, v2, v3, v4, en, jo, sp, rd, q48, ct, y0, w, fl, ep, old, p, l, two, o1, o2, o3, o4)), Unit{}))))))))))), kp))))

# The premises that say where a word is
# -------------------------------------

def ins(b: Bool, +two: Nat, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Rt.Recs, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32) -> L.Yes(Ap.Ins(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, 0, fl, ep, old, o0, o1, o2, o3, o4), Ln.Areas(Ln.Halves(two)))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def echo.free(b: Bool, +two: Nat, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Rt.Recs, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32) -> L.Yes(Ie.Free(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, 0, fl, ep, old, o0, o1, o2, o3, o4), 1n, 104, Ln.Areas(Ln.Halves(two)))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def own.free(b: Bool, +two: Nat, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Rt.Recs, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32) -> L.Yes(Ie.Free(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, 0, fl, ep, old, o0, o1, o2, o3, o4), 1n, Rt.Board(Bool.not(b)), Ln.Areas(Ln.Halves(two)))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def count.max(+a: Nat, +l: Nat, +l64: Li.Le(1n+l, 64n)) -> Li.Le(Nat.add(a, l), Nat.add(a, 64n)):
  Li.lin([a, l], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{64n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{64n}}, {==}, (l64, {==}))

# the word j is before the counts
def not.count(+two: Nat, +l: Nat, +j: Nat, +f: Fits(two), +l64: Li.Le(1n+l, 64n), +h: Li.Le(1n+j, Nat.mul(64n, Sl.Slice.size(two)))) -> {Wr.Apart(0, Ie.Count.at(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), Gr.U(two)), 0, Gr.U(j)) == True{} : Bool}:
  +a = Nat.mul(64n, Sl.Slice.size(two))
  +c = Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l)
  %Equal.sym(U32, Ie.Count.at(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), Gr.U(two)), Gr.U(c), count.is(two, l)) : {Wr.Apart(0, _, 0, Gr.U(j)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Gr.U(j), Gr.U(c)), False{}, Pp.other.word(j, c, fits.all(two, f, j, K.le.trans(j, a, Nat.add(a, 64n), K.le.trans(j, 1n+j, a, K.le.succ(j, j, K.le.refl(j)), h), K.le.add(a, 64n))), fits.all(two, f, c, count.max(a, l, l64)), Ap.less.ne(Nat.is_eq(j, c), j, c, {==}, K.le.trans(1n+j, a, c, h, K.le.add(a, l))))) :
    {Bool.not(U32.is_eq(0, 0)) || Bool.not(_) == True{} : Bool}
  {==}

def miss.far(+two: Nat, +l: Nat, +b: Bool, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Rt.Recs, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +f30: Fits(two), +l1: Li.Le(1n, l), +l64: Li.Le(1n+l, 64n), +j: Nat, +o: Ap.Out(l, two, j), +hj: Li.Le(1n+j, Nat.mul(64n, Sl.Slice.size(two)))) -> Rr.Miss(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, 0, fl, ep, old, o0, o1, o2, o3, o4), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 0, Gr.U(j)):
  +a = Nat.mul(64n, Sl.Slice.size(two))
  Ap.misses(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, 0, fl, ep, old, o0, o1, o2, o3, o4), l, two, j, slice.fits(two, l, f30, l64), fits.all(two, f30, j, K.le.trans(j, a, Nat.add(a, 64n), K.le.trans(j, 1n+j, a, K.le.succ(j, j, K.le.refl(j)), hj), K.le.add(a, 64n))), o, ins(b, two, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, fl, ep, old, o0, o1, o2, o3, o4))

def miss.count(+two: Nat, +l: Nat, +b: Bool, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Rt.Recs, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +f30: Fits(two), +l1: Li.Le(1n, l), +l64: Li.Le(1n+l, 64n)) -> Rr.Miss(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, 0, fl, ep, old, o0, o1, o2, o3, o4), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 0, Ie.Count.at(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), Gr.U(two))):
  %Equal.sym(U32, Ie.Count.at(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), Gr.U(two)), Gr.U(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l)), count.is(two, l)) : Rr.Miss(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, 0, fl, ep, old, o0, o1, o2, o3, o4), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 0, _)
  Ap.misses(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, 0, fl, ep, old, o0, o1, o2, o3, o4), l, two, Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l), slice.fits(two, l, f30, l64), fits.all(two, f30, Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l), count.max(Nat.mul(64n, Sl.Slice.size(two)), l, l64)), count.out(two, l, l64), ins(b, two, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, fl, ep, old, o0, o1, o2, o3, o4))

def slice.most(+two: Nat) -> Li.Le(Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two))):
  K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two)))

# the word of the first lane that goes with the bank
def told.at(+two: Nat, +b: Bool, +c: Nat, +x: U32, +e: {x == Gr.U(Nat.add(c, A.One(b))) : U32}) -> {U32.add(Gr.U(Nat.double(Ln.Halves(two))), x) == Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(c, A.One(b)))) : U32}:
  %Equal.sym(U32, x, Gr.U(Nat.add(c, A.One(b))), e) : {U32.add(Gr.U(Nat.double(Ln.Halves(two))), _) == Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(c, A.One(b)))) : U32}
  root(two, Nat.add(c, A.One(b)))

def miss.piece(+two: Nat, +l: Nat, +b: Bool, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Rt.Recs, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +f30: Fits(two), +l1: Li.Le(1n, l), +l64: Li.Le(1n+l, 64n)) -> Rr.Miss(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, 0, fl, ep, old, o0, o1, o2, o3, o4), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 0, Ie.Piece.at(Ln.Halves(two), b)):
  +i = Nat.add(Sl.Slice.links(two), Nat.add(52n, A.One(b)))
  +h = links.in(two, Nat.add(52n, A.One(b)), bank.in(b, 52n, {==}))
  %Equal.sym(U32, Ie.Piece.at(Ln.Halves(two), b), Gr.U(i), told.at(two, b, 52n, U32.add(G.At.pieces(), Me.Bit(b)), at.pieces(b))) : Rr.Miss(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, 0, fl, ep, old, o0, o1, o2, o3, o4), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 0, _)
  miss.far(two, l, b, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, fl, ep, old, o0, o1, o2, o3, o4, f30, l1, l64, i, before(two, l, i, l1, h), K.le.trans(1n+i, Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), h, slice.most(two)))

def more.in(+m: Nat, +i: Nat, +z: Nat, +h: Li.Le(1n+i, z)) -> Li.Le(1n+Nat.add(m, i), Nat.add(m, z)):
  Li.lin([m, i, z], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, {==}, (h, {==}))

def not.link(+two: Nat, +l: Nat, +i: Nat, +hi: Li.Le(1n+i, 128n), +f30: Fits(two), +l1: Li.Le(1n, l), +l64: Li.Le(1n+l, 64n)) -> {Wr.Apart(0, Ie.Count.at(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), Gr.U(two)), 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, Gr.U(i))) == True{} : Bool}:
  %Equal.sym(U32, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, Gr.U(i)), Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))), Ln.place(two, l, Ln.Halves(two), i, Ln.halves(two))) : {Wr.Apart(0, Ie.Count.at(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), Gr.U(two)), 0, _) == True{} : Bool}
  not.count(two, l, Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i)), f30, l64, K.le.trans(1n+Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i)), Nat.add(Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.size(two)), Nat.mul(64n, Sl.Slice.size(two)), more.in(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i), Sl.Slice.size(two), links.in(two, i, hi)), slice.in(two, l, l64)))

def not.own(b: Bool, +two: Nat, +l: Nat, +f30: Fits(two), +l1: Li.Le(1n, l), +l64: Li.Le(1n+l, 64n)) -> {Wr.Apart(0, Ie.Count.at(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), Gr.U(two)), 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, Rt.Board(Bool.not(b)))) == True{} : Bool}:
  match b:
    case True{}:
      not.link(two, l, 114n, {==}, f30, l1, l64)
    case False{}:
      not.link(two, l, 109n, {==}, f30, l1, l64)

# IN THE SAME EPOCH
def same.at(+k0: Nat, +u: Nat, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +wn: Nat, +tn: U32, +pb: U32, +ck: U32, +e: U32, +p: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q20: U32, +q21: U32, +q22: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +b: Bool, +r0: U32, +r1: U32, +r2: U32, +r3: U32, +r4: U32, +r5: U32, +r6: U32, +r7: U32, +r8: U32, +r9: U32, +r10: U32, +r11: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +sa: U32, +p0: U32, +p1: U32, +p2: U32, +p3: U32, +p4: U32, +p5: U32, +p6: U32, +p7: U32, +fu: U32, +fo: U32, +co: U32, +gd: U32, +md: U32, +pk: U32, +cl: U32, +br: U32, +f: U32, +jn: Nat, +hm: {U32.is_ne(Gr.U(l), 0) == True{} : Bool}, +es: {Gr.U(Nat.mul(l, Sl.Slice.size(two))) == U32.mul(Gr.U(l), U32.add(256, O.Left(Gr.U(two), 5n))) : U32}, +g4: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +hck: {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Y.Halves(two))), U32.add(G.At.away(), Me.Ones(U32.sub(pb, 1))))) == Some{ck} : Maybe<&2, U32>}, +hx: {U32.xor(q48, ck) == Me.Bit(b) : U32}, +he: {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Y.Halves(two))), U32.add(G.At.epochs(), Me.Bit(b)))) == Some{e} : Maybe<&2, U32>}, +hp: {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Y.Halves(two))), U32.add(G.At.pieces(), Me.Bit(b)))) == Some{p} : Maybe<&2, U32>}, +fi: Ar.Areas.fine(Y.Areas(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Is.Facts(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), tn, pb, Gr.U(wn)), Y.Areas(two)), vs), +al: V.All(Is.Slice(a0, a1, a2, a3, a4, 0, q20, q21, q22, 0, q103, q48, ct, y0, b, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, 0, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, 0, gd, md, pk, cl, br), Y.Areas(two), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs), +hy: {U32.is_eq(y0, 6) == False{} : Bool}, +hd: {U32.is_lt(Gr.U(l), Gr.U(wn)) == True{} : Bool}, +hf: {Me.Read(bs, 0, Dt.Said(Ln.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}, +sz: Wr.In(bs, 0, Gr.U(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l))), +w64: A.Yes(Nat.is_le(wn, 64n)), +u64: A.Yes(Nat.is_le(u, 64n)), +hu: Bt.Slot.is(bs, two, 0n, Nat.add(82n, A.One(b)), Gr.U(u)), +ln: {List.length(&2, U32, xs) == Nat.min(u, wn) : Nat}, +l64: A.Yes(Nat.is_lt(l, 64n)), +len: A.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)), +ca: If.Calm(xs), +sh: Bt.Shown(xs, 0n, bs, two, b, ep), +sl: Se.Small(l), +ee: {e == ep : U32}, +f30: Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +o: Ap.Out(l, two, jn), +hj: Li.Le(1n+jn, Nat.mul(64n, Sl.Slice.size(two)))) -> Got(Wh.Whole(9n+k0, Gr.U(l), vs, bs), Left(b, ep, Rt.Rec(Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, 11n), y0, U32.xor(q48, 1), Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), br, fl), two, l, bs, Gr.U(jn)):
  got(Wh.Whole(9n+k0, Gr.U(l), vs, bs), b, a0, Me.Pick(a1, a1, 64), Me.Pick(a1, a2, U32.add(64, O.Right(Gr.U(two), 1n))), a3, Me.Pick(a1, a4, 4294967295), q20, q21, q22, q103, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, fl, ep, old, p, l, two, o1, o2, o3, o4, br, bs, Gr.U(jn), V.find(Is.Slice(a0, a1, a2, a3, a4, 0, q20, q21, q22, 0, q103, q48, ct, y0, b, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, 0, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, 0, gd, md, pk, cl, br), 1n, 104, Ar.Num{0}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs, al, Is.at.ec(b, a0, a1, a2, a3, a4, 0, q20, q21, q22, 0, q103, q48, ct, y0, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, 0, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, 0, gd, md, pk, cl, br)), V.find(Is.Slice(a0, a1, a2, a3, a4, 0, q20, q21, q22, 0, q103, q48, ct, y0, b, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, 0, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, 0, gd, md, pk, cl, br), 1n, Rt.Board(Bool.not(b)), Ar.Num{br}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs, al, Is.at.br(b, a0, a1, a2, a3, a4, 0, q20, q21, q22, 0, q103, q48, ct, y0, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, 0, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, 0, gd, md, pk, cl, br)),
    Wh.same(k0, u, xs, vs, bs, two, l, wn, tn, pb, ck, e, p, a0, a1, a2, a3, a4, q20, q21, q22, q103, q48, ct, y0, b, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, gd, md, pk, cl, br, f, 0, Gr.U(jn), hm, es, g4, hck, hx, he, hp, fi, r, ha, al, hy, hd, hf, (%Equal.sym(U32, Ie.Count.at(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), Gr.U(two)), Gr.U(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l)), count.is(two, l)) : Wr.In(bs, 0, _); sz), miss.count(two, l, b, a0, a1, a2, a3, a4, 0, q20, q21, q22, 0, q103, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, fl, ep, old, o0, o1, o2, o3, o4, f30, l1, lt), miss.far(two, l, b, a0, a1, a2, a3, a4, 0, q20, q21, q22, 0, q103, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, fl, ep, old, o0, o1, o2, o3, o4, f30, l1, lt, jn, o, hj), not.count(two, l, jn, f30, lt, hj), miss.piece(two, l, b, a0, a1, a2, a3, a4, 0, q20, q21, q22, 0, q103, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, fl, ep, old, o0, o1, o2, o3, o4, f30, l1, lt), w64, u64, hu, ln, l64, len, ca, sh, sl, ee),
    Wh.same(k0, u, xs, vs, bs, two, l, wn, tn, pb, ck, e, p, a0, a1, a2, a3, a4, q20, q21, q22, q103, q48, ct, y0, b, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, gd, md, pk, cl, br, f, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, 104), hm, es, g4, hck, hx, he, hp, fi, r, ha, al, hy, hd, hf, (%Equal.sym(U32, Ie.Count.at(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), Gr.U(two)), Gr.U(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l)), count.is(two, l)) : Wr.In(bs, 0, _); sz), miss.count(two, l, b, a0, a1, a2, a3, a4, 0, q20, q21, q22, 0, q103, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, fl, ep, old, o0, o1, o2, o3, o4, f30, l1, lt), Ie.misses(Ie.Words(a0, a1, a2, a3, a4, 0, q20, q21, q22, 0, q103, q48, ct, y0, b, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, 0, fl, ep, old, o0, o1, o2, o3, o4), 1n, 104, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), fi, {==}, echo.free(b, two, a0, a1, a2, a3, a4, 0, q20, q21, q22, 0, q103, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, fl, ep, old, o0, o1, o2, o3, o4)), not.link(two, l, 104n, {==}, f30, l1, lt), miss.piece(two, l, b, a0, a1, a2, a3, a4, 0, q20, q21, q22, 0, q103, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, fl, ep, old, o0, o1, o2, o3, o4, f30, l1, lt), w64, u64, hu, ln, l64, len, ca, sh, sl, ee),
    Wh.same(k0, u, xs, vs, bs, two, l, wn, tn, pb, ck, e, p, a0, a1, a2, a3, a4, q20, q21, q22, q103, q48, ct, y0, b, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, gd, md, pk, cl, br, f, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, Rt.Board(Bool.not(b))), hm, es, g4, hck, hx, he, hp, fi, r, ha, al, hy, hd, hf, (%Equal.sym(U32, Ie.Count.at(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), Gr.U(two)), Gr.U(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l)), count.is(two, l)) : Wr.In(bs, 0, _); sz), miss.count(two, l, b, a0, a1, a2, a3, a4, 0, q20, q21, q22, 0, q103, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, fl, ep, old, o0, o1, o2, o3, o4, f30, l1, lt), Ie.misses(Ie.Words(a0, a1, a2, a3, a4, 0, q20, q21, q22, 0, q103, q48, ct, y0, b, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, 0, fl, ep, old, o0, o1, o2, o3, o4), 1n, Rt.Board(Bool.not(b)), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), fi, has.own(b, two), own.free(b, two, a0, a1, a2, a3, a4, 0, q20, q21, q22, 0, q103, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, fl, ep, old, o0, o1, o2, o3, o4)), not.own(b, two, l, f30, l1, lt), miss.piece(two, l, b, a0, a1, a2, a3, a4, 0, q20, q21, q22, 0, q103, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, fl, ep, old, o0, o1, o2, o3, o4, f30, l1, lt), w64, u64, hu, ln, l64, len, ca, sh, sl, ee))

# IN A NEW EPOCH
def new.at(+k0: Nat, +u: Nat, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +wn: Nat, +tn: U32, +pb: U32, +ck: U32, +e: U32, +p: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +b: Bool, +r0: U32, +r1: U32, +r2: U32, +r3: U32, +r4: U32, +r5: U32, +r6: U32, +r7: U32, +r8: U32, +r9: U32, +r10: U32, +r11: U32, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +sa: U32, +p0: U32, +p1: U32, +p2: U32, +p3: U32, +p4: U32, +p5: U32, +p6: U32, +p7: U32, +fu: U32, +fo: U32, +co: U32, +ec: U32, +gd: U32, +md: U32, +pk: U32, +cl: U32, +br: U32, +f: U32, +cs: Mm.Buffers, +jn: Nat, +hm: {U32.is_ne(Gr.U(l), 0) == True{} : Bool}, +es: {Gr.U(Nat.mul(l, Sl.Slice.size(two))) == U32.mul(Gr.U(l), U32.add(256, O.Left(Gr.U(two), 5n))) : U32}, +g4: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +hck: {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Y.Halves(two))), U32.add(G.At.away(), Me.Ones(U32.sub(pb, 1))))) == Some{ck} : Maybe<&2, U32>}, +hx: {U32.xor(q48, ck) == Me.Bit(b) : U32}, +he: {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Y.Halves(two))), U32.add(G.At.epochs(), Me.Bit(b)))) == Some{e} : Maybe<&2, U32>}, +hp: {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Y.Halves(two))), U32.add(G.At.pieces(), Me.Bit(b)))) == Some{p} : Maybe<&2, U32>}, +fi: Ar.Areas.fine(Y.Areas(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Is.Facts(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), tn, pb, Gr.U(wn)), Y.Areas(two)), vs), +al: V.All(Is.Slice(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, wk, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, ec, gd, md, pk, cl, br), Y.Areas(two), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs), +hy: {U32.is_eq(y0, 6) == False{} : Bool}, +hd: {U32.is_lt(Gr.U(l), Gr.U(wn)) == True{} : Bool}, +hf: {Me.Read(cs, 0, Dt.Said(Ln.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}, +sz: Wr.In(cs, 0, Gr.U(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l))), +w64: A.Yes(Nat.is_le(wn, 64n)), +u64: A.Yes(Nat.is_le(u, 64n)), +hu: Bt.Slot.is(cs, two, 0n, Nat.add(82n, A.One(b)), Gr.U(u)), +ln: {List.length(&2, U32, xs) == Nat.min(u, wn) : Nat}, +l64: A.Yes(Nat.is_lt(l, 64n)), +len: A.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)), +ca: If.Calm(xs), +sh: Bt.Shown(xs, 0n, cs, two, b, e), +sl: Se.Small(l), +ne: {U32.is_ne(e, ep) == True{} : Bool}, +run: {Rr.Run(Ep.Forgets(), Gr.U(l), Con{V.Fact{G.T(), Ar.Num{e}}, Con{V.Fact{G.Bank(), Ar.Num{Me.Bit(b)}}, Y.Resumed(two, Gr.U(l), tn, a0, a1, a2, a3, a4, q20, q21, q22, q103, q44, q45, q48, gd, md, pk, cl)}}, vs, bs, Ln.Areas(Ln.Halves(two))) == Some{Me.St{L.Puts(V.Un(Con{V.Fact{G.Ready(), Ar.Num{0}}, Con{V.Fact{G.Join(), Ar.Num{0}}, Con{V.Fact{G.Late.var(), Ar.Num{0}}, Con{V.Fact{G.Spec(), Ar.Num{0}}, Con{V.Fact{G.Aged(), Ar.Num{0}}, Con{V.Fact{G.Ripe(), Ar.Num{0}}, Con{V.Fact{G.Fc(), Ar.Num{0}}, Con{V.Fact{G.Ent(), Ar.Num{0}}, Con{V.Fact{G.T(), Ar.Num{e}}, Con{V.Fact{G.Bank(), Ar.Num{Me.Bit(b)}}, Y.Resumed(two, Gr.U(l), tn, a0, a1, a2, a3, a4, q20, q21, q22, q103, q44, q45, q48, gd, md, pk, cl)}}}}}}}}}}, Ln.Areas(Ln.Halves(two))), vs), cs}} : Maybe<&2, Me.St>}, +su: Rr.Sure(Con{V.Fact{G.Ready(), Ar.Num{0}}, Con{V.Fact{G.Join(), Ar.Num{0}}, Con{V.Fact{G.Late.var(), Ar.Num{0}}, Con{V.Fact{G.Spec(), Ar.Num{0}}, Con{V.Fact{G.Aged(), Ar.Num{0}}, Con{V.Fact{G.Ripe(), Ar.Num{0}}, Con{V.Fact{G.Fc(), Ar.Num{0}}, Con{V.Fact{G.Ent(), Ar.Num{0}}, Con{V.Fact{G.T(), Ar.Num{e}}, Con{V.Fact{G.Bank(), Ar.Num{Me.Bit(b)}}, Y.Resumed(two, Gr.U(l), tn, a0, a1, a2, a3, a4, q20, q21, q22, q103, q44, q45, q48, gd, md, pk, cl)}}}}}}}}}}, vs, Is.Facts(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), tn, pb, Gr.U(wn)), Is.Slice(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11}, 0, 0, e, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, 0, 0, 0, 0, gd, md, pk, cl, br), cs, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two)))), +hq: {Me.Read(cs, 0, U32.add(Gr.U(Nat.double(Y.Halves(two))), U32.add(G.At.pieces(), Me.Bit(b)))) == Some{p} : Maybe<&2, U32>}, +al1: V.All(Is.Slice(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11}, 0, 0, e, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, 0, 0, 0, 0, gd, md, pk, cl, br), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), cs), +f30: Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +o: Ap.Out(l, two, jn), +hj: Li.Le(1n+jn, Nat.mul(64n, Sl.Slice.size(two)))) -> Got(Wh.Whole(9n+k0, Gr.U(l), vs, bs), Left(b, e, Rt.Rec(Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11}, 11n), y0, U32.xor(q48, 1), Rt.Said(Rt.Free(Gr.U(l), 0, 0, 0, p), 0, Rt.Full(Gr.U(l), 0), Rt.Pages(Gr.U(l), Rt.Rec(Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11}, 11n), e, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), e), br, 0), two, l, cs, Gr.U(jn)):
  got(Wh.Whole(9n+k0, Gr.U(l), vs, bs), b, a0, Me.Pick(a1, a1, 64), Me.Pick(a1, a2, U32.add(64, O.Right(Gr.U(two), 1n))), a3, Me.Pick(a1, a4, 4294967295), 0, 0, 0, 0, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11}, 0, e, old, p, l, two, o1, o2, o3, o4, br, cs, Gr.U(jn), V.find(Is.Slice(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11}, 0, 0, e, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, 0, 0, 0, 0, gd, md, pk, cl, br), 1n, 104, Ar.Num{0}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), cs, al1, Is.at.ec(b, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11, 0, 0, e, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, 0, 0, 0, 0, gd, md, pk, cl, br)), V.find(Is.Slice(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11}, 0, 0, e, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, 0, 0, 0, 0, gd, md, pk, cl, br), 1n, Rt.Board(Bool.not(b)), Ar.Num{br}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), cs, al1, Is.at.br(b, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11, 0, 0, e, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, 0, 0, 0, 0, gd, md, pk, cl, br)),
    Wh.new(k0, u, xs, vs, bs, two, l, wn, tn, pb, ck, e, p, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, wk, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, ec, gd, md, pk, cl, br, f, 0, Gr.U(jn), cs, hm, es, g4, hck, hx, he, hp, fi, r, ha, al, hy, hd, hf, (%Equal.sym(U32, Ie.Count.at(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), Gr.U(two)), Gr.U(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l)), count.is(two, l)) : Wr.In(cs, 0, _); sz), miss.count(two, l, b, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11}, 0, e, old, o0, o1, o2, o3, o4, f30, l1, lt), miss.far(two, l, b, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11}, 0, e, old, o0, o1, o2, o3, o4, f30, l1, lt, jn, o, hj), not.count(two, l, jn, f30, lt, hj), miss.piece(two, l, b, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11}, 0, e, old, o0, o1, o2, o3, o4, f30, l1, lt), w64, u64, hu, ln, l64, len, ca, sh, sl, ne, run, su, hq, al1),
    Wh.new(k0, u, xs, vs, bs, two, l, wn, tn, pb, ck, e, p, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, wk, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, ec, gd, md, pk, cl, br, f, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, 104), cs, hm, es, g4, hck, hx, he, hp, fi, r, ha, al, hy, hd, hf, (%Equal.sym(U32, Ie.Count.at(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), Gr.U(two)), Gr.U(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l)), count.is(two, l)) : Wr.In(cs, 0, _); sz), miss.count(two, l, b, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11}, 0, e, old, o0, o1, o2, o3, o4, f30, l1, lt), Ie.misses(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11}, 0, 0, e, old, o0, o1, o2, o3, o4), 1n, 104, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), fi, {==}, echo.free(b, two, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11}, 0, e, old, o0, o1, o2, o3, o4)), not.link(two, l, 104n, {==}, f30, l1, lt), miss.piece(two, l, b, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11}, 0, e, old, o0, o1, o2, o3, o4, f30, l1, lt), w64, u64, hu, ln, l64, len, ca, sh, sl, ne, run, su, hq, al1),
    Wh.new(k0, u, xs, vs, bs, two, l, wn, tn, pb, ck, e, p, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, wk, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, ec, gd, md, pk, cl, br, f, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, Rt.Board(Bool.not(b))), cs, hm, es, g4, hck, hx, he, hp, fi, r, ha, al, hy, hd, hf, (%Equal.sym(U32, Ie.Count.at(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), Gr.U(two)), Gr.U(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l)), count.is(two, l)) : Wr.In(cs, 0, _); sz), miss.count(two, l, b, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11}, 0, e, old, o0, o1, o2, o3, o4, f30, l1, lt), Ie.misses(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11}, 0, 0, e, old, o0, o1, o2, o3, o4), 1n, Rt.Board(Bool.not(b)), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), fi, has.own(b, two), own.free(b, two, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11}, 0, e, old, o0, o1, o2, o3, o4)), not.own(b, two, l, f30, l1, lt), miss.piece(two, l, b, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, 0, r9, 0, r11}, 0, e, old, o0, o1, o2, o3, o4, f30, l1, lt), w64, u64, hu, ln, l64, len, ca, sh, sl, ne, run, su, hq, al1))
