# The place of the first lane goes to its parked place: Park, and then the passes
# ==============================================================================
#
# LEMMA away: Park of ../group.bend runs, and then passes until the frames have gone, whatever the other lanes write in between. The parked place then holds the frames, the entries, their frames and the registers (Place);
# the lane has no work, says where the place is, and waits for the record w (Gone).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/order.bend as Or
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./floats/numbers.bend as Fn
import ./floats/mul.bend as Fm
import ./operand.bend as O
import ./words.bend as Wo
import ./writes.bend as W
import ./stores.bend as St
import ./lets.bend as Le
import ./passes_step.bend as Ps
import ./passes_count.bend as Pc
import ./park_words.bend as Pw
import ./park_pass.bend as Pp
import ./passes_code.bend as P
import ./park_kept.bend as Pt
import ./park_turn.bend as Tu
import ./park_twin.bend as Tw
import ./park_rows.bend as Pr
import ./park_regs.bend as Re
import ./park_out.bend as Po
import ./park_whole.bend as Pk
import ./park_back.bend as Bk
import ./park_round.bend as Ro
import ./sure.bend as Su
import ./park_show.bend as Sw
import ./park_among.bend as Am

def Vals() -> Data:
  List<&2, U32>

def MU() -> Data:
  Maybe<&2, U32>

# What the parked place holds
# ---------------------------

# u: the buffers with the frames, the entries and their frames where the lane had them. d: the buffers with the parked place at a. r: where the frames of the entries are. xs: the eight registers
def Place(+two: Nat, +a: Nat, +r: Nat, +xs: Le.Sets(), +u: Mm.Buffers, +d: Mm.Buffers) -> Data:
  K.P2(K.P2(Am.Both(Ps.Two(two), d, 1, Pw.Note0(a), u, 0, Pw.Frame0(two)), Am.Both(16n, d, 1, Pr.Note1(two, a), u, 0, Pr.Ent0(two))),
    K.P2(Am.Both(16n, d, 1, Nat.add(Pr.Note1(two, a), 16n), u, 1, r), Re.Says(xs, two, a, 32n, d)))

# the parked place is the same
def Same(+two: Nat, +a: Nat, +v: Mm.Buffers, +d: Mm.Buffers) -> Data:
  Am.Both(Am.Long(two), d, 1, Pw.Note0(a), v, 1, Pw.Note0(a))

def note.sum(+two: Nat, +a: Nat, +j: Nat) -> {Nat.add(Pw.Note0(a), Nat.add(Ps.Two(two), j)) == Nat.add(Pr.Note1(two, a), j) : Nat}:
  Equal.sym(Nat, Nat.add(Nat.add(Pw.Note0(a), Ps.Two(two)), j), Nat.add(Pw.Note0(a), Nat.add(Ps.Two(two), j)), K.add.assoc(Pw.Note0(a), Ps.Two(two), j))

def tail.lt(+t: Nat, +j: Nat, lt: Li.Le(1n+j, 40n)) -> Li.Le(1n+Nat.add(t, j), Nat.add(t, 40n)):
  Tw.inner(40n, t, j, lt)

def same.tail(+two: Nat, +a: Nat, +v: Mm.Buffers, +d: Mm.Buffers, h: Same(two, a, v, d), +j: Nat, +lt: Li.Le(1n+j, 40n)) -> {Me.Read(d, 1, Gr.U(Nat.add(Pr.Note1(two, a), j))) == Me.Read(v, 1, Gr.U(Nat.add(Pr.Note1(two, a), j))) : MU()}:
  %note.sum(two, a, j) : {Me.Read(d, 1, Gr.U(_)) == Me.Read(v, 1, Gr.U(_)) : MU()}
  Am.both.at(Am.Long(two), Nat.add(Ps.Two(two), j), d, 1, Pw.Note0(a), v, 1, Pw.Note0(a), h, tail.lt(Ps.Two(two), j, lt))

def says.move(xs: Le.Sets(), +two: Nat, +a: Nat, +j: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +h: Same(two, a, v, d), g: Re.Fill(xs, j, 40n), s: Re.Says(xs, two, a, j, v)) -> Re.Says(xs, two, a, j, d):
  match xs g s:
    case Nil{} _ _:
      Unit{}
    case Con{Le.Known{_, +z}, +rest} Tuple{lt, gs} Tuple{e, es}:
      +y = Gr.U(Nat.add(Pr.Note1(two, a), j))
      (Equal.trans(MU(), Me.Read(d, 1, y), Me.Read(v, 1, y), Some{z}, same.tail(two, a, v, d, h, j, lt), e), says.move(rest, two, a, 1n+j, v, d, h, gs, es))

def sixteen(m: Nat, +s: Nat, +two: Nat, +a: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +h: Same(two, a, v, d), +le: Li.Le(Nat.add(s, m), 40n)) -> Am.Both(m, d, 1, Nat.add(Pr.Note1(two, a), s), v, 1, Nat.add(Pr.Note1(two, a), s)):
  match m:
    case 0n:
      Unit{}
    case 1n+(+p):
      +x = Pr.Note1(two, a)
      +l1 = {(%K.add.succ(s, p) : Li.Le(_, 40n); le) : Li.Le(1n+Nat.add(s, p), 40n)}
      ((%Equal.sym(Nat, Nat.add(Nat.add(x, s), p), Nat.add(x, Nat.add(s, p)), K.add.assoc(x, s, p)) : {Me.Read(d, 1, Gr.U(_)) == Me.Read(v, 1, Gr.U(_)) : MU()}; same.tail(two, a, v, d, h, Nat.add(s, p), l1)),
        sixteen(p, s, two, a, v, d, h, K.lt.weak(Nat.add(s, p), 40n, K.le.lt(Nat.add(s, p), 40n, l1))))

def same.frames(+two: Nat, +a: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +h: Same(two, a, v, d)) -> Am.Both(Ps.Two(two), d, 1, Pw.Note0(a), v, 1, Pw.Note0(a)):
  +g = {Am.both.part(Ps.Two(two), Am.Long(two), 0n, d, 1, Pw.Note0(a), v, 1, Pw.Note0(a), h, (%Equal.sym(Nat, Nat.add(Ps.Two(two), 0n), Ps.Two(two), K.add.zero(Ps.Two(two))) : Li.Le(_, Am.Long(two)); K.le.add(Ps.Two(two), 40n))) : Am.Both(Ps.Two(two), d, 1, Nat.add(Pw.Note0(a), 0n), v, 1, Nat.add(Pw.Note0(a), 0n))}
  (%K.add.zero(Pw.Note0(a)) : Am.Both(Ps.Two(two), d, 1, _, v, 1, _); g)

# LEMMA: a parked place that nobody writes to holds what it held
def place.move(+two: Nat, +a: Nat, +r: Nat, +xs: Le.Sets(), +u: Mm.Buffers, +v: Mm.Buffers, +d: Mm.Buffers, +g: Re.Fill(xs, 32n, 40n), +h: Same(two, a, v, d), p: Place(two, a, r, xs, u, v)) -> Place(two, a, r, xs, u, d):
  ((p1, p2), (p3, p4)) = p
  +x = Pr.Note1(two, a)
  ((Am.both.trans(Ps.Two(two), d, 1, Pw.Note0(a), v, 1, Pw.Note0(a), u, 0, Pw.Frame0(two), same.frames(two, a, v, d, h), p1),
    Am.both.trans(16n, d, 1, x, v, 1, x, u, 0, Pr.Ent0(two), (%K.add.zero(x) : Am.Both(16n, d, 1, _, v, 1, _); sixteen(16n, 0n, two, a, v, d, h, {==})), p2)),
    (Am.both.trans(16n, d, 1, Nat.add(x, 16n), v, 1, Nat.add(x, 16n), u, 1, r, sixteen(16n, 16n, two, a, v, d, h, {==}), p3), says.move(xs, two, a, 32n, v, d, h, g, p4)))
