import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/first_start.bend as Fi
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lane_opens.bend as Op
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/width.bend as Wd
import ../../Machine/proofs/words.bend as Wo
import ./lanes_lane.bend as La

# What a lane knows when it decides
# =================================
#
# Known, Loaded and Fresh of ./lanes_lane.bend say that code of the start, run once more, changes nothing. Here they come from the variables that Group.start sets (../../Machine/proofs/start_text.bend) and the words of the slice.

# the words of the slice that Group.start reads
type Words is Data:
  Words{pc: U32, kp: U32, ax: U32, sp: U32, ac: U32, en: U32, jo: U32, se: U32, rd: U32, fc: U32, rp: U32, bk: U32, gd: U32, md: U32, pk: U32, cl: U32}

def Cells(w: Words) -> V.Cells():
  match w:
    case Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      Y.Words(pc, kp, ax, sp, ac, en, jo, se, rd, fc, rp, bk, gd, md, pk, cl)

# what the variables of the machine have then
def Machine(+two: Nat, +tn: U32, w: Words) -> V.Facts():
  match w:
    case Words{+pc, +kp, +ax, +sp, +ac, _, _, _, _, _, _, _, _, _, _, _}:
      [V.Fact{Ma.Acc(), A.Num{Me.Pick(kp, ac, 4294967295)}}, V.Fact{Ma.Sp(), A.Num{sp}}, V.Fact{Ma.Alt(), A.Num{Me.Pick(kp, ax, U32.add(64, O.Right(Gr.U(two), 1n)))}}, V.Fact{Ma.Fp(), A.Num{Me.Pick(kp, kp, 64)}}, V.Fact{Ma.Pc(), A.Num{pc}}, V.Fact{Ma.U(), A.Num{kp}}]

# s: where the slice starts. me: the lane. b: the bank that it reads
def Facts(+s: U32, +me: U32, +tn: U32, +pb: U32, +two: Nat, +b: U32, +w: Words) -> V.Facts():
  Con{V.Fact{G.Base(), A.Num{s}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Turns(), A.Num{tn}}, Con{V.Fact{G.On(), A.Num{1}}, Con{V.Fact{Pr.Peer.parent_bit(), A.Num{pb}}, Con{V.Fact{G.Rel(), A.Wrd{1n, 0}}, Con{V.Fact{Ma.Two(), A.Num{Gr.U(two)}}, Con{V.Fact{Ma.Left(), A.Num{tn}},
    Con{V.Fact{Ma.Run(), A.Num{1}}, Con{V.Fact{G.Bank(), A.Num{b}}, Machine(two, tn, w)}}}}}}}}}}

# the variables vs have them, and the slice has the words
def Has(+vs: List<&2, U32>, +bs: Mm.Buffers, +s: U32, +me: U32, +tn: U32, +pb: U32, +two: Nat, +b: U32, +w: Words) -> Data:
  Gc.And({Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, Gc.And(A.Areas.fine(Y.Areas(two)), Gc.And(L.Room(vs), Gc.And(L.Has.all(V.Un(Facts(s, me, tn, pb, two, b, w), Y.Areas(two)), vs), V.All(Cells(w), Y.Areas(two), s, bs)))))

# The machine
# -----------

def Rest.code() -> Sh.Code:
  Fi.Regs()

def Two.code() -> Sh.Code:
  Ma.Let(Ma.Two(), Sh.Exp.at{3, G.K(4)}, Rest.code())

def Left.code() -> Sh.Code:
  Ma.Let(Ma.Left(), G.V(G.Turns()), Two.code())

def resume.is() -> {Ma.Let(Ma.Run(), G.K(1), Left.code()) == Ma.Machine.resume(G.V(G.Turns())) : Sh.Code}:
  {==}

def var(+vs: List<&2, U32>, +two: Nat, +fs: V.Facts(), +i: U32, +v: A.Val, +ha: L.Has.all(V.Un(fs, Y.Areas(two)), vs), h: {V.Known(fs, i) == Some{v} : Maybe<&2, A.Val>}) -> Bt.Vars.has(vs, i, A.Real(v, Y.Areas(two))):
  V.known(fs, vs, i, v, Y.Areas(two), ha, h)

# the last part of the facts
def machine(+vs: List<&2, U32>, +s: U32, +me: U32, +tn: U32, +pb: U32, +two: Nat, +b: U32, +w: Words, h: L.Has.all(V.Un(Facts(s, me, tn, pb, two, b, w), Y.Areas(two)), vs)) -> L.Has.all(V.Un(Machine(two, tn, w), Y.Areas(two)), vs):
  match h:
    case (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, a)))))))))):
      a

# no word of the slice is in the arrays
def miss(+two: Nat, +s: U32, w: Words) -> R.Miss(Cells(w), Y.Areas(two), s, 2, 0):
  match w:
    case Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))

def resume(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +s: U32, +me: U32, +tn: U32, +pb: U32, +two: Nat, +b: U32, w: Words, h: Has(vs, bs, s, me, tn, pb, two, b, w)) -> Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), n, vs, bs):
  match w h:
    case Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl} Tuple{+c4, (+fi, (+r, (+ha, +al)))}:
      +w0 = {Words{pc, kp, ax, sp, ac, en, jo, se, rd, fc, rp, bk, gd, md, pk, cl} : Words}
      +fs = Facts(s, me, tn, pb, two, b, w0)
      +ps = Cells(w0)
      +rs = Y.Areas(two)
      +ht = var(vs, two, fs, G.Turns(), A.Num{tn}, ha, {==})
      %resume.is() : Ag.Still(G.Group.slice(_), n, vs, bs)
      Ag.still.set(Ma.Run(), G.K(1), G.Group.slice(Left.code()), n, vs, bs, 1, {==}, var(vs, two, fs, Ma.Run(), A.Num{1}, ha, {==}),
        Ag.still.set(Ma.Left(), G.V(G.Turns()), G.Group.slice(Two.code()), n, vs, bs, tn, ht, var(vs, two, fs, Ma.Left(), A.Num{tn}, ha, {==}),
          Ag.still.set(Ma.Two(), Sh.Exp.at{3, G.K(4)}, G.Group.slice(Rest.code()), n, vs, bs, Gr.U(two), c4, var(vs, two, fs, Ma.Two(), A.Num{Gr.U(two)}, ha, {==}),
            Ag.again(Rest.code(), n, Machine(two, tn, w0), ps, vs, fs, ps, bs, rs, s, r, fi, (ha, ({==}, (var(vs, two, fs, G.Base(), A.Num{s}, ha, {==}), al))), miss(two, s, w0), {==}, machine(vs, s, me, tn, pb, two, b, w0, ha), {==}))))

# Any code that only sets variables
# ---------------------------------

def of(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +s: U32, +me: U32, +tn: U32, +pb: U32, +two: Nat, +b: U32, +w: Words, +us: V.Facts(), +o: L.Yes(L.Row.ok(G.Group.slice(c))), +e: L.Has.all(V.Un(us, Y.Areas(two)), vs),
    +g: {R.Go(c, Nil{}, Facts(s, me, tn, pb, two, b, w), Cells(w), Y.Areas(two)) == Some{R.State{us, Cells(w)}} : Maybe<&2, R.State>}, h: Has(vs, bs, s, me, tn, pb, two, b, w)) -> Ag.Still(G.Group.slice(c), n, vs, bs):
  match h:
    case (_, (+fi, (+r, (+ha, +al)))):
      +fs = Facts(s, me, tn, pb, two, b, w)
      Ag.again(c, n, us, Cells(w), vs, fs, Cells(w), bs, Y.Areas(two), s, r, fi, (ha, ({==}, (var(vs, two, fs, G.Base(), A.Num{s}, ha, {==}), al))), miss(two, s, w), o, e, g)

# The checkpoint, and the words of the entries
# --------------------------------------------

def Early(+me: U32, w: Words) -> V.Facts():
  match w:
    case Words{_, _, _, _, _, _, _, _, _, _, _, _, +gd, _, _, _}:
      [V.Fact{G.Early.var(), A.Num{U32.or(me, gd)}}]

def early(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +s: U32, +me: U32, +tn: U32, +pb: U32, +two: Nat, +b: U32, w: Words, +e: L.Has.all(V.Un(Early(me, w), Y.Areas(two)), vs), h: Has(vs, bs, s, me, tn, pb, two, b, w)) -> Ag.Still(G.Group.slice(La.Fresh.code()), n, vs, bs):
  match w e h:
    case Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl} e0 h0:
      +w0 = {Words{pc, kp, ax, sp, ac, en, jo, se, rd, fc, rp, bk, gd, md, pk, cl} : Words}
      of(La.Fresh.code(), n, vs, bs, s, me, tn, pb, two, b, w0, Early(me, w0), {==}, e0, {==}, h0)

def Loads(w: Words) -> V.Facts():
  match w:
    case Words{_, _, _, _, _, +en, +jo, +se, +rd, +fc, +rp, _, _, _, _, _}:
      [V.Fact{G.Ripe(), A.Num{rp}}, V.Fact{G.Fc(), A.Num{fc}}, V.Fact{G.Ready(), A.Num{rd}}, V.Fact{G.Spec(), A.Num{se}}, V.Fact{G.Join(), A.Num{jo}}, V.Fact{G.Ent(), A.Num{en}}]

def loads(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +s: U32, +me: U32, +tn: U32, +pb: U32, +two: Nat, +b: U32, w: Words, +e: L.Has.all(V.Un(Loads(w), Y.Areas(two)), vs), h: Has(vs, bs, s, me, tn, pb, two, b, w)) -> Ag.Still(G.Group.slice(La.Loads.code()), n, vs, bs):
  match w e h:
    case Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl} e0 h0:
      +w0 = {Words{pc, kp, ax, sp, ac, en, jo, se, rd, fc, rp, bk, gd, md, pk, cl} : Words}
      of(La.Loads.code(), n, vs, bs, s, me, tn, pb, two, b, w0, Loads(w0), {==}, e0, {==}, h0)

# of the first lane
def Root(w: Words) -> V.Facts():
  match w:
    case Words{_, _, _, _, _, _, _, _, _, _, _, +bk, _, +md, +pk, +cl}:
      [V.Fact{G.Piece(), A.Num{O.Right(G.Helper.pages(), U32.to_nat(U32.and(cl, 31)))}}, V.Fact{G.Aside(), A.Num{pk}}, V.Fact{G.Mode(), A.Num{md}}, V.Fact{G.Bank(), A.Num{bk}}]

def root(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +s: U32, +me: U32, +tn: U32, +pb: U32, +two: Nat, +b: U32, w: Words, +e: L.Has.all(V.Un(Root(w), Y.Areas(two)), vs), h: Has(vs, bs, s, me, tn, pb, two, b, w)) -> Ag.Still(G.Group.slice(La.Words.code(0n)), n, vs, bs):
  match w e h:
    case Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl} e0 h0:
      +w0 = {Words{pc, kp, ax, sp, ac, en, jo, se, rd, fc, rp, bk, gd, md, pk, cl} : Words}
      of(La.Words.code(0n), n, vs, bs, s, me, tn, pb, two, b, w0, Root(w0), {==}, e0, {==}, h0)

# What no code changes after the first one
# ----------------------------------------

def rel(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +h: Bt.Vars.has(vs, Ma.Two(), Gr.U(two))) -> {Me.Exp.eval(Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5)), n, vs, bs) == Some{A.Real(A.Wrd{1n, 0}, Y.Areas(two))} : Maybe<&2, U32>}:
  +x = O.Left(Gr.U(two), 5n)
  +z = A.Real(A.Wrd{1n, 0}, Y.Areas(two))
  Wd.op(Sh.Bin.add{}, G.K(128), Ma.Shl(G.V(Ma.Two()), 5), n, vs, bs, 128, x, z, {==}, Wd.op(Sh.Bin.shl{}, G.V(Ma.Two()), G.K(5), n, vs, bs, Gr.U(two), 5, x, h, {==}, Wo.shl(Gr.U(two), 5)), Equal.cong(U32, Maybe<&2, U32>, y => Some{y}, U32.add(128, x), z, Fi.links(two)))

def Fixed.rel() -> Sh.Code:
  Ma.Let(G.Rel(), Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5)), Ma.Let(G.On(), G.K(1), Ma.End()))

def Fixed.two() -> Sh.Code:
  Ma.Let(Ma.Two(), Sh.Exp.at{3, Ma.K(4)}, Fixed.rel())

def Fixed.turns() -> Sh.Code:
  Ma.Let(G.Turns(), Sh.Exp.at{0, Ma.K(2)}, Fixed.two())

def Fixed.base() -> Sh.Code:
  Ma.Let(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Fixed.turns())

def fixed(+l: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +tn: U32, +pb: U32, +two: Nat, +b: U32, +w: Words, +sl: Se.Small(l), +c2: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, h: Has(vs, bs, Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), tn, pb, two, b, w)) -> Ag.Still(La.Fixed.code(), Gr.U(l), vs, bs):
  match h:
    case (+c4, (_, (_, (+ha, _)))):
      +s = Gr.U(Nat.mul(l, Sl.Slice.size(two)))
      +n = Gr.U(l)
      +fs = Facts(s, n, tn, pb, two, b, w)
      +ht = var(vs, two, fs, Ma.Two(), A.Num{Gr.U(two)}, ha, {==})
      Ag.still.set(G.Me(), Sh.Exp.lane{}, Fixed.base(), n, vs, bs, n, {==}, var(vs, two, fs, G.Me(), A.Num{n}, ha, {==}),
        Ag.still.set(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Fixed.turns(), n, vs, bs, s, Op.base(l, two, vs, bs, sl, c4), var(vs, two, fs, G.Base(), A.Num{s}, ha, {==}),
          Ag.still.set(G.Turns(), Sh.Exp.at{0, Ma.K(2)}, Fixed.two(), n, vs, bs, tn, c2, var(vs, two, fs, G.Turns(), A.Num{tn}, ha, {==}),
            Ag.still.set(Ma.Two(), Sh.Exp.at{3, Ma.K(4)}, Fixed.rel(), n, vs, bs, Gr.U(two), c4, ht,
              Ag.still.set(G.Rel(), Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5)), Ma.Let(G.On(), G.K(1), Ma.End()), n, vs, bs, A.Real(A.Wrd{1n, 0}, Y.Areas(two)), rel(n, vs, bs, two, ht), var(vs, two, fs, G.Rel(), A.Wrd{1n, 0}, ha, {==}),
                Ag.still.set(G.On(), G.K(1), Ma.End(), n, vs, bs, 1, {==}, var(vs, two, fs, G.On(), A.Num{1}, ha, {==}), {==}))))))
