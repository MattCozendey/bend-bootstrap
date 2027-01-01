# The first instruction of the start
# ==================================
#
# LAW skip: it goes over the table of the collector, and the steps are behind it. LEMMA boots: the program is in the first buffers.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/operand.bend as Om
import ../../Machine/proofs/step.bend as Ms
import ../../Link/impl.bend as Lk
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/boot_line.bend as Ln
import ../../Link/proofs/decode.bend as De
import ../../Link/proofs/decode_prog.bend as Dp
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/fronts.bend as Fr
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/nums.bend as Nu
import ../../Link/proofs/rel.bend as Re
import ../group.bend as Bg
import ./lanes_boot.bend as Lo
import ./lanes_boot_goes.bend as Go
import ./lanes_boot_laws.bend as Bw
import ./lanes_boot_line.bend as Li
import ./lanes_boot_short.bend as Sh
import ./lanes_boot_steps.bend as Bs
import ./lanes_boot_turn.bend as Tu
import ./lanes_boots.bend as B
import ./lanes_four.bend as R
import ./lanes_linked.bend as Lk2
import ./lanes_loaded.bend as Ld
import ./lanes_now.bend as N
import ./lanes_program.bend as Pr
import ./lanes_state.bend as S
import ./lanes_x2.bend as X
import ./lanes_x2_one.bend as O

def Ws() -> Data:
  List<&2, U32>

def Table(+m: Mm.Buffers) -> Data:
  Hp.Ex(U32, t => Hp.Ex(U32, x => Hp.Ex(U32, y => Hp.Ex(Ws(), tl => De.Code(Lo.Code(t, Con{x, Con{y, tl}}), m, 0)))))

def Boots(+z: X.Fixed, +m: Mm.Buffers) -> Data:
  Gc.And(Table(m), Hp.Ex(U32, kc => Bl.Block(Ln.Lines(Bs.Steps(z)), Bs.Nums(z), m, 89, kc)))

def block(+bs: Ld.Bs(), +ms: Re.Marks(), +m: Mm.Buffers, +len: Ly.BodiesLen(bs), +d: Nu.DistinctKeys(Lk2.All(bs, True{})), h: De.Code(Lo.Code(Lk2.Two(bs), Lk2.Linked(bs, True{})), m, 0)) -> Hp.Ex(U32, kc => Bl.Block(Ln.Lines(Lo.Steps(Lo.On(), Bg.Slice.pages(U32.from_nat(Lk2.Top(bs))), Bg.Slices.pages(U32.from_nat(Lk2.Top(bs))), True{})), Lk2.Nums(bs, True{}, ms), m, 89, kc)):
  (_, (_, (_, (_, (_, l))))) = h
  Lo.block.of(Bg.Slice.pages(U32.from_nat(Lk2.Top(bs))), Bg.Slices.pages(U32.from_nat(Lk2.Top(bs))), True{}, Lk2.Nums(bs, True{}, ms), m, 88, Lk2.boot.at(bs, True{}, ms, m, len, d, l))

def table(+bs: Ld.Bs(), +m: Mm.Buffers, h: De.Code(Lo.Code(Lk2.Two(bs), Lk2.Linked(bs, True{})), m, 0)) -> Table(m):
  (Lk2.Two(bs), (0, (Lk2.Place0(bs, True{}), (Lk2.Tail(bs, True{}), h))))

def Both(+bs: Ld.Bs(), +ms: Re.Marks(), +m: Mm.Buffers) -> Data:
  Gc.And(Table(m), Hp.Ex(U32, kc => Bl.Block(Ln.Lines(Lo.Steps(Lo.On(), Bg.Slice.pages(U32.from_nat(Lk2.Top(bs))), Bg.Slices.pages(U32.from_nat(Lk2.Top(bs))), True{})), Lk2.Nums(bs, True{}, ms), m, 89, kc)))

def both(+bs: Ld.Bs(), +ms: Re.Marks(), +code: Ws(), +len: Ly.BodiesLen(bs), h: Lk2.Fits(bs, True{}, code)) -> Both(bs, ms, Sv.Spirv.first(code)):
  ((_, +f), (+e, (+d, _))) = h
  +c = {(%e : De.Code(_, Sv.Spirv.first(code), 0); Dp.first.code(code, f)) : De.Code(Lo.Code(Lk2.Two(bs), Lk2.Linked(bs, True{})), Sv.Spirv.first(code), 0)}
  (table(bs, Sv.Spirv.first(code), c), block(bs, ms, Sv.Spirv.first(code), len, d, c))

def boots.at(z: X.Fixed, h: X.Fixed.fine(z)) -> Boots(z, Sv.Spirv.first(O.Fixed.code(z))):
  match z h:
    case X.Fixed{R.Run{Fs.Prog{+st, +ps}, +i, +rs, +free}, X.Made{N.Prog{+bl, +nn, +y, +top, +two, +ms}, +bb, +pp, +code}, +pages0, +gr, +lim} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+bs, Tuple{Tuple{+c, +o}, Tuple{Tuple{+en, _}, Tuple{+et, _}}}}}}}}}}}, _}:
      +n0 = Lk2.Nums(bs, True{}, Ld.There(ms))
      +len = Fr.lens(Ly.Source.here(n0, Pr.Source(y, st, ps)), bs, n0, o, Fr.source.full(Pr.Source(y, st, ps), n0))
      %Equal.sym(Re.Nums, nn, Lk2.Nums(bs, True{}, ms), en) : Boots(X.Fixed{R.Run{Fs.Prog{st, ps}, i, rs, free}, X.Made{N.Prog{bl, _, y, top, two, ms}, bb, pp, code}, pages0, gr, lim}, Sv.Spirv.first(code))
      %Equal.sym(Nat, top, Lk2.Top(bs), et) : Boots(X.Fixed{R.Run{Fs.Prog{st, ps}, i, rs, free}, X.Made{N.Prog{bl, Lk2.Nums(bs, True{}, ms), y, _, two, ms}, bb, pp, code}, pages0, gr, lim}, Sv.Spirv.first(code))
      both(bs, Re.Marks.at(Ld.There(ms), Lk.Fn.turn()), code, len, Lk2.code.is(bs, True{}, code, c))

def table.same(+m: Mm.Buffers, +v: Mm.Buffers, +s: Bl.Same3(m, v), h: Table(m)) -> Table(v):
  (+t, (+x, (+y, (+tl, c)))) = h
  (t, (x, (y, (tl, Bl.code.same3(Lo.Code(t, Con{x, Con{y, tl}}), m, v, 0, s, c)))))

# LEMMA
def boots(+z: X.Fixed, +v: Mm.Buffers, +e: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(Sv.Spirv.first(O.Fixed.code(z)), 3) : Maybe<&2, Mm.Buffer>}, h: Boots(z, Sv.Spirv.first(O.Fixed.code(z)))) -> Boots(z, v):
  (t, (+kc, b)) = h
  +m = Sv.Spirv.first(O.Fixed.code(z))
  (table.same(m, v, e, t), (kc, Bl.block.same3(Ln.Lines(Bs.Steps(z)), Bs.Nums(z), m, v, 89, kc, e, b)))

# The turn
# --------

def jump(+z: X.Fixed, +u: Mm.Buffers, +i: U32, +vs: B.Vars(), h: Table(u), rn: B.Runs(vs, Bs.Two(z), Li.Cp(z, 0), i)) -> Tu.Ran(Bs.Two(z), vs, i, u, Li.Cp(z, 89), u, 0):
  (+t, (+x, (+y, (+tl, (+h0, (+h1, (+h2, (+h3, (_, (+h5, (+h6, _))))))))))) = h
  +two = Gr.U(Bs.Two(z))
  +alt = U32.from_nat(Fm.Alt(0n, Bs.Top(z), False{}))
  +i0 = {(1341, (5, (0, (Om.Mode.const{}, (Om.Mode.const{}, ((h0, (h1, (h2, h3))), (({==}, ({==}, ({==}, {==}))), ((h5, h6), (h0, h1))))))))) : Ms.Ins(two, u, 0, 64, 61, 0, 89, x, y, 1341, 5)}
  Tu.turn(Bs.Two(z), vs, i, 0, 0, 64, alt, 0, 4294967295, u, False{}, 89, 64, alt, 0, 4294967295, u,
    Tu.plain(two, 0, 64, alt, 0, 4294967295, u, False{}, 89, 64, alt, 0, 4294967295, u,
      D.none(61, two, 0, 64, alt, 0, 4294967295, 0, 89, x, y, 1341, 5, u, False{}, 89, 64, alt, 0, 4294967295, 89, x, y, 64, u, i0, Ch.go(two, 0, 64, alt, 0, 4294967295, 0, 89, x, y, 1341, 5, u), ({==}, {==}))), {==}, rn)

def skip.to(+z: X.Fixed, +u: Mm.Buffers, +i: U32, +vs: B.Vars(), +fine: X.Fixed.fine(z), +co: Bs.Common(z, 0, u), +nw: Bs.Narrow(u), me: Gc.And(S.Control.is(u, 4, 0), Bs.Means(Bs.Start(), u)), b: Boots(z, u), rn: B.Runs(vs, Bs.Two(z), Li.Cp(z, 0), i)) -> Bw.Turned(z, Bs.Line{Bs.Steps(z), Bs.Start()}, vs, i, u):
  (t, (+kc, bl)) = b
  Sh.turned(z, 0, Bs.Line{Bs.Steps(z), Bs.Start()}, Nil{}, vs, i, u, Li.Cp(z, 89), u, fine, co, {==}, {==}, {==}, Li.common.zero(z, u, co), Sh.common.count(z, 0, u, co), {==},
    ((89, (kc, ({==}, bl))), (Li.narrow.any(Bs.Steps(z), u, nw), (me, (Nil{}, Go.none(Bs.Steps(z), z, Bs.Start()))))), jump(z, u, i, vs, t, rn))

def prog(+z: X.Fixed, +u: Mm.Buffers, h: Bs.Common(z, 0, u)) -> {Mm.Buffers.at(u, 3) == Mm.Buffers.at(Sv.Spirv.first(O.Fixed.code(z)), 3) : Maybe<&2, Mm.Buffer>}:
  (_, ((a, _), _)) = h
  a

def skip.of(+z: X.Fixed, +fine: X.Fixed.fine(z), +zc: S.Cpu, +u: Mm.Buffers, +i: U32, +vs: B.Vars(), h: Bs.Here(z, Bs.Skip{}, zc, u), rn: B.Runs(vs, Bs.Two(z), zc, i)) -> Bw.Turned(z, Bs.Line{Bs.Steps(z), Bs.Start()}, vs, i, u):
  ((+co, _), (+e, (+nw, me))) = h
  skip.to(z, u, i, vs, fine, co, nw, me, boots(z, u, prog(z, u, co), boots.at(z, fine)), (%e : B.Runs(vs, Bs.Two(z), _, i); rn))

# LAW
def skip() -> Bw.Skip.law():
  +z => +fine => +zc => +u => h => +i => +vs => rn => skip.of(z, fine, zc, u, i, vs, h, rn)
