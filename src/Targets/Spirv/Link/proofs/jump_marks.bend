# A jump with a mark does what the jump does
# ==========================================
#
# The machine takes the number of an operation without its bit 128, which only the lanes read (../../Build/group.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/changes.bend as Ch
import ../../Code/impl.bend as Cd
import ../../Build/group.bend as Bg
import ./rel.bend as Re

# with or without the mark
def Same(+o: Ma.Op, +p: Ma.Op) -> Data:
  Sigma<&2, &2, Bool, z => {p == Bg.Op.mark(o, z) : Ma.Op}>

def either(f: Cd.Word32, +n: Re.Nums, +o: Ma.Op, +e: {Bg.Op.mark(o, False{}) == o : Ma.Op}) -> Same(o, Re.Op.here(n, o, f)):
  match f:
    case Cd.Word32.k{_}: (False{}, Equal.sym(Ma.Op, Bg.Op.mark(o, False{}), o, e))
    case Cd.Word32.label{_}: (False{}, Equal.sym(Ma.Op, Bg.Op.mark(o, False{}), o, e))
    case Cd.Word32.high{_, _}: (False{}, Equal.sym(Ma.Op, Bg.Op.mark(o, False{}), o, e))
    case Cd.Word32.fn{Nt.Fn.rt{_}}: (False{}, Equal.sym(Ma.Op, Bg.Op.mark(o, False{}), o, e))
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}}: (Re.Marks.on(Re.Nums.marks(n)), {==})

def jump.does(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) ->
  S.Does(190, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(d, 1), alt, fp, sp, acc, e, x1, x2, alt, 0, m):
  +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    ({==},
      S.Op.quiet(190, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def jump.if(z: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers,
  ins0: S.Ins(two, m, pc, fp, Ma.Op.number(Bg.Op.mark(Ma.Op.jump{}, z)), e, d, x1, x2, y1, y2)) -> S.Turns(two, pc, fp, alt, sp, acc, m, False{}, U32.add(d, 1), alt, fp, sp, acc, m):
  match z ins0:
    case False{} ins:
      D.none(62, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(d, 1), alt, fp, sp, acc, e, x1, x2, alt, m, ins, Ch.jump(two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m), ({==}, {==}))
    case True{} ins:
      D.none(190, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(d, 1), alt, fp, sp, acc, e, x1, x2, alt, m, ins, jump.does(two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m), ({==}, {==}))

def jump.of(+p: Ma.Op, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers,
  h: Same(Ma.Op.jump{}, p), ins: S.Ins(two, m, pc, fp, Ma.Op.number(p), e, d, x1, x2, y1, y2)) -> S.Turns(two, pc, fp, alt, sp, acc, m, False{}, U32.add(d, 1), alt, fp, sp, acc, m):
  (+z, e0) = h
  jump.if(z, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, (%e0 : S.Ins(two, m, pc, fp, Ma.Op.number(_), e, d, x1, x2, y1, y2); ins))

def jump(+n: Re.Nums, +f: Cd.Word32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers,
  ins: S.Ins(two, m, pc, fp, Ma.Op.number(Re.Op.here(n, Ma.Op.jump{}, f)), e, d, x1, x2, y1, y2)) -> S.Turns(two, pc, fp, alt, sp, acc, m, False{}, U32.add(d, 1), alt, fp, sp, acc, m):
  jump.of(Re.Op.here(n, Ma.Op.jump{}, f), two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, either(f, n, Ma.Op.jump{}, {==}), ins)

def jump_one.does(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) ->
  S.Does(191, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(d, 1), alt, fp, sp, acc, e, x1, x2, alt, 1, m):
  +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    ({==},
      S.Op.quiet(191, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def jump_one.if(z: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +m3: Mm.Buffers, +h1: {T.Puts(m, 0, S.Place(alt, e), x1, x2) == Some{m3} : Maybe<&2, Mm.Buffers>}, +pl: My.Yes(My.Puts(two, S.Place(alt, e))),
  ins0: S.Ins(two, m, pc, fp, Ma.Op.number(Bg.Op.mark(Ma.Op.jump_one{}, z)), e, d, x1, x2, y1, y2)) -> S.Turns(two, pc, fp, alt, sp, acc, m, False{}, U32.add(d, 1), alt, fp, sp, acc, m3):
  match z ins0:
    case False{} ins:
      D.one(63, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(d, 1), alt, fp, sp, acc, e, x1, x2, alt, m, m3, ins, Ch.jump_one(two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m), ({==}, {==}), h1, pl)
    case True{} ins:
      D.one(191, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(d, 1), alt, fp, sp, acc, e, x1, x2, alt, m, m3, ins, jump_one.does(two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m), ({==}, {==}), h1, pl)

def jump_one.of(+p: Ma.Op, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +m3: Mm.Buffers, +h1: {T.Puts(m, 0, S.Place(alt, e), x1, x2) == Some{m3} : Maybe<&2, Mm.Buffers>}, +pl: My.Yes(My.Puts(two, S.Place(alt, e))),
  h: Same(Ma.Op.jump_one{}, p), ins: S.Ins(two, m, pc, fp, Ma.Op.number(p), e, d, x1, x2, y1, y2)) -> S.Turns(two, pc, fp, alt, sp, acc, m, False{}, U32.add(d, 1), alt, fp, sp, acc, m3):
  (+z, e0) = h
  jump_one.if(z, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, m3, h1, pl, (%e0 : S.Ins(two, m, pc, fp, Ma.Op.number(_), e, d, x1, x2, y1, y2); ins))

def jump_one(+n: Re.Nums, +f: Cd.Word32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +m3: Mm.Buffers, +h1: {T.Puts(m, 0, S.Place(alt, e), x1, x2) == Some{m3} : Maybe<&2, Mm.Buffers>}, +pl: My.Yes(My.Puts(two, S.Place(alt, e))),
  ins: S.Ins(two, m, pc, fp, Ma.Op.number(Re.Op.here(n, Ma.Op.jump_one{}, f)), e, d, x1, x2, y1, y2)) -> S.Turns(two, pc, fp, alt, sp, acc, m, False{}, U32.add(d, 1), alt, fp, sp, acc, m3):
  jump_one.of(Re.Op.here(n, Ma.Op.jump_one{}, f), two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, m3, h1, pl, either(f, n, Ma.Op.jump_one{}, {==}), ins)

def jump_two.does(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) ->
  S.Does(192, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(d, 1), alt, fp, sp, acc, e, x1, x2, alt, 2, m):
  +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    ({==},
      S.Op.quiet(192, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def jump_two.if(z: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +m3: Mm.Buffers, +m4: Mm.Buffers, +h1: {T.Puts(m, 0, S.Place(alt, e), x1, x2) == Some{m3} : Maybe<&2, Mm.Buffers>}, +h2: {T.Puts(m3, 0, U32.add(S.Place(alt, e), 2), y1, y2) == Some{m4} : Maybe<&2, Mm.Buffers>}, +ea: {U32.add(U32.add(S.Place(alt, e), 2), 1) == U32.add(S.Place(alt, e), 3) : U32}, +pl: My.Yes(My.Puts(two, S.Place(alt, e))), +pl2: My.Yes(My.Puts(two, U32.add(S.Place(alt, e), 2))),
  ins0: S.Ins(two, m, pc, fp, Ma.Op.number(Bg.Op.mark(Ma.Op.jump_two{}, z)), e, d, x1, x2, y1, y2)) -> S.Turns(two, pc, fp, alt, sp, acc, m, False{}, U32.add(d, 1), alt, fp, sp, acc, m4):
  match z ins0:
    case False{} ins:
      D.both(64, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(d, 1), alt, fp, sp, acc, e, x1, x2, alt, m, m3, m4, ins, Ch.jump_two(two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m), ({==}, {==}), h1, h2, ea, pl, pl2)
    case True{} ins:
      D.both(192, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(d, 1), alt, fp, sp, acc, e, x1, x2, alt, m, m3, m4, ins, jump_two.does(two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m), ({==}, {==}), h1, h2, ea, pl, pl2)

def jump_two.of(+p: Ma.Op, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +m3: Mm.Buffers, +m4: Mm.Buffers, +h1: {T.Puts(m, 0, S.Place(alt, e), x1, x2) == Some{m3} : Maybe<&2, Mm.Buffers>}, +h2: {T.Puts(m3, 0, U32.add(S.Place(alt, e), 2), y1, y2) == Some{m4} : Maybe<&2, Mm.Buffers>}, +ea: {U32.add(U32.add(S.Place(alt, e), 2), 1) == U32.add(S.Place(alt, e), 3) : U32}, +pl: My.Yes(My.Puts(two, S.Place(alt, e))), +pl2: My.Yes(My.Puts(two, U32.add(S.Place(alt, e), 2))),
  h: Same(Ma.Op.jump_two{}, p), ins: S.Ins(two, m, pc, fp, Ma.Op.number(p), e, d, x1, x2, y1, y2)) -> S.Turns(two, pc, fp, alt, sp, acc, m, False{}, U32.add(d, 1), alt, fp, sp, acc, m4):
  (+z, e0) = h
  jump_two.if(z, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, m3, m4, h1, h2, ea, pl, pl2, (%e0 : S.Ins(two, m, pc, fp, Ma.Op.number(_), e, d, x1, x2, y1, y2); ins))

def jump_two(+n: Re.Nums, +f: Cd.Word32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +m3: Mm.Buffers, +m4: Mm.Buffers, +h1: {T.Puts(m, 0, S.Place(alt, e), x1, x2) == Some{m3} : Maybe<&2, Mm.Buffers>}, +h2: {T.Puts(m3, 0, U32.add(S.Place(alt, e), 2), y1, y2) == Some{m4} : Maybe<&2, Mm.Buffers>}, +ea: {U32.add(U32.add(S.Place(alt, e), 2), 1) == U32.add(S.Place(alt, e), 3) : U32}, +pl: My.Yes(My.Puts(two, S.Place(alt, e))), +pl2: My.Yes(My.Puts(two, U32.add(S.Place(alt, e), 2))),
  ins: S.Ins(two, m, pc, fp, Ma.Op.number(Re.Op.here(n, Ma.Op.jump_two{}, f)), e, d, x1, x2, y1, y2)) -> S.Turns(two, pc, fp, alt, sp, acc, m, False{}, U32.add(d, 1), alt, fp, sp, acc, m4):
  jump_two.of(Re.Op.here(n, Ma.Op.jump_two{}, f), two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, m3, m4, h1, h2, ea, pl, pl2, either(f, n, Ma.Op.jump_two{}, {==}), ins)
