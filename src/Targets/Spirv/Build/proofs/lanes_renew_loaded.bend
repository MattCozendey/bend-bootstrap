# The program stays, when a lane without work begins an epoch
# ===========================================================
#
# N.Loaded of ./lanes_now.bend: the buffer 3 has the program, and the word 34 of control says no more pages than the memory has. The start of a lane writes neither (Near of ./lanes_renew.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/turn.bend as Tu
import ../../Link/impl.bend as Lk
import ../../Link/proofs/layout.bend as Ly
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_program.bend as Pr
import ./lanes_words.bend as Lw
import ./lanes_renew.bend as Q
import ./lanes_renew_state.bend as A

def body(+n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, b: Cd.Body, +s: Bl.Same3(m, m2), h: Ly.BodyIn(n, m, b)) -> Ly.BodyIn(n, m2, b):
  match b h:
    case Cd.Body{+f, _, _, +ws} Tuple{+at, Tuple{a, c}}:
      (at, (a, Ly.codes.same3(f, Re.Nums.at(n, f), m, m2, at, Re.Body.here(Re.Nums.at(n, f), ws), s, c)))

def bodies(bs: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +s: Bl.Same3(m, m2), h: Ly.BodiesIn(bs, n, m)) -> Ly.BodiesIn(bs, n, m2):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{+b, +rest} Tuple{a, c}:
      (body(n, m, m2, b, s, a), bodies(rest, n, m, m2, s, c))

def read3(+v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: U32, s: Bl.Same3(v, u), h: {Me.Read(v, 3, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(u, 3, i) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 3, i), Me.Read(v, 3, i), Some{x}, Bl.same3.read(v, u, i, s), h)

def turn(+n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +s: Bl.Same3(m, m2), h: Pr.Turn.in(n, m)) -> Pr.Turn.in(n, m2):
  (+at, (p, b)) = h
  (at, (p, Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), n, m, m2, U32.add(at, 1), U32.add(U32.add(at, 1), 76), s, b)))

def program(q: Ss.Fix, +blocks: Pr.Blocks(), +n: Re.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +m: Mm.Buffers, +m2: Mm.Buffers, +s: Bl.Same3(m, m2), h: Pr.Loaded(q, blocks, n, y, top, two, ms, m)) -> Pr.Loaded(q, blocks, n, y, top, two, ms, m2):
  match q h:
    case Ss.Fix{_, _, _, +st, +ps} Tuple{a, Tuple{c, Tuple{Tuple{d, t}, Tuple{+ds, Tuple{e1, Tuple{e2, Tuple{e3, Tuple{e4, Tuple{e5, Tuple{e6, Tuple{e7, e8}}}}}}}}}}}:
      +k = {Re.Nums{Lw.Nums.ps(n), Lw.Nums.ls(n), Con{Re.Mark.at{Nt.Fn.rt{0n}}, ms}} : Re.Nums}
      (a, (c, ((d, turn(n, m, m2, s, t)), (ds, (e1, (e2, (e3, (e4, (e5, (e6, (e7, bodies(Ly.Source.here(k, Pr.Source(y, st, ps)), k, m, m2, s, e8))))))))))))

# the table that the way back reads
def places(k: Nat, +i: Nat, +nn: Re.Nums, +tb: U32, +v: Mm.Buffers, +u: Mm.Buffers, +s: Bl.Same3(v, u), h: N.Back.places(k, i, nn, tb, v)) -> N.Back.places(k, i, nn, tb, u):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{Tuple{+at, Tuple{a, b}}, more}:
      ((at, (a, read3(v, u, U32.add(tb, U32.add(U32.from_nat(i), 42)), at, s, b))), places(p, 1n+i, nn, tb, v, u, s, more))

def table(+nn: Re.Nums, +v: Mm.Buffers, +u: Mm.Buffers, +s: Bl.Same3(v, u), h: Hp.Ex(U32, tb => N.Back.table(nn, tb, v))) -> Hp.Ex(U32, tb => N.Back.table(nn, tb, u)):
  match h:
    case (+tb, (a, b)):
      (tb, (read3(v, u, 1, tb, s, a), places(41n, 0n, nn, tb, v, u, s, b)))

def counted(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, two, bs, cs), +e: {Mm.Buffers.at(cs, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>}, h: N.Counted(bs)) -> N.Counted(cs):
  match h:
    case (+p, (+m, (a, (c, d)))):
      (p, (m, (Q.control(Nat.is_eq(0n, l), r, two, bs, cs, 34n, p, A.first(l, r, two, bs, cs, n), {==}, {==}, a), (Equal.trans(Maybe<&2, U32>, W.Size(cs, 1), W.Size(bs, 1), Some{m}, Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, b => W.Size.of(b), Mm.Buffers.at(cs, 1), Mm.Buffers.at(bs, 1), e), c), d))))

def shared(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, n: A.Ended(l, r, two, bs, cs)) -> Sc.Shared.same(cs, bs):
  match n:
    case (_, (_, (e, _))):
      e

def loaded.of(g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r1: U32, +e: U32, +w: Nat, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), sh: Sc.Shared.same(cs, bs), h: N.Loaded(N.Turn{g, q, s, r1, e, w}, bs)) -> N.Loaded(N.Turn{g, q, s, r1, e, w}, cs):
  match g n sh h:
    case N.Prog{+ps, +k, +y, +top, +two, +ms} +n Tuple{e1, Tuple{_, +e3}} Tuple{a, Tuple{c, Tuple{d, Tuple{t, o}}}}:
      (a, (program(q, ps, k, y, top, two, ms, bs, cs, e3, c), (counted(l, r, two, bs, cs, n, e1, d), (table(k, bs, cs, e3, t), o))))

# THE PROGRAM STAYS
def loaded(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r1: U32, +e: U32, +w: Nat, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), h: N.Loaded(N.Turn{g, q, s, r1, e, w}, bs)) -> N.Loaded(N.Turn{g, q, s, r1, e, w}, cs):
  loaded.of(g, q, s, r1, e, w, l, r, bs, cs, n, shared(l, r, N.Prog.two(g), bs, cs, n), h)
