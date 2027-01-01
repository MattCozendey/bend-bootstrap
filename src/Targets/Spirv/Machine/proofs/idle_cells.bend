# What a lane without work knows when it starts
# ============================================
#
# The words and the variables that ./idle_known.bend asks for, from the state.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Link/proofs/turn_mem.bend as Tm
import ../impl.bend as Ma
import ../group.bend as G
import ../peers.bend as Pr
import ./group.bend as Sl
import ./assign.bend as A
import ./together.bend as T
import ./zones.bend as Zo
import ./deals.bend as D
import ./control.bend as C
import ./control_own.bend as Co
import ./control_sites.bend as Cs
import ./columns.bend as Cl
import ./dispatch_deal.bend as Dd
import ./board_text.bend as Bt
import ./search.bend as S
import ./takes.bend as Tk
import ./lets.bend as L
import ./rooms.bend as Ro
import ./pass.bend as Pa
import ./turns_board.bend as Tu
import ./reads.bend as Re
import ./idle_loop.bend as Il
import ./idle_first.bend as Ifi
import ./idle_reads.bend as Ird
import ./lane_union.bend as Lu
import ./width_touched.bend as Wi
import ./known.bend as Kn
import ./known_zones.bend as Kz
import ./known_less.bend as Le
import ./idle_known.bend as Ik
import ./idle_fair.bend as If
import ./idle_symbols.bend as Is
import ./idle_apart.bend as Ia
import ./idle_zones.bend as Iz

import ./idle_loops.bend as Ip
import ./idle_passes.bend as Ie
import ./known_apart.bend as Ka
import ./passes_count.bend as Pc
import ../../../../Shared/proofs/count_states.bend as Cst
import ./width.bend as Wd
import ./words_board.bend as Wb
import ../../../../Shared/proofs/num.bend as N

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# One word
# --------

def Cel(+m: Mm.Buffers, +i: U32, +f: Kn.Fact, +ss: Us()) -> Data:
  Sigma<&2, &2, U32, +x => K.P2({Me.Read(m, 0, i) == Some{x} : Mu()}, Kn.Is(f, x, ss))>

def sym(+m: Mm.Buffers, +j: U32, +i: U32, +k: U32, +x: U32, +ss: Us(), +h: {Me.Read(m, 0, j) == Some{x} : Mu()}, +g: {j == i : U32}, +e: {Kn.Sum([k], ss) == U32.add(x, 0) : U32}) -> Cel(m, i, Ik.Sym(k), ss):
  (x, ((%g : {Me.Read(m, 0, _) == Some{x} : Mu()}; h), Inl{(%Equal.sym(U32, Kn.Sum([k], ss), U32.add(x, 0), e) : {x == U32.add(_, 0) : U32}; Is.sym(x))}))

def num(+m: Mm.Buffers, +j: U32, +i: U32, +x: U32, +ss: Us(), +h: {Me.Read(m, 0, j) == Some{x} : Mu()}, +g: {j == i : U32}) -> Cel(m, i, Ik.Num(x), ss):
  (x, ((%g : {Me.Read(m, 0, _) == Some{x} : Mu()}; h), Inl{Is.none(x)}))

def There(+m: Mm.Buffers, +j: U32) -> Data:
  Sigma<&2, &2, U32, +x => {Me.Read(m, 0, j) == Some{x} : Mu()}>

def free(+m: Mm.Buffers, +j: U32, +i: U32, +ss: Us(), h: There(m, j), +g: {j == i : U32}) -> Cel(m, i, Kn.Fact.none{}, ss):
  match h:
    case Tuple{+x, +a}:
      (x, ((%g : {Me.Read(m, 0, _) == Some{x} : Mu()}; a), Unit{}))

def was.sym(+m: Mm.Buffers, +j: U32, +i: U32, +k: U32, +x: U32, +ss: Us(), +g: {j == i : U32}, +e: {Kn.Sum([k], ss) == U32.add(x, 0) : U32}, h: Cel(m, i, Ik.Sym(k), ss)) -> {Me.Read(m, 0, j) == Some{x} : Mu()}:
  match h:
    case Tuple{+y, Tuple{+a, Inl{+f}}}:
      %Equal.trans(U32, y, U32.add(Kn.Sum([k], ss), 0), x, f, (%Equal.sym(U32, Kn.Sum([k], ss), U32.add(x, 0), e) : {U32.add(_, 0) == x : U32}; Equal.sym(U32, x, U32.add(U32.add(x, 0), 0), Is.sym(x)))) : {Me.Read(m, 0, j) == Some{_} : Mu()}
      %Equal.sym(U32, j, i, g) : {Me.Read(m, 0, _) == Some{y} : Mu()}
      a
    case Tuple{+y, Tuple{+a, Inr{no}}}:
      Empty.absurd({Me.Read(m, 0, j) == Some{x} : Mu()}, no)

# Where the words are
# -------------------

def at.pa(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +u: Nat, +wn: Nat) -> {Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 48n))) == U32.add(Kn.Sum([1, 2], Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])), 48) : U32}:
  Gr.eq([Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.links(two)], Nil{}, {Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{48n}}}} : Gr.G}, {Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{0}}}, Gr.G.k{48}} : Gr.G}, {==})

def at.ep(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +u: Nat, +wn: Nat) -> {Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 47n))) == U32.add(Kn.Sum([1, 2], Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])), 47) : U32}:
  Gr.eq([Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.links(two)], Nil{}, {Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{47n}}}} : Gr.G}, {Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{0}}}, Gr.G.k{47}} : Gr.G}, {==})

def at.qa(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +u: Nat, +wn: Nat) -> {Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 17n))) == U32.add(Kn.Sum([1, 2], Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])), 17) : U32}:
  Gr.eq([Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.links(two)], Nil{}, {Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{17n}}}} : Gr.G}, {Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{0}}}, Gr.G.k{17}} : Gr.G}, {==})

def at.qb(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +u: Nat, +wn: Nat) -> {Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 44n))) == U32.add(Kn.Sum([1, 2], Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])), 44) : U32}:
  Gr.eq([Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.links(two)], Nil{}, {Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{44n}}}} : Gr.G}, {Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{0}}}, Gr.G.k{44}} : Gr.G}, {==})

def at.qc(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +u: Nat, +wn: Nat) -> {Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 45n))) == U32.add(Kn.Sum([1, 2], Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])), 45) : U32}:
  Gr.eq([Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.links(two)], Nil{}, {Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{45n}}}} : Gr.G}, {Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{0}}}, Gr.G.k{45}} : Gr.G}, {==})

def at.qd(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +u: Nat, +wn: Nat) -> {Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 104n))) == U32.add(Kn.Sum([1, 2], Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])), 104) : U32}:
  Gr.eq([Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.links(two)], Nil{}, {Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{104n}}}} : Gr.G}, {Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{0}}}, Gr.G.k{104}} : Gr.G}, {==})

def at.epoch(b: Bool, +two: Nat, +l: Nat, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +u: Nat, +wn: Nat) -> {Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(50n, A.One(b)))) == U32.add(Kn.Sum([1, 2, 6, 4], Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])), 50) : U32}:
  match b:
    case True{}:
      Gr.eq([Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.links(two)], Nil{}, {Gr.G.n{Li.E.a{Li.E.v{1n}, Li.E.k{51n}}} : Gr.G}, {Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.a{Gr.G.k{1}, Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{0}}}}}, Gr.G.k{50}} : Gr.G}, {==})
    case False{}:
      Gr.eq([Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.links(two)], Nil{}, {Gr.G.n{Li.E.a{Li.E.v{1n}, Li.E.k{50n}}} : Gr.G}, {Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.a{Gr.G.k{0}, Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{0}}}}}, Gr.G.k{50}} : Gr.G}, {==})

def at.count(b: Bool, +two: Nat, +l: Nat, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +u: Nat, +wn: Nat) -> {Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(82n, A.One(b)))) == U32.add(Kn.Sum([1, 2, 6, 4], Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])), 82) : U32}:
  match b:
    case True{}:
      Gr.eq([Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.links(two)], Nil{}, {Gr.G.n{Li.E.a{Li.E.v{1n}, Li.E.k{83n}}} : Gr.G}, {Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.a{Gr.G.k{1}, Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{0}}}}}, Gr.G.k{82}} : Gr.G}, {==})
    case False{}:
      Gr.eq([Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.links(two)], Nil{}, {Gr.G.n{Li.E.a{Li.E.v{1n}, Li.E.k{82n}}} : Gr.G}, {Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.a{Gr.G.k{0}, Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{0}}}}}, Gr.G.k{82}} : Gr.G}, {==})

def at.class(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +u: Nat, +wn: Nat, +k: Nat) -> {Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(90n, k))) == U32.add(Kn.Sum([1, 2, 4], Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])), U32.add(90, Gr.U(k))) : U32}:
  Gr.eq([Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.links(two), k], Nil{}, {Gr.G.n{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{90n}, Li.E.v{2n}}}} : Gr.G}, {Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{0}}}}, Gr.G.a{Gr.G.k{90}, Gr.G.n{Li.E.v{2n}}}} : Gr.G}, {==})

def at.board(b: Bool, +two: Nat, +l: Nat, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +u: Nat, +wn: Nat) -> {Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), Bt.Place(b, 0n)))) == U32.add(Kn.Sum([1, 2, 1, 7, 4], Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])), 0) : U32}:
  match b:
    case True{}:
      Gr.eq([Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.links(two)], Nil{}, {Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{114n}}}} : Gr.G}, {Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.k{114}, Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{0}}}}}}, Gr.G.k{0}} : Gr.G}, {==})
    case False{}:
      Gr.eq([Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.links(two)], Nil{}, {Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{109n}}}} : Gr.G}, {Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.k{109}, Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{0}}}}}}, Gr.G.k{0}} : Gr.G}, {==})

def at.own(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +u: Nat, +wn: Nat) -> {Is.Base(two, l) == U32.add(Kn.Sum([1], Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])), 0) : U32}:
  Is.sym(Is.Base(two, l))

# The words
# ---------

# what it knows of its epoch
def Four(new: Bool, +m: Mm.Buffers, +two: Nat, +l: Nat, +e: U32, +ep: U32) -> Data:
  match new:
    case True{}:
      K.P2(Bt.Slot.is(m, two, l, 47n, ep), K.P2(There(m, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 17n)))), K.P2(There(m, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 44n)))), K.P2(There(m, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 45n)))), There(m, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 104n))))))))
    case False{}:
      K.P2(Bt.Slot.is(m, two, l, 47n, e), K.P2(Bt.Slot.is(m, two, l, 17n, 0), K.P2(Bt.Slot.is(m, two, l, 44n, 0), K.P2(Bt.Slot.is(m, two, l, 45n, 0), Bt.Slot.is(m, two, l, 104n, 0)))))

# the words that it reads before its first look
def Words(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +u: Nat, +wn: Nat, +k: Nat, +m: Mm.Buffers) -> Data:
  K.P2(Bt.Slot.is(m, two, 0n, Nat.add(82n, A.One(b)), Gr.U(u)), K.P2({Me.Read(m, 0, Is.Base(two, l)) == Some{y} : Mu()}, K.P2(Bt.Slot.is(m, two, l, 48n, pa), K.P2(Bt.Slot.is(m, two, 0n, Nat.add(90n, k), ck), K.P2(Bt.Slot.is(m, two, 0n, Nat.add(50n, A.One(b)), e), K.P2(Bt.Slot.is(m, two, l, Bt.Place(b, 0n), br), Four(new, m, two, l, e, ep)))))))

def four(new: Bool, +two: Nat, +l: Nat, +b: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +u: Nat, +wn: Nat, +m: Mm.Buffers, h: Four(new, m, two, l, e, ep)) -> Kn.Cells.hold(Bool.pick(List<&2, Kn.Cell>, new, [Ik.Link(47, Ik.Sym(12)), Ik.Link(17, Kn.Fact.none{}), Ik.Link(44, Kn.Fact.none{}), Ik.Link(45, Kn.Fact.none{}), Ik.Link(104, Kn.Fact.none{})], [Ik.Link(47, Ik.Sym(11)), Ik.Link(17, Ik.Num(0)), Ik.Link(44, Ik.Num(0)), Ik.Link(45, Ik.Num(0)), Ik.Link(104, Ik.Num(0))]), m, Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])):
  match new h:
    case True{} Tuple{+a, Tuple{+c17, Tuple{+c44, Tuple{+c45, +c104}}}}:
      +ss = Is.Syms(two, l, b, True{}, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])
      (sym(m, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 47n))), U32.add(Kn.Sum([1, 2], ss), 47), 12, ep, ss, a, at.ep(two, l, b, True{}, asks, e, ep, y, pa, ck, br, u, wn), {==}), (free(m, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 17n))), U32.add(Kn.Sum([1, 2], ss), 17), ss, c17, at.qa(two, l, b, True{}, asks, e, ep, y, pa, ck, br, u, wn)), (free(m, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 44n))), U32.add(Kn.Sum([1, 2], ss), 44), ss, c44, at.qb(two, l, b, True{}, asks, e, ep, y, pa, ck, br, u, wn)), (free(m, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 45n))), U32.add(Kn.Sum([1, 2], ss), 45), ss, c45, at.qc(two, l, b, True{}, asks, e, ep, y, pa, ck, br, u, wn)), (free(m, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 104n))), U32.add(Kn.Sum([1, 2], ss), 104), ss, c104, at.qd(two, l, b, True{}, asks, e, ep, y, pa, ck, br, u, wn)), Unit{})))))
    case False{} Tuple{+a, Tuple{+c17, Tuple{+c44, Tuple{+c45, +c104}}}}:
      +ss = Is.Syms(two, l, b, False{}, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])
      (sym(m, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 47n))), U32.add(Kn.Sum([1, 2], ss), 47), 11, e, ss, a, at.ep(two, l, b, False{}, asks, e, ep, y, pa, ck, br, u, wn), {==}), (num(m, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 17n))), U32.add(Kn.Sum([1, 2], ss), 17), 0, ss, c17, at.qa(two, l, b, False{}, asks, e, ep, y, pa, ck, br, u, wn)), (num(m, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 44n))), U32.add(Kn.Sum([1, 2], ss), 44), 0, ss, c44, at.qb(two, l, b, False{}, asks, e, ep, y, pa, ck, br, u, wn)), (num(m, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 45n))), U32.add(Kn.Sum([1, 2], ss), 45), 0, ss, c45, at.qc(two, l, b, False{}, asks, e, ep, y, pa, ck, br, u, wn)), (num(m, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 104n))), U32.add(Kn.Sum([1, 2], ss), 104), 0, ss, c104, at.qd(two, l, b, False{}, asks, e, ep, y, pa, ck, br, u, wn)), Unit{})))))

def cells(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +u: Nat, +wn: Nat, +k: Nat, +m: Mm.Buffers, h: Words(two, l, b, new, asks, e, ep, y, pa, ck, br, u, wn, k, m)) -> Kn.Cells.hold(Ie.Env.ws(Ik.Begin.env(Gr.U(k), new)), m, Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])):
  match h:
    case Tuple{+wa, Tuple{+wy, Tuple{+wp, Tuple{+wk, Tuple{+we, Tuple{+wb, +wf}}}}}}:
      +ss = Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])
      (sym(m, Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(82n, A.One(b)))), U32.add(Kn.Sum([1, 2, 6, 4], ss), 82), 20, Gr.U(u), ss, wa, at.count(b, two, l, new, asks, e, ep, y, pa, ck, br, u, wn), {==}), (sym(m, Is.Base(two, l), U32.add(Kn.Sum([1], ss), 0), 13, y, ss, wy, at.own(two, l, b, new, asks, e, ep, y, pa, ck, br, u, wn), {==}), (sym(m, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), 48n))), U32.add(Kn.Sum([1, 2], ss), 48), 14, pa, ss, wp, at.pa(two, l, b, new, asks, e, ep, y, pa, ck, br, u, wn), {==}), (sym(m, Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(90n, k))), U32.add(Kn.Sum([1, 2, 4], ss), U32.add(90, Gr.U(k))), 15, ck, ss, wk, at.class(two, l, b, new, asks, e, ep, y, pa, ck, br, u, wn, k), {==}),
        (sym(m, Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(50n, A.One(b)))), U32.add(Kn.Sum([1, 2, 6, 4], ss), 50), 11, e, ss, we, at.epoch(b, two, l, new, asks, e, ep, y, pa, ck, br, u, wn), {==}), (sym(m, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), Bt.Place(b, 0n)))), U32.add(Kn.Sum([1, 2, 1, 7, 4], ss), 0), 17, br, ss, wb, at.board(b, two, l, new, asks, e, ep, y, pa, ck, br, u, wn), {==}), four(new, two, l, b, asks, e, ep, y, pa, ck, br, u, wn, m, wf)))))))

# The variables
# -------------

def Begun(+two: Nat, +l: Nat, +k: Nat, +wn: Nat) -> L.Sets():
  [L.Known{G.On(), 1}, L.Known{G.Base(), Is.Base(two, l)}, L.Known{G.Me(), Gr.U(l)}, L.Known{G.Aside(), 0}, L.Known{G.Fail(), 0}, L.Known{G.Wish(), 0}, L.Known{G.FL(), 0}, L.Known{G.FH(), 0}, L.Known{G.OL(), 0}, L.Known{G.OH(), 0}, L.Known{G.PL(), 0}, L.Known{G.PH(), 0}, L.Known{G.QL(), 0}, L.Known{G.QH(), 0}, L.Known{Pr.Peer.parent_bit(), U32.shln(1, U32.to_nat(Gr.U(k)))}, L.Known{G.Vars(), Gr.U(wn)}]

def vars(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +u: Nat, +wn: Nat, +k: Nat, +vs: Us(), +r: L.Room(vs), h: L.Has.all(Begun(two, l, k, wn), vs)) -> Kn.Vars.hold(Ie.Env.vs(Ik.Begin.env(Gr.U(k), new)), vs, Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])):
  match h:
    case Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, Tuple{+h6, Tuple{+f1, Tuple{+f2, Tuple{+f3, Tuple{+f4, Tuple{+f5, Tuple{+f6, Tuple{+f7, Tuple{+f8, Tuple{+hb, Tuple{+hw, _}}}}}}}}}}}}}}}}:
      +ss = Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])
      (Ip.free(vs, ss, G.J(), r, {==}), (Ip.free(vs, ss, G.T2(), r, {==}), (Ip.free(vs, ss, G.U0(), r, {==}), (Ip.sym(vs, ss, G.Vars(), 21, Gr.U(wn), hw, {==}),
        (Ip.num(vs, ss, G.On(), 1, h1), (Ip.sym(vs, ss, G.Base(), 1, Is.Base(two, l), h2, {==}), (Ip.sym(vs, ss, G.Me(), 3, Gr.U(l), h3, {==}), (Ip.num(vs, ss, G.Aside(), 0, h4), (Ip.num(vs, ss, G.Fail(), 0, h5), (Ip.num(vs, ss, G.Wish(), 0, h6),
          (Ip.num(vs, ss, G.FL(), 0, f1), (Ip.num(vs, ss, G.FH(), 0, f2), (Ip.num(vs, ss, G.OL(), 0, f3), (Ip.num(vs, ss, G.OH(), 0, f4), (Ip.num(vs, ss, G.PL(), 0, f5), (Ip.num(vs, ss, G.PH(), 0, f6), (Ip.num(vs, ss, G.QL(), 0, f7), (Ip.num(vs, ss, G.QH(), 0, f8),
            (Ip.num(vs, ss, Pr.Peer.parent_bit(), U32.shln(1, U32.to_nat(Gr.U(k))), hb), (Ip.free(vs, ss, G.Rel(), r, {==}), (Ip.free(vs, ss, Ma.Two(), r, {==}), (Ip.free(vs, ss, G.Bank(), r, {==}), (Ip.free(vs, ss, Ma.Run(), r, {==}), (Ip.free(vs, ss, G.Stage(), r, {==}), (Ip.free(vs, ss, G.Fc(), r, {==}), (Ip.free(vs, ss, G.Ripe(), r, {==}), (Ip.free(vs, ss, G.T(), r, {==}), Unit{})))))))))))))))))))))))))))

# How many boards it looks at
# ---------------------------

def least(few: Bool, +a: Nat, +c: Nat, +e: {Nat.is_lt(c, a) == few : Bool}) -> {Gr.U(Nat.min(a, c)) == Bool.pick(U32, few, Gr.U(c), Gr.U(a)) : U32}:
  match few:
    case True{}:
      Equal.cong(Nat, U32, x => Gr.U(x), Nat.min(a, c), c, Wb.min.right(c, a, K.le.trans(c, 1n+c, a, K.le.succ(c, c, K.le.refl(c)), K.lt.le(c, a, e))))
    case False{}:
      Equal.cong(Nat, U32, x => Gr.U(x), Nat.min(a, c), a, Wb.min.left(a, c, K.lt.not(c, a, e)))

def few.rule(few: Bool, +x: U32, +z: U32, +h: {U32.is_lt(x, z) == few : Bool}) -> Is.Gives(Sh.Bin.lt{}, U32.add(U32.add(x, 0), 0), U32.add(U32.add(z, 0), 0), U32.add(0, Bool.pick(U32, few, 1, 0))):
  match few:
    case True{}:
      Is.rule(Sh.Bin.lt{}, x, z, 1, U32.add(U32.add(x, 0), 0), U32.add(U32.add(z, 0), 0), 1, Is.sym(x), Is.sym(z), {==}, Equal.cong(Bool, Mu(), q => Some{Me.Bit(q)}, U32.is_lt(x, z), True{}, h))
    case False{}:
      Is.rule(Sh.Bin.lt{}, x, z, 0, U32.add(U32.add(x, 0), 0), U32.add(U32.add(z, 0), 0), 0, Is.sym(x), Is.sym(z), {==}, Equal.cong(Bool, Mu(), q => Some{Me.Bit(q)}, U32.is_lt(x, z), False{}, h))

def side.of(+c: U32, +new: Bool, +few: Bool, +m: Mm.Buffers, +ss: Us(), +q: Is.Gives(Sh.Bin.lt{}, U32.add(Kn.Sum([21], ss), 0), U32.add(Kn.Sum([20], ss), 0), U32.add(0, Bool.pick(U32, few, 1, 0))), h: Kn.Side.holds(Ik.Side(c, True{}, new), m, ss)) -> Kn.Side.holds(Ik.Begin.side(c, new, few), m, ss):
  match h:
    case Tuple{+a, Tuple{+rs, +ws}}:
      (a, ((q, rs), ws))

def side(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +u: Nat, +wn: Nat, +c: U32, +few: Bool, +m: Mm.Buffers, +g: {Me.Read(m, 3, 4) == Some{Gr.U(two)} : Mu()}, +l0: {U32.is_ne(Gr.U(l), 0) == True{} : Bool}, +h: Is.Fit(two, l, b, new, True{}, e, ep, y, pa, ck, br), +q: {U32.is_lt(Gr.U(wn), Gr.U(u)) == few : Bool}) -> Kn.Side.holds(Ik.Begin.side(c, new, few), m, Is.Syms(two, l, b, new, True{}, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])):
  side.of(c, new, few, m, Is.Syms(two, l, b, new, True{}, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)]), few.rule(few, Gr.U(wn), Gr.U(u), q), Is.side(two, l, b, new, True{}, e, ep, y, pa, ck, br, c, [Gr.U(u), Gr.U(wn)], m, g, l0, h))

# The words of the first lane are not its own
def big(+two: Nat, +l: Nat, +l1: Li.Le(1n, l)) -> Li.Le(Nat.add(256n, Nat.mul(32n, two)), Nat.mul(l, Sl.Slice.size(two))):
  Li.le([Nat.mul(l, Sl.Slice.size(two)), Nat.mul(32n, two)], [Li.Two{Li.E.a{Li.E.a{Li.E.k{256n}, Li.E.v{1n}}, Li.E.k{0n}}, Li.E.v{0n}}], Li.E.a{Li.E.k{256n}, Li.E.v{1n}}, Li.E.v{0n}, (Cst.mul.le(1n, l, Sl.Slice.size(two), l1), Unit{}), {==})

def far.links(b: Bool, +two: Nat, +l: Nat, +q: Nat, +lk: {Gr.U(q) == Is.Base(two, l) : U32}, +h: Li.Le(Nat.add(256n, Nat.mul(32n, two)), q), +f: Pc.Fits(Nat.add(Nat.add(q, Sl.Slice.links(two)), 128n))) -> Yes(Kn.Apart.all(U32.add(Is.Base(two, l), U32.add(Is.Rel(two), 0)), U32.add(Is.Base(two, l), U32.add(Is.Rel(two), U32.add(Me.Bit(b), U32.add(U32.sub(0, Is.Base(two, l)), 0)))), 128n, 83n)):
  match b:
    case True{}:
      %lk : Yes(Kn.Apart.all(U32.add(_, U32.add(Is.Rel(two), 0)), U32.add(_, U32.add(Is.Rel(two), U32.add(1, U32.add(U32.sub(0, _), 0)))), 128n, 83n))
      %Gr.eq([q, Sl.Slice.links(two)], Nil{}, {Gr.G.a{Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Gr.G.k{0}} : Gr.G}, {Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{0}}} : Gr.G}, {==}) : Yes(Kn.Apart.all(_, U32.add(Gr.U(q), U32.add(Is.Rel(two), U32.add(1, U32.add(U32.sub(0, Gr.U(q)), 0)))), 128n, 83n))
      %Gr.eq([q, Sl.Slice.links(two)], Nil{}, {Gr.G.a{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Gr.G.k{0}} : Gr.G}, {Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.a{Gr.G.k{1}, Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{0}}}}} : Gr.G}, {==}) : Yes(Kn.Apart.all(U32.add(Gr.U(Nat.add(q, Sl.Slice.links(two))), 0), _, 128n, 83n))
      Ia.behind(128n, 83n, Nat.add(q, Sl.Slice.links(two)), Nat.add(1n, Sl.Slice.links(two)), Li.le([q, Nat.mul(32n, two)], [Li.Two{Li.E.a{Li.E.k{256n}, Li.E.v{1n}}, Li.E.v{0n}}], Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, Li.E.k{83n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, (h, Unit{}), {==}), Ka.fits.less(Nat.add(Nat.add(q, Sl.Slice.links(two)), 128n), Nat.add(Nat.add(q, Sl.Slice.links(two)), 128n), f, Li.le([q, Nat.mul(32n, two)], Nil{}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, Li.E.k{128n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, Li.E.k{128n}}, Unit{}, {==})))
    case False{}:
      %lk : Yes(Kn.Apart.all(U32.add(_, U32.add(Is.Rel(two), 0)), U32.add(_, U32.add(Is.Rel(two), U32.add(0, U32.add(U32.sub(0, _), 0)))), 128n, 83n))
      %Gr.eq([q, Sl.Slice.links(two)], Nil{}, {Gr.G.a{Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Gr.G.k{0}} : Gr.G}, {Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{0}}} : Gr.G}, {==}) : Yes(Kn.Apart.all(_, U32.add(Gr.U(q), U32.add(Is.Rel(two), U32.add(0, U32.add(U32.sub(0, Gr.U(q)), 0)))), 128n, 83n))
      %Gr.eq([q, Sl.Slice.links(two)], Nil{}, {Gr.G.a{Gr.G.n{Li.E.a{Li.E.k{0n}, Li.E.v{1n}}}, Gr.G.k{0}} : Gr.G}, {Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.a{Gr.G.k{0}, Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{0}}}}} : Gr.G}, {==}) : Yes(Kn.Apart.all(U32.add(Gr.U(Nat.add(q, Sl.Slice.links(two))), 0), _, 128n, 83n))
      Ia.behind(128n, 83n, Nat.add(q, Sl.Slice.links(two)), Nat.add(0n, Sl.Slice.links(two)), Li.le([q, Nat.mul(32n, two)], [Li.Two{Li.E.a{Li.E.k{256n}, Li.E.v{1n}}, Li.E.v{0n}}], Li.E.a{Li.E.a{Li.E.k{0n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, Li.E.k{83n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, (h, Unit{}), {==}), Ka.fits.less(Nat.add(Nat.add(q, Sl.Slice.links(two)), 128n), Nat.add(Nat.add(q, Sl.Slice.links(two)), 128n), f, Li.le([q, Nat.mul(32n, two)], Nil{}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, Li.E.k{128n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, Li.E.k{128n}}, Unit{}, {==})))

def far.own(b: Bool, +two: Nat, +l: Nat, +q: Nat, +lk: {Gr.U(q) == Is.Base(two, l) : U32}, +h: Li.Le(Nat.add(256n, Nat.mul(32n, two)), q), +f: Pc.Fits(Nat.add(Nat.add(q, Sl.Slice.links(two)), 128n))) -> Yes(Kn.Apart.all(U32.add(Is.Base(two, l), 0), U32.add(Is.Base(two, l), U32.add(Is.Rel(two), U32.add(Me.Bit(b), U32.add(U32.sub(0, Is.Base(two, l)), 0)))), 128n, 83n)):
  match b:
    case True{}:
      %lk : Yes(Kn.Apart.all(U32.add(_, 0), U32.add(_, U32.add(Is.Rel(two), U32.add(1, U32.add(U32.sub(0, _), 0)))), 128n, 83n))
      %Gr.eq([q, Sl.Slice.links(two)], Nil{}, {Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{0}} : Gr.G}, {Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{0}} : Gr.G}, {==}) : Yes(Kn.Apart.all(_, U32.add(Gr.U(q), U32.add(Is.Rel(two), U32.add(1, U32.add(U32.sub(0, Gr.U(q)), 0)))), 128n, 83n))
      %Gr.eq([q, Sl.Slice.links(two)], Nil{}, {Gr.G.a{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Gr.G.k{0}} : Gr.G}, {Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.a{Gr.G.k{1}, Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{0}}}}} : Gr.G}, {==}) : Yes(Kn.Apart.all(U32.add(Gr.U(q), 0), _, 128n, 83n))
      Ia.behind(128n, 83n, q, Nat.add(1n, Sl.Slice.links(two)), Li.le([q, Nat.mul(32n, two)], [Li.Two{Li.E.a{Li.E.k{256n}, Li.E.v{1n}}, Li.E.v{0n}}], Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, Li.E.k{83n}}, Li.E.v{0n}, (h, Unit{}), {==}), Ka.fits.less(Nat.add(q, 128n), Nat.add(Nat.add(q, Sl.Slice.links(two)), 128n), f, Li.le([q, Nat.mul(32n, two)], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.k{128n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, Li.E.k{128n}}, Unit{}, {==})))
    case False{}:
      %lk : Yes(Kn.Apart.all(U32.add(_, 0), U32.add(_, U32.add(Is.Rel(two), U32.add(0, U32.add(U32.sub(0, _), 0)))), 128n, 83n))
      %Gr.eq([q, Sl.Slice.links(two)], Nil{}, {Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{0}} : Gr.G}, {Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{0}} : Gr.G}, {==}) : Yes(Kn.Apart.all(_, U32.add(Gr.U(q), U32.add(Is.Rel(two), U32.add(0, U32.add(U32.sub(0, Gr.U(q)), 0)))), 128n, 83n))
      %Gr.eq([q, Sl.Slice.links(two)], Nil{}, {Gr.G.a{Gr.G.n{Li.E.a{Li.E.k{0n}, Li.E.v{1n}}}, Gr.G.k{0}} : Gr.G}, {Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.a{Gr.G.k{0}, Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{0}}}}} : Gr.G}, {==}) : Yes(Kn.Apart.all(U32.add(Gr.U(q), 0), _, 128n, 83n))
      Ia.behind(128n, 83n, q, Nat.add(0n, Sl.Slice.links(two)), Li.le([q, Nat.mul(32n, two)], [Li.Two{Li.E.a{Li.E.k{256n}, Li.E.v{1n}}, Li.E.v{0n}}], Li.E.a{Li.E.a{Li.E.k{0n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, Li.E.k{83n}}, Li.E.v{0n}, (h, Unit{}), {==}), Ka.fits.less(Nat.add(q, 128n), Nat.add(Nat.add(q, Sl.Slice.links(two)), 128n), f, Li.le([q, Nat.mul(32n, two)], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.k{128n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, Li.E.k{128n}}, Unit{}, {==})))

def fars(+two: Nat, +l: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +u: Nat, +wn: Nat, h: Is.Fit(two, l, b, new, asks, e, ep, y, pa, ck, br)) -> Kn.Fars.hold(Ik.Begin.fars(), Is.Syms(two, l, b, new, asks, e, ep, y, pa, ck, br, [Gr.U(u), Gr.U(wn)])):
  match h:
    case Tuple{Tuple{+l1, +lt}, Tuple{+fi, more}}:
      +s = {Nat.mul(l, Sl.Slice.size(two)) : Nat}
      +f = Ia.room(two, l, fi, lt)
      +g = big(two, l, l1)
      (far.links(b, two, l, s, {==}, g, f), (far.own(b, two, l, s, {==}, g, f), (Ia.fars.own(two, l, f), (Ia.fars.board(two, l, b, f), Unit{}))))
