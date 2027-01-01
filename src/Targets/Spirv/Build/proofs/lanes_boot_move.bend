# A place of the start stays between two dispatches
# =================================================
#
# LAW move: Move.law of ./lanes_boot_laws.bend. Near says which words of control stay from v to u. The registers of the start are 8 to 28 (Good of ./lanes_boot_runs.bend),
# so their words are among them, but for the words 34 and 38: those follow the pages of the memory and of the arrays, and so do the registers 17 and 19.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/state.bend as St
import ./lanes_state.bend as S
import ../../Machine/proofs/group.bend as Sl
import ../../Link/proofs/boot_line.bend as Ln
import ./lanes_boot_steps.bend as Bs
import ./lanes_boot_marks.bend as Mk
import ./lanes_boot_runs.bend as Ru
import ./lanes_hops_good.bend as Hg
import ./lanes_boots.bend as B
import ./lanes_done_grow.bend as Dg
import ./lanes_sees.bend as Se
import ./lanes_control_zero.bend as Ze
import ./lanes_boot_keep.bend as Ke
import ../../Machine/group.bend as G
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../Link/proofs/block.bend as Bl
import ../../Machine/proofs/host/low.bend as Lo
import ./lanes_x2.bend as X
import ./lanes_boot_laws.bend as Bw
import ./lanes_boot_line.bend as Li
import ./lanes_done_turn.bend as Dt
import ../../Machine/proofs/writes.bend as Wr
import ./lanes_solo.bend as So
import ./lanes_x2_one.bend as O
import ../../Model/impl.bend as Sv
import ../../Code/impl.bend as Cd
import ../../Link/proofs/boot.bend as Bt

def Mu() -> Data:
  Maybe<&2, U32>

# a word that both have
def both.if(t: Bool, +p: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +o: Nat, +k: Nat, e: {Nat.is_eq(k, p) == t : Bool}, +lt: Gc.Lt(k, 1n+p), +hd: {Me.Read(v, 0, Gr.U(Nat.add(o, p))) == Me.Read(u, 0, Gr.U(Nat.add(o, p))) : Mu()},
  rec: Gc.Lt(k, p) -> {Me.Read(v, 0, Gr.U(Nat.add(o, k))) == Me.Read(u, 0, Gr.U(Nat.add(o, k))) : Mu()}) -> {Me.Read(v, 0, Gr.U(Nat.add(o, k))) == Me.Read(u, 0, Gr.U(Nat.add(o, k))) : Mu()}:
  match t e:
    case True{} e0:
      (%Equal.sym(Nat, k, p, K.eq.nat(k, p, e0)) : {Me.Read(v, 0, Gr.U(Nat.add(o, _))) == Me.Read(u, 0, Gr.U(Nat.add(o, _))) : Mu()}; hd)
    case False{} e0:
      rec(K.lt.before(k, p, lt, e0))

def both.at(n: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +o: Nat, +k: Nat, lt: Gc.Lt(k, n), h: S.Words.both(n, v, 0, o, u, 0, o)) -> {Me.Read(v, 0, Gr.U(Nat.add(o, k))) == Me.Read(u, 0, Gr.U(Nat.add(o, k))) : Mu()}:
  match n lt h:
    case 0n lt0 _:
      K.lt.zero({Me.Read(v, 0, Gr.U(Nat.add(o, k))) == Me.Read(u, 0, Gr.U(Nat.add(o, k))) : Mu()}, k, lt0)
    case 1n+(+p) lt0 h0:
      (+hd, +tl) = h0
      both.if(Nat.is_eq(k, p), p, v, u, o, k, {==}, lt0, hd, l => both.at(p, v, u, o, k, l, tl))


# The words that stay
# -------------------

# the words of the registers of the start that Near keeps as they are
def Kept(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(S.Words.both(18n, v, 0, 16n, u, 0, 16n), Gc.And(S.Words.both(3n, v, 0, 35n, u, 0, 35n), Gc.And(S.Words.both(7n, v, 0, 39n, u, 0, 39n), S.Words.both(Nat.sub(Sl.Slice.links(two), 50n), v, 0, 50n, u, 0, 50n))))

def Same(+v: Mm.Buffers, +u: Mm.Buffers, +j: U32) -> Data:
  {Me.Read(v, 0, j) == Me.Read(u, 0, j) : Mu()}

def holds(+v: Mm.Buffers, +u: Mm.Buffers, +j: U32, +lo: U32, +hi: U32, +a: Same(v, u, j), +b: Same(v, u, U32.add(j, 1)), h: W.Holds(v, 0, j, lo, hi)) -> W.Holds(u, 0, j, lo, hi):
  (+h0, +h1) = h
  (Equal.trans(Mu(), Me.Read(u, 0, j), Me.Read(v, 0, j), Some{lo}, Equal.sym(Mu(), Me.Read(v, 0, j), Me.Read(u, 0, j), a), h0), Equal.trans(Mu(), Me.Read(u, 0, U32.add(j, 1)), Me.Read(v, 0, U32.add(j, 1)), Some{hi}, Equal.sym(Mu(), Me.Read(v, 0, U32.add(j, 1)), Me.Read(u, 0, U32.add(j, 1)), b), h1))

def Reg.n(r: Ln.Reg) -> Nat:
  match r:
    case Ln.Reg{+i, _, _}:
      i

def Reg.lo(r: Ln.Reg) -> U32:
  match r:
    case Ln.Reg{_, +lo, _}:
      lo

def Reg.hi(r: Ln.Reg) -> U32:
  match r:
    case Ln.Reg{_, _, +hi}:
      hi

# a word of a count of pages: the same, or all the pages, as many as before
def word.page(+v: Mm.Buffers, +u: Mm.Buffers, +j: U32, +c: U32, +q: U32, +sv: {W.Size(v, c) == Some{U32.mul(q, 16384)} : Mu()}, +lq: {U32.is_lt(q, 65536) == True{} : Bool}, +ss: B.Same.size(v, u, c),
  +hv: {Me.Read(v, 0, j) == Some{q} : Mu()}, h: Gc.Alt({Me.Read(v, 0, j) == Me.Read(u, 0, j) : Mu()}, B.Pages.all(u, j, c))) -> {Me.Read(u, 0, j) == Some{q} : Mu()}:
  match h:
    case Inl{+s}:
      Equal.trans(Mu(), Me.Read(u, 0, j), Me.Read(v, 0, j), Some{q}, Equal.sym(Mu(), Me.Read(v, 0, j), Me.Read(u, 0, j), s), hv)
    case Inr{+a}:
      (+y, (+cy, (+ly, +sy))) = a
      +e = {K.some.inj(U32, U32.mul(q, 16384), U32.mul(y, 16384), Equal.trans(Mu(), Some{U32.mul(q, 16384)}, W.Size(u, c), Some{U32.mul(y, 16384)}, Equal.trans(Mu(), Some{U32.mul(q, 16384)}, W.Size(v, c), W.Size(u, c), Equal.sym(Mu(), W.Size(v, c), Some{U32.mul(q, 16384)}, sv), Equal.sym(Mu(), W.Size(u, c), W.Size(v, c), ss)), sy)) : {U32.mul(q, 16384) == U32.mul(y, 16384) : U32}}
      (%Equal.sym(U32, q, y, Dg.same.page(q, y, lq, ly, e)) : {Me.Read(u, 0, j) == Some{_} : Mu()}; cy)

def memory.alt(+v: Mm.Buffers, +u: Mm.Buffers, h: B.Memory.pages(Unit, v, u)) -> Gc.Alt({Me.Read(v, 0, 34) == Me.Read(u, 0, 34) : Mu()}, B.Pages.all(u, 34, 1)):
  match h:
    case Inl{+a}:
      Inr{a}
    case Inr{+b}:
      (+s, _) = b
      Inl{s}

# the words of the counts that the pages say
def Counts(+v: Mm.Buffers, +u: Mm.Buffers, +q1: U32, +q2: U32) -> Data:
  Gc.And(Gc.And(Gc.And({W.Size(v, 1) == Some{U32.mul(q1, 16384)} : Mu()}, {U32.is_lt(q1, 65536) == True{} : Bool}), Gc.And(B.Same.size(v, u, 1), B.Memory.pages(Unit, v, u))),
    Gc.And(Gc.And({W.Size(v, 2) == Some{U32.mul(q2, 16384)} : Mu()}, {U32.is_lt(q2, 65536) == True{} : Bool}), Gc.And(B.Same.size(v, u, 2), B.Pages.near(v, u, 38, 2))))

def count.one(+v: Mm.Buffers, +u: Mm.Buffers, +q1: U32, +q2: U32, cs: Counts(v, u, q1, q2), +hv: {Me.Read(v, 0, 34) == Some{q1} : Mu()}) -> {Me.Read(u, 0, 34) == Some{q1} : Mu()}:
  ((((+s1, +l1), (+ss1, +mp)), _)) = cs
  word.page(v, u, 34, 1, q1, s1, l1, ss1, hv, memory.alt(v, u, mp))

def count.two(+v: Mm.Buffers, +u: Mm.Buffers, +q1: U32, +q2: U32, cs: Counts(v, u, q1, q2), +hv: {Me.Read(v, 0, 38) == Some{q2} : Mu()}) -> {Me.Read(u, 0, 38) == Some{q2} : Mu()}:
  (_, ((+s2, +l2), (+ss2, +pn))) = cs
  word.page(v, u, 38, 2, q2, s2, l2, ss2, hv, pn)

# a register of the page count: the word of the count follows the pages, its high word stays
def pages.reg(+v: Mm.Buffers, +u: Mm.Buffers, +j: U32, +q: U32, +lo: U32, +hi: U32, +e: {Ln.Reg{0n, q, 0} == Ln.Reg{0n, lo, hi} : Ln.Reg}, +b: Same(v, u, U32.add(j, 1)), h: W.Holds(v, 0, j, lo, hi),
  k: Hp.Ex(Unit, _ => {Me.Read(v, 0, j) == Some{q} : Mu()}) -> {Me.Read(u, 0, j) == Some{q} : Mu()}) -> W.Holds(u, 0, j, lo, hi):
  (+h0, +h1) = h
  +el = {Equal.cong(Ln.Reg, U32, r => Reg.lo(r), Ln.Reg{0n, q, 0}, Ln.Reg{0n, lo, hi}, e) : {q == lo : U32}}
  +hv = {(%Equal.sym(U32, q, lo, el) : {Me.Read(v, 0, j) == Some{_} : Mu()}; h0) : {Me.Read(v, 0, j) == Some{q} : Mu()}}
  ((%el : {Me.Read(u, 0, j) == Some{_} : Mu()}; k((Unit{}, hv))), Equal.trans(Mu(), Me.Read(u, 0, U32.add(j, 1)), Me.Read(v, 0, U32.add(j, 1)), Some{hi}, Equal.sym(Mu(), Me.Read(v, 0, U32.add(j, 1)), Me.Read(u, 0, U32.add(j, 1)), b), h1))

# a register of the start stays
def reg.one(+lo: U32, +hi: U32, +q1: U32, +q2: U32, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, ks: Kept(two, v, u), +cs: Counts(v, u, q1, q2), i: Nat, e: {Ru.Norm.one(i, lo, hi, q1, q2) == Ln.Reg{i, lo, hi} : Ln.Reg},
  h: Mk.Says(Bs.Is.loose(i), v, i, lo, hi)) -> Mk.Says(Bs.Is.loose(i), u, i, lo, hi):
  (+w16, (+w35, (+w39, +w50))) = ks
  match i e h:
    case 0n e1 h1:
      K.ff(Mk.Says(Bs.Is.loose(0n), u, 0n, lo, hi), Equal.cong(Ln.Reg, Bool, r => Nat.is_eq(Reg.n(r), 0n), Ln.Reg{1n, lo, hi}, Ln.Reg{0n, lo, hi}, e1))
    case 1n+(+p0) e1 h1:
      match p0 e1 h1:
        case 0n e2 h2:
          K.ff(Mk.Says(Bs.Is.loose(1n), u, 1n, lo, hi), Equal.cong(Ln.Reg, Bool, r => Nat.is_eq(Reg.n(r), 1n), Ln.Reg{2n, lo, hi}, Ln.Reg{1n, lo, hi}, e2))
        case 1n+(+p1) e2 h2:
          match p1 e2 h2:
            case 0n e3 h3:
              K.ff(Mk.Says(Bs.Is.loose(2n), u, 2n, lo, hi), Equal.cong(Ln.Reg, Bool, r => Nat.is_eq(Reg.n(r), 2n), Ln.Reg{3n, lo, hi}, Ln.Reg{2n, lo, hi}, e3))
            case 1n+(+p2) e3 h3:
              match p2 e3 h3:
                case 0n e4 h4:
                  K.ff(Mk.Says(Bs.Is.loose(3n), u, 3n, lo, hi), Equal.cong(Ln.Reg, Bool, r => Nat.is_eq(Reg.n(r), 3n), Ln.Reg{4n, lo, hi}, Ln.Reg{3n, lo, hi}, e4))
                case 1n+(+p3) e4 h4:
                  match p3 e4 h4:
                    case 0n e5 h5:
                      K.ff(Mk.Says(Bs.Is.loose(4n), u, 4n, lo, hi), Equal.cong(Ln.Reg, Bool, r => Nat.is_eq(Reg.n(r), 4n), Ln.Reg{5n, lo, hi}, Ln.Reg{4n, lo, hi}, e5))
                    case 1n+(+p4) e5 h5:
                      match p4 e5 h5:
                        case 0n e6 h6:
                          K.ff(Mk.Says(Bs.Is.loose(5n), u, 5n, lo, hi), Equal.cong(Ln.Reg, Bool, r => Nat.is_eq(Reg.n(r), 5n), Ln.Reg{6n, lo, hi}, Ln.Reg{5n, lo, hi}, e6))
                        case 1n+(+p5) e6 h6:
                          match p5 e6 h6:
                            case 0n e7 h7:
                              K.ff(Mk.Says(Bs.Is.loose(6n), u, 6n, lo, hi), Equal.cong(Ln.Reg, Bool, r => Nat.is_eq(Reg.n(r), 6n), Ln.Reg{7n, lo, hi}, Ln.Reg{6n, lo, hi}, e7))
                            case 1n+(+p6) e7 h7:
                              match p6 e7 h7:
                                case 0n e8 h8:
                                  K.ff(Mk.Says(Bs.Is.loose(7n), u, 7n, lo, hi), Equal.cong(Ln.Reg, Bool, r => Nat.is_eq(Reg.n(r), 7n), Ln.Reg{8n, lo, hi}, Ln.Reg{7n, lo, hi}, e8))
                                case 1n+(+p7) e8 h8:
                                  match p7 e8 h8:
                                    case 0n e9 h9:
                                      holds(v, u, St.At(8n), lo, hi, both.at(18n, v, u, 16n, 0n, {==}, w16), both.at(18n, v, u, 16n, 1n, {==}, w16), h9)
                                    case 1n+(+p8) e9 h9:
                                      match p8 e9 h9:
                                        case 0n e10 h10:
                                          holds(v, u, St.At(9n), lo, hi, both.at(18n, v, u, 16n, 2n, {==}, w16), both.at(18n, v, u, 16n, 3n, {==}, w16), h10)
                                        case 1n+(+p9) e10 h10:
                                          match p9 e10 h10:
                                            case 0n e11 h11:
                                              holds(v, u, St.At(10n), lo, hi, both.at(18n, v, u, 16n, 4n, {==}, w16), both.at(18n, v, u, 16n, 5n, {==}, w16), h11)
                                            case 1n+(+p10) e11 h11:
                                              match p10 e11 h11:
                                                case 0n e12 h12:
                                                  holds(v, u, St.At(11n), lo, hi, both.at(18n, v, u, 16n, 6n, {==}, w16), both.at(18n, v, u, 16n, 7n, {==}, w16), h12)
                                                case 1n+(+p11) e12 h12:
                                                  match p11 e12 h12:
                                                    case 0n e13 h13:
                                                      holds(v, u, St.At(12n), lo, hi, both.at(18n, v, u, 16n, 8n, {==}, w16), both.at(18n, v, u, 16n, 9n, {==}, w16), h13)
                                                    case 1n+(+p12) e13 h13:
                                                      match p12 e13 h13:
                                                        case 0n e14 h14:
                                                          holds(v, u, St.At(13n), lo, hi, both.at(18n, v, u, 16n, 10n, {==}, w16), both.at(18n, v, u, 16n, 11n, {==}, w16), h14)
                                                        case 1n+(+p13) e14 h14:
                                                          match p13 e14 h14:
                                                            case 0n e15 h15:
                                                              holds(v, u, St.At(14n), lo, hi, both.at(18n, v, u, 16n, 12n, {==}, w16), both.at(18n, v, u, 16n, 13n, {==}, w16), h15)
                                                            case 1n+(+p14) e15 h15:
                                                              match p14 e15 h15:
                                                                case 0n e16 h16:
                                                                  holds(v, u, St.At(15n), lo, hi, both.at(18n, v, u, 16n, 14n, {==}, w16), both.at(18n, v, u, 16n, 15n, {==}, w16), h16)
                                                                case 1n+(+p15) e16 h16:
                                                                  match p15 e16 h16:
                                                                    case 0n e17 h17:
                                                                      holds(v, u, St.At(16n), lo, hi, both.at(18n, v, u, 16n, 16n, {==}, w16), both.at(18n, v, u, 16n, 17n, {==}, w16), h17)
                                                                    case 1n+(+p16) e17 h17:
                                                                      match p16 e17 h17:
                                                                        case 0n e18 h18:
                                                                          pages.reg(v, u, St.At(17n), q1, lo, hi, Equal.cong(Ln.Reg, Ln.Reg, r => Ln.Reg{0n, Reg.lo(r), Reg.hi(r)}, Ln.Reg{17n, q1, 0}, Ln.Reg{17n, lo, hi}, e18), both.at(3n, v, u, 35n, 0n, {==}, w35), h18, x => count.one(v, u, q1, q2, cs, K.p2.snd(Unit, {Me.Read(v, 0, 34) == Some{q1} : Mu()}, x)))
                                                                        case 1n+(+p17) e18 h18:
                                                                          match p17 e18 h18:
                                                                            case 0n e19 h19:
                                                                              holds(v, u, St.At(18n), lo, hi, both.at(3n, v, u, 35n, 1n, {==}, w35), both.at(3n, v, u, 35n, 2n, {==}, w35), h19)
                                                                            case 1n+(+p18) e19 h19:
                                                                              match p18 e19 h19:
                                                                                case 0n e20 h20:
                                                                                  pages.reg(v, u, St.At(19n), q2, lo, hi, Equal.cong(Ln.Reg, Ln.Reg, r => Ln.Reg{0n, Reg.lo(r), Reg.hi(r)}, Ln.Reg{19n, q2, 0}, Ln.Reg{19n, lo, hi}, e20), both.at(7n, v, u, 39n, 0n, {==}, w39), h20, x => count.two(v, u, q1, q2, cs, K.p2.snd(Unit, {Me.Read(v, 0, 38) == Some{q2} : Mu()}, x)))
                                                                                case 1n+(+p19) e20 h20:
                                                                                  match p19 e20 h20:
                                                                                    case 0n e21 h21:
                                                                                      holds(v, u, St.At(20n), lo, hi, both.at(7n, v, u, 39n, 1n, {==}, w39), both.at(7n, v, u, 39n, 2n, {==}, w39), h21)
                                                                                    case 1n+(+p20) e21 h21:
                                                                                      match p20 e21 h21:
                                                                                        case 0n e22 h22:
                                                                                          holds(v, u, St.At(21n), lo, hi, both.at(7n, v, u, 39n, 3n, {==}, w39), both.at(7n, v, u, 39n, 4n, {==}, w39), h22)
                                                                                        case 1n+(+p21) e22 h22:
                                                                                          match p21 e22 h22:
                                                                                            case 0n e23 h23:
                                                                                              holds(v, u, St.At(22n), lo, hi, both.at(7n, v, u, 39n, 5n, {==}, w39), both.at(7n, v, u, 39n, 6n, {==}, w39), h23)
                                                                                            case 1n+(+p22) e23 h23:
                                                                                              match p22 e23 h23:
                                                                                                case 0n e24 h24:
                                                                                                  Unit{}
                                                                                                case 1n+(+p23) e24 h24:
                                                                                                  match p23 e24 h24:
                                                                                                    case 0n e25 h25:
                                                                                                      Unit{}
                                                                                                    case 1n+(+p24) e25 h25:
                                                                                                      match p24 e25 h25:
                                                                                                        case 0n e26 h26:
                                                                                                          holds(v, u, St.At(25n), lo, hi, both.at(Nat.sub(Sl.Slice.links(two), 50n), v, u, 50n, 0n, {==}, w50), both.at(Nat.sub(Sl.Slice.links(two), 50n), v, u, 50n, 1n, {==}, w50), h26)
                                                                                                        case 1n+(+p25) e26 h26:
                                                                                                          match p25 e26 h26:
                                                                                                            case 0n e27 h27:
                                                                                                              holds(v, u, St.At(26n), lo, hi, both.at(Nat.sub(Sl.Slice.links(two), 50n), v, u, 50n, 2n, {==}, w50), both.at(Nat.sub(Sl.Slice.links(two), 50n), v, u, 50n, 3n, {==}, w50), h27)
                                                                                                            case 1n+(+p26) e27 h27:
                                                                                                              match p26 e27 h27:
                                                                                                                case 0n e28 h28:
                                                                                                                  holds(v, u, St.At(27n), lo, hi, both.at(Nat.sub(Sl.Slice.links(two), 50n), v, u, 50n, 4n, {==}, w50), both.at(Nat.sub(Sl.Slice.links(two), 50n), v, u, 50n, 5n, {==}, w50), h28)
                                                                                                                case 1n+(+p27) e28 h28:
                                                                                                                  match p27 e28 h28:
                                                                                                                    case 0n e29 h29:
                                                                                                                      holds(v, u, St.At(28n), lo, hi, both.at(Nat.sub(Sl.Slice.links(two), 50n), v, u, 50n, 6n, {==}, w50), both.at(Nat.sub(Sl.Slice.links(two), 50n), v, u, 50n, 7n, {==}, w50), h29)
                                                                                                                    case 1n+(+r) e29 _:
                                                                                                                      Empty.absurd(Mk.Says(Bs.Is.loose(29n+r), u, 29n+r, lo, hi), Hg.lt.self(r, (%K.succ.inj(1n+r, r, K.succ.inj(2n+r, 1n+r, K.succ.inj(3n+r, 2n+r, K.succ.inj(4n+r, 3n+r, K.succ.inj(5n+r, 4n+r, K.succ.inj(6n+r, 5n+r, K.succ.inj(7n+r, 6n+r, K.succ.inj(8n+r, 7n+r, K.succ.inj(9n+r, 8n+r, K.succ.inj(10n+r, 9n+r, K.succ.inj(11n+r, 10n+r, K.succ.inj(12n+r, 11n+r, K.succ.inj(13n+r, 12n+r, K.succ.inj(14n+r, 13n+r, K.succ.inj(15n+r, 14n+r, K.succ.inj(16n+r, 15n+r, K.succ.inj(17n+r, 16n+r, K.succ.inj(18n+r, 17n+r, K.succ.inj(19n+r, 18n+r, K.succ.inj(20n+r, 19n+r, K.succ.inj(21n+r, 20n+r, K.succ.inj(22n+r, 21n+r, K.succ.inj(23n+r, 22n+r, K.succ.inj(24n+r, 23n+r, K.succ.inj(25n+r, 24n+r, K.succ.inj(26n+r, 25n+r, K.succ.inj(27n+r, 26n+r, K.succ.inj(28n+r, 27n+r, K.succ.inj(29n+r, 28n+r, Equal.cong(Ln.Reg, Nat, x => Reg.n(x), Ln.Reg{30n+r, lo, hi}, Ln.Reg{29n+r, lo, hi}, e29)))))))))))))))))))))))))))))) : {Nat.is_lt(r, _) == True{} : Bool}; K.lt.next(r))))

def Hd(xs: List<&2, Ln.Reg>) -> Ln.Reg:
  match xs:
    case Nil{}:
      Ln.Reg{0n, 0, 0}
    case Con{+x, _}:
      x

def Tl(xs: List<&2, Ln.Reg>) -> List<&2, Ln.Reg>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, +r}:
      r

# all the registers stay
def regs.move(rs: List<&2, Ln.Reg>, +q1: U32, +q2: U32, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +ks: Kept(two, v, u), +cs: Counts(v, u, q1, q2), g: {Ru.Norm(rs, q1, q2) == rs : List<&2, Ln.Reg>}, r: Bs.Regs(rs, v)) -> Bs.Regs(rs, u):
  match rs g r:
    case Nil{} _ _:
      Unit{}
    case Con{Ln.Reg{+i, +lo, +hi}, +rest} +g0 Tuple{Tuple{+fi, Tuple{+gi, +sy}}, +t}:
      +hd = {Equal.cong(List<&2, Ln.Reg>, Ln.Reg, x => Hd(x), Con{Ru.Norm.one(i, lo, hi, q1, q2), Ru.Norm(rest, q1, q2)}, Con{Ln.Reg{i, lo, hi}, rest}, g0) : {Ru.Norm.one(i, lo, hi, q1, q2) == Ln.Reg{i, lo, hi} : Ln.Reg}}
      +tl = {Equal.cong(List<&2, Ln.Reg>, List<&2, Ln.Reg>, x => Tl(x), Con{Ru.Norm.one(i, lo, hi, q1, q2), Ru.Norm(rest, q1, q2)}, Con{Ln.Reg{i, lo, hi}, rest}, g0) : {Ru.Norm(rest, q1, q2) == rest : List<&2, Ln.Reg>}}
      ((fi, (gi, reg.one(lo, hi, q1, q2, two, v, u, ks, cs, i, hd, sy))), regs.move(rest, q1, q2, two, v, u, ks, cs, tl, t))

# The memory
# ----------

# a word of the memory: the same, or the spare word, which is 0 in the mode of the start
def mem.word(+p: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +mode0: Bs.Nought(S.Link(v, two, G.At.mode())), +b: {Me.Read(v, 1, U32.from_nat(p)) == Some{0} : Mu()},
  m: Gc.Alt({Me.Read(v, 1, Gr.U(p)) == Me.Read(u, 1, Gr.U(p)) : Mu()}, Gc.And(B.Spare.is(v, Gr.U(p)), B.Spare.most(two, v, Me.Read(u, 1, Gr.U(p)))))) -> {Me.Read(u, 1, U32.from_nat(p)) == Some{0} : Mu()}:
  match m:
    case Inl{+s}:
      %Equal.sym(U32, U32.from_nat(p), Gr.U(p), Nm.u32.from(p)) : {Me.Read(u, 1, _) == Some{0} : Mu()}
      +bu = {(%Nm.u32.from(p) : {Me.Read(v, 1, _) == Some{0} : Mu()}; b) : {Me.Read(v, 1, Gr.U(p)) == Some{0} : Mu()}}
      Equal.trans(Mu(), Me.Read(u, 1, Gr.U(p)), Me.Read(v, 1, Gr.U(p)), Some{0}, Equal.sym(Mu(), Me.Read(v, 1, Gr.U(p)), Me.Read(u, 1, Gr.U(p)), s), bu)
    case Inr{Tuple{_, Tuple{+o, Tuple{+lk, +e}}}}:
      %Equal.sym(U32, U32.from_nat(p), Gr.U(p), Nm.u32.from(p)) : {Me.Read(u, 1, _) == Some{0} : Mu()}
      +oz = {(%lk : Bs.Nought(_); mode0) : {o == 0 : U32}}
      (%oz : {Me.Read(u, 1, Gr.U(p)) == Some{U32.from_nat(Se.Cap.of(_))} : Mu()}; e)

def mem.blank(n: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +mode0: Bs.Nought(S.Link(v, two, G.At.mode())), bw: Bs.Blank.words(n, v, 1), mw: B.Memory.words(n, two, v, u)) -> Bs.Blank.words(n, u, 1):
  match n bw mw:
    case 0n _ _:
      Unit{}
    case 1n+(+p) Tuple{+b, +br} Tuple{+m, +mr}:
      (mem.word(p, two, v, u, mode0, b, m), mem.blank(p, two, v, u, mode0, br, mr))

def blank.words(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +n: U32, +nv: U32, +mode0: Bs.Nought(S.Link(v, two, G.At.mode())), +sz: {W.Size(v, 1) == Some{n} : Mu()}, +szv: {W.Size(v, 1) == Some{nv} : Mu()}, bw: Bs.Blank.words(U32.to_nat(nv), v, 1),
  mw: B.Memory.words(U32.to_nat(n), two, v, u)) -> Bs.Blank.words(U32.to_nat(n), u, 1):
  +e = {K.some.inj(U32, nv, n, Equal.trans(Mu(), Some{nv}, W.Size(v, 1), Some{n}, Equal.sym(Mu(), W.Size(v, 1), Some{nv}, szv), sz)) : {nv == n : U32}}
  mem.blank(U32.to_nat(n), two, v, u, mode0, (%e : Bs.Blank.words(U32.to_nat(_), v, 1); bw), mw)

def blank.one(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +mode0: Bs.Nought(S.Link(v, two, G.At.mode())), +wh: Ze.Whole(Mm.Buffers.at(u, 1)), +ss1: B.Same.size(v, u, 1), mn: B.Memory.near(two, v, u), b1: Bs.Blank(v, 1)) -> Bs.Blank(u, 1):
  match mn:
    case Inl{+e1}:
      Ke.blank(v, u, 1, e1, b1)
    case Inr{Tuple{+n, Tuple{+sz, Tuple{_, +mw}}}}:
      (_, (+nv, (+szv, +bw))) = b1
      (wh, (n, (Equal.trans(Mu(), W.Size(u, 1), W.Size(v, 1), Some{n}, ss1, sz), blank.words(two, v, u, n, nv, mode0, sz, szv, bw, mw))))

def Mw(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +k: Nat) -> Data:
  Gc.Alt({Me.Read(v, 1, Gr.U(k)) == Me.Read(u, 1, Gr.U(k)) : Mu()}, Gc.And(B.Spare.is(v, Gr.U(k)), B.Spare.most(two, v, Me.Read(u, 1, Gr.U(k)))))

def mem.if(t: Bool, +p: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +k: Nat, e: {Nat.is_eq(k, p) == t : Bool}, +lt: Gc.Lt(k, 1n+p), +hd: Mw(two, v, u, p), rec: Gc.Lt(k, p) -> Mw(two, v, u, k)) -> Mw(two, v, u, k):
  match t e:
    case True{} e0:
      (%Equal.sym(Nat, k, p, K.eq.nat(k, p, e0)) : Mw(two, v, u, _); hd)
    case False{} e0:
      rec(K.lt.before(k, p, lt, e0))

# a word of the memory that the lane had
def mem.at(n: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +k: Nat, lt: Gc.Lt(k, n), mw: B.Memory.words(n, two, v, u)) ->
  Gc.Alt({Me.Read(v, 1, Gr.U(k)) == Me.Read(u, 1, Gr.U(k)) : Mu()}, Gc.And(B.Spare.is(v, Gr.U(k)), B.Spare.most(two, v, Me.Read(u, 1, Gr.U(k))))):
  match n lt mw:
    case 0n lt0 _:
      K.lt.zero(Gc.Alt({Me.Read(v, 1, Gr.U(k)) == Me.Read(u, 1, Gr.U(k)) : Mu()}, Gc.And(B.Spare.is(v, Gr.U(k)), B.Spare.most(two, v, Me.Read(u, 1, Gr.U(k))))), k, lt0)
    case 1n+(+p) lt0 Tuple{+hd, +tl}:
      mem.if(Nat.is_eq(k, p), p, two, v, u, k, {==}, lt0, hd, l => mem.at(p, two, v, u, k, l, tl))

# Control
# -------

def ctl(+v: Mm.Buffers, +u: Mm.Buffers, +j: U32, +x: U32, +s: Same(v, u, j), h: S.Control.is(v, j, x)) -> S.Control.is(u, j, x):
  Equal.trans(Mu(), Me.Read(u, 0, j), Me.Read(v, 0, j), Some{x}, Equal.sym(Mu(), Me.Read(v, 0, j), Me.Read(u, 0, j), s), h)

def W50(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  S.Words.both(Nat.sub(Sl.Slice.links(two), 50n), v, 0, 50n, u, 0, 50n)

def link.at(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +k: Nat, +lt: Gc.Lt(k, 4n), +w96: S.Words.both(4n, v, 0, Nat.add(Sl.Slice.links(two), 96n), u, 0, Nat.add(Sl.Slice.links(two), 96n)),
  +e: {Nat.add(Nat.add(Sl.Slice.links(two), 96n), k) == Nat.add(Sl.Slice.links(two), i) : Nat}) -> {S.Link(v, two, Gr.U(i)) == S.Link(u, two, Gr.U(i)) : Mu()}:
  +a = {(%e : Same(v, u, Gr.U(_)); both.at(4n, v, u, Nat.add(Sl.Slice.links(two), 96n), k, lt, w96)) : Same(v, u, Gr.U(Nat.add(Sl.Slice.links(two), i)))}
  (%Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i)), Gr.U(Nat.add(Sl.Slice.links(two), i)), Gr.add.nat(Sl.Slice.links(two), i)) : Same(v, u, _); a)

def clear.move(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +lm: {S.Link(v, two, G.At.mode()) == S.Link(u, two, G.At.mode()) : Mu()},
  +w96: S.Words.both(4n, v, 0, Nat.add(Sl.Slice.links(two), 96n), u, 0, Nat.add(Sl.Slice.links(two), 96n)), cl: Bs.Clear(two, v)) -> Bs.Clear(two, u):
  (+n1, (+n2, +n3)) = cl
  +l96 = {link.at(two, v, u, 96n, 0n, {==}, w96, K.add.zero(Nat.add(Sl.Slice.links(two), 96n))) : {S.Link(v, two, Gr.U(96n)) == S.Link(u, two, Gr.U(96n)) : Mu()}}
  +l97 = {link.at(two, v, u, 97n, 1n, {==}, w96, Equal.trans(Nat, Nat.add(Nat.add(Sl.Slice.links(two), 96n), 1n), 1n+Nat.add(Nat.add(Sl.Slice.links(two), 96n), 0n), Nat.add(Sl.Slice.links(two), 97n), K.add.succ(Nat.add(Sl.Slice.links(two), 96n), 0n),
    (%Equal.sym(Nat, Nat.add(Nat.add(Sl.Slice.links(two), 96n), 0n), Nat.add(Sl.Slice.links(two), 96n), K.add.zero(Nat.add(Sl.Slice.links(two), 96n))) : {1n+_ == Nat.add(Sl.Slice.links(two), 97n) : Nat}; Equal.sym(Nat, Nat.add(Sl.Slice.links(two), 97n), 1n+Nat.add(Sl.Slice.links(two), 96n), K.add.succ(Sl.Slice.links(two), 96n))))) : {S.Link(v, two, Gr.U(97n)) == S.Link(u, two, Gr.U(97n)) : Mu()}}
  ((%lm : Bs.Nought(_); n1), ((%l96 : Bs.Nought(_); n2), (%l97 : Bs.Nought(_); n3)))

def big.move(+v: Mm.Buffers, +u: Mm.Buffers, +sz0: B.Same.size(v, u, 0), bi: Lo.Big(v)) -> Lo.Big(u):
  (+n, (+e, +l)) = bi
  (n, (Equal.trans(Mu(), W.Size(u, 0), W.Size(v, 0), Some{n}, sz0, e), l))

def read.same(+v: Mm.Buffers, +u: Mm.Buffers, +c: U32, +j: U32, +x: U32, +e: {Mm.Buffers.at(v, c) == Mm.Buffers.at(u, c) : Maybe<&2, Mm.Buffer>}, +h: {Me.Read(v, c, j) == Some{x} : Mu()}) -> {Me.Read(u, c, j) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(u, c, j), Me.Read(v, c, j), Some{x}, Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), y => Maybe.bind(&2, Mm.Buffer, U32, y, b => Me.Read.of(b, j)), Mm.Buffers.at(u, c), Mm.Buffers.at(v, c), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, c), Mm.Buffers.at(u, c), e)), h)

# the word 128 of the memory, which the count reads
def mem.in(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +n: U32, +mode0: Bs.Nought(S.Link(v, two, G.At.mode())), +sz: {W.Size(v, 1) == Some{n} : Mu()}, mw: B.Memory.words(U32.to_nat(n), two, v, u), +h: {Me.Read(v, 1, 128) == Some{0} : Mu()},
  g: Wr.In(v, 1, 128)) -> {Me.Read(u, 1, 128) == Some{0} : Mu()}:
  (+n2, (+s2, +l2)) = g
  +en = {K.some.inj(U32, n2, n, Equal.trans(Mu(), Some{n2}, W.Size(v, 1), Some{n}, Equal.sym(Mu(), W.Size(v, 1), Some{n2}, s2), sz)) : {n2 == n : U32}}
  +lt = {(%en : {Nat.is_lt(U32.to_nat(128), U32.to_nat(_)) == True{} : Bool}; Q.lt.nat(128, n2, K.and.r(U32.is_lt(128, 1073741824), U32.is_lt(128, n2), l2))) : Gc.Lt(128n, U32.to_nat(n))}
  mem.word(128n, two, v, u, mode0, h, mem.at(U32.to_nat(n), two, v, u, 128n, lt, mw))

def mem.hi(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +mode0: Bs.Nought(S.Link(v, two, G.At.mode())), mn: B.Memory.near(two, v, u), +h: {Me.Read(v, 1, 128) == Some{0} : Mu()}) -> {Me.Read(u, 1, 128) == Some{0} : Mu()}:
  match mn:
    case Inl{+e1}:
      read.same(v, u, 1, 128, 0, e1, h)
    case Inr{Tuple{+n, Tuple{+sz, Tuple{_, +mw}}}}:
      mem.in(two, v, u, n, mode0, sz, mw, h, Dt.some.in(v, 1, 128, 0, h))


# What Near says, in parts
# ------------------------

def Parts(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.And(Same(v, u, 0), Same(v, u, 1)), Gc.And(B.Same.size(v, u, 0), Gc.And(S.Words.both(2n, v, 0, 3n, u, 0, 3n), Gc.And(S.Control.is(u, 5, 0), B.Same.size(v, u, 1))))),
    Gc.And(Kept(two, v, u), Gc.And(Gc.And(B.Memory.pages(Unit, v, u), B.Pages.near(v, u, 38, 2)), Gc.And(Gc.And(S.Words.both(4n, v, 0, Nat.add(Sl.Slice.links(two), 96n), u, 0, Nat.add(Sl.Slice.links(two), 96n)), {S.Link(v, two, G.At.mode()) == S.Link(u, two, G.At.mode()) : Mu()}),
      Gc.And(B.Memory.near(two, v, u), Gc.And({Mm.Buffers.at(v, 2) == Mm.Buffers.at(u, 2) : Maybe<&2, Mm.Buffer>}, Gc.And({Mm.Buffers.at(v, 3) == Mm.Buffers.at(u, 3) : Maybe<&2, Mm.Buffer>}, Gc.And(Ze.Zeros(u), Ze.Whole(Mm.Buffers.at(u, 1))))))))))

def keep.of(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: Gc.Alt({True{} == False{} : Bool}, Gc.And(S.Words.both(2n, v, 0, 3n, u, 0, 3n), Gc.And(S.Control.is(u, 5, 0), B.Same.size(v, u, 1))))) ->
  Gc.And(S.Words.both(2n, v, 0, 3n, u, 0, 3n), Gc.And(S.Control.is(u, 5, 0), B.Same.size(v, u, 1))):
  match h:
    case Inl{+e}:
      K.ft(Gc.And(S.Words.both(2n, v, 0, 3n, u, 0, 3n), Gc.And(S.Control.is(u, 5, 0), B.Same.size(v, u, 1))), e)
    case Inr{+x}:
      x

def parts.keep(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +w0: Same(v, u, 0), +w1: Same(v, u, 1), +sz0: B.Same.size(v, u, 0), +ks: Kept(two, v, u), +mp: B.Memory.pages(Unit, v, u), +pn: B.Pages.near(v, u, 38, 2),
  +w96: S.Words.both(4n, v, 0, Nat.add(Sl.Slice.links(two), 96n), u, 0, Nat.add(Sl.Slice.links(two), 96n)), +lm: {S.Link(v, two, G.At.mode()) == S.Link(u, two, G.At.mode()) : Mu()}, +mn: B.Memory.near(two, v, u),
  +e2: {Mm.Buffers.at(v, 2) == Mm.Buffers.at(u, 2) : Maybe<&2, Mm.Buffer>}, +e3: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(u, 3) : Maybe<&2, Mm.Buffer>}, +zu: Ze.Zeros(u), +wh1u: Ze.Whole(Mm.Buffers.at(u, 1)),
  k: Gc.And(S.Words.both(2n, v, 0, 3n, u, 0, 3n), Gc.And(S.Control.is(u, 5, 0), B.Same.size(v, u, 1)))) -> Parts(two, v, u):
  (+w34, (+c5, +ss1)) = k
  ((((w0, w1), (sz0, (w34, (c5, ss1))))), (ks, ((mp, pn), ((w96, lm), (mn, (e2, (e3, (zu, wh1u))))))))

def parts.of(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, nr: Bw.Near(two, v, u)) -> Parts(two, v, u):
  ((((+w0, +sz0), (+kp, (+ks, ((+mp, +pn), ((+w96, +lm), (+mn, (+e2, +e3))))))), (+zu, +wh1u)), +w1) = nr
  parts.keep(two, v, u, w0, w1, sz0, ks, mp, pn, w96, lm, mn, e2, e3, zu, wh1u, keep.of(two, v, u, kp))

# Common
# ------

def clear.mode(+two: Nat, +v: Mm.Buffers, cl: Bs.Clear(two, v)) -> Bs.Nought(S.Link(v, two, G.At.mode())):
  (+m, _) = cl
  m

def count.move(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +w39: S.Words.both(7n, v, 0, 39n, u, 0, 39n), +w50: W50(two, v, u), mn: B.Memory.near(two, v, u), +e2: {Mm.Buffers.at(v, 2) == Mm.Buffers.at(u, 2) : Maybe<&2, Mm.Buffer>},
  +mode0: Bs.Nought(S.Link(v, two, G.At.mode())), cz: B.Count.zero(v)) -> B.Count.zero(u):
  match cz:
    case Inl{+c}:
      Inl{ctl(v, u, 40, 0, both.at(7n, v, u, 39n, 1n, {==}, w39), c)}
    case Inr{Tuple{+c, Tuple{+r1, Tuple{+x, +r2}}}}:
      Inr{(ctl(v, u, 54, 8192, both.at(Nat.sub(Sl.Slice.links(two), 50n), v, u, 50n, 4n, {==}, w50), c), (mem.hi(two, v, u, mode0, mn, r1), (x, read.same(v, u, 2, 0, x, e2, r2))))}

def early.move(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +w39: S.Words.both(7n, v, 0, 39n, u, 0, 39n), +w50: W50(two, v, u), mn: B.Memory.near(two, v, u), +e2: {Mm.Buffers.at(v, 2) == Mm.Buffers.at(u, 2) : Maybe<&2, Mm.Buffer>},
  +mode0: Bs.Nought(S.Link(v, two, G.At.mode())), ec: So.Early.count(v)) -> So.Early.count(u):
  match ec:
    case Inl{+c}:
      Inl{ctl(v, u, 54, 0, both.at(Nat.sub(Sl.Slice.links(two), 50n), v, u, 50n, 4n, {==}, w50), c)}
    case Inr{+cz}:
      Inr{count.move(two, v, u, w39, w50, mn, e2, mode0, cz)}

def First(+z: X.Fixed) -> Maybe<&2, Mm.Buffer>:
  Mm.Buffers.at(Sv.Spirv.first(O.Fixed.code(z)), 3)

def common.move(+z: X.Fixed, +q: U32, +v: Mm.Buffers, +u: Mm.Buffers, pt: Parts(Bs.Two(z), v, u), co: Bs.Common(z, q, v)) -> Bs.Common(z, q, u):
  (((+w0, +w1), (+sz0, (_, (+c5, +ss1)))), ((_, (_, (+w39, +w50))), (_, ((+w96, +lm), (+mn, (+e2, (+e3, (+zu, +wh1u)))))))) = pt
  ((+c0, (+c1, _)), ((+prog, (+b1, +b2)), ((+cl, (_, +bi)), +ec))) = co
  ((ctl(v, u, 0, q, w0, c0), (ctl(v, u, 1, 0, w1, c1), c5)),
    ((Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 3), Mm.Buffers.at(v, 3), First(z), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 3), Mm.Buffers.at(u, 3), e3), prog),
      (blank.one(Bs.Two(z), v, u, clear.mode(Bs.Two(z), v, cl), wh1u, ss1, mn, b1), Ke.blank(v, u, 2, e2, b2))),
    ((clear.move(Bs.Two(z), v, u, lm, w96, cl), (zu, big.move(v, u, sz0, bi))), early.move(Bs.Two(z), v, u, w39, w50, mn, e2, clear.mode(Bs.Two(z), v, cl), ec))))

# The places
# ----------

def pages.mv(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +q: U32, +e: B.Same.size(v, u, b), h: Ln.Pages(v, b, q)) -> Ln.Pages(u, b, q):
  (+s, +l) = h
  (Equal.trans(Mu(), W.Size(u, b), W.Size(v, b), Some{U32.mul(q, 16384)}, e, s), l)

def means.move(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, pt: Parts(two, v, u), s: Ln.State, g: Ru.Good(s), me: Bs.Means(s, v)) -> Bs.Means(s, u):
  ((_, (+sz0, (_, (_, +ss1)))), (+ks, ((+mp, +pn), (_, (_, (+e2, _)))))) = pt
  match s g me:
    case Ln.State{+q0, +q1, +q2, +an, +rs} +g0 Tuple{Tuple{+z0, Tuple{Tuple{+s1, +l1}, Tuple{+s2, +l2}}}, +rg}:
      +ss2 = {Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), y => Maybe.map(&2, Mm.Buffer, U32, c => Mm.Buffer.size(c), y), Mm.Buffers.at(u, 2), Mm.Buffers.at(v, 2), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 2), Mm.Buffers.at(u, 2), e2)) : B.Same.size(v, u, 2)}
      ((pages.mv(v, u, 0, q0, sz0, z0), (pages.mv(v, u, 1, q1, ss1, (s1, l1)), pages.mv(v, u, 2, q2, ss2, (s2, l2)))), regs.move(rs, q1, q2, two, v, u, ks, (((s1, l1), (ss1, mp)), ((s2, l2), (ss2, pn))), g0, rg))

def good.of(ds: Bs.Dos(), +z: X.Fixed, +s: Ln.State, k: Ru.Know(ds, z, s)) -> Ru.Good(s):
  match ds k:
    case Nil{} k0:
      (_, +g) = k0
      g
    case Con{_, _} k0:
      (_, +g) = k0
      g

def at.mv(+z: X.Fixed, js: List<&2, Cd.Instr>, +zc: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +e3: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(u, 3) : Maybe<&2, Mm.Buffer>}, h: Bs.At(z, js, zc, v)) -> Bs.At(z, js, zc, u):
  (+pc, (+kc, (+e, +b))) = h
  (pc, (kc, (e, Bl.block.same3(js, Bs.Nums(z), v, u, pc, kc, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 3), Mm.Buffers.at(u, 3), e3), b))))

def narrow.mv(ds: Bs.Dos(), +v: Mm.Buffers, +u: Mm.Buffers, +w52: Same(v, u, G.Wait.wide()), h: Bs.Line.narrow(ds, v)) -> Bs.Line.narrow(ds, u):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{_, _} h0:
      ctl(v, u, G.Wait.wide(), 0, w52, h0)

def pt.w34(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, pt: Parts(two, v, u)) -> S.Words.both(2n, v, 0, 3n, u, 0, 3n):
  (((_, _), (_, (+w34, _))), _) = pt
  w34

def pt.w50(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, pt: Parts(two, v, u)) -> W50(two, v, u):
  (_, ((_, (_, (_, +w50))), _)) = pt
  w50

def pt.e3(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, pt: Parts(two, v, u)) -> {Mm.Buffers.at(v, 3) == Mm.Buffers.at(u, 3) : Maybe<&2, Mm.Buffer>}:
  (_, (_, (_, (_, (_, (_, (+e3, _))))))) = pt
  e3

def spot.move(+z: X.Fixed, +fine: X.Fixed.fine(z), +r: Ru.Rich(z), +v: Mm.Buffers, +u: Mm.Buffers, +pt: Parts(Bs.Two(z), v, u), +w52: Same(v, u, G.Wait.wide()), +w3: Same(v, u, 3), +w4: Same(v, u, 4),
  +e3: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(u, 3) : Maybe<&2, Mm.Buffer>}, +hm: {U32.is_lt(X.Fixed.most(z), 65536) == True{} : Bool}, p: Bs.Place, +zc: S.Cpu, sp: Bs.Spot(z, p, zc, v)) -> Bs.Spot(z, p, zc, u):
  match p sp:
    case Bs.Skip{} Tuple{+ezc, Tuple{+nw, Tuple{+c4, +me}}}:
      (ezc, (ctl(v, u, G.Wait.wide(), 0, w52, nw), (ctl(v, u, 4, 0, w4, c4), means.move(Bs.Two(z), v, u, pt, Bs.Start(), {==}, me))))
    case Bs.Line{+ds, +s} Tuple{+at, Tuple{+ln, Tuple{Tuple{+c4, +me}, +re}}}:
      (at.mv(z, Ln.Lines(ds), zc, v, u, e3, at), (narrow.mv(ds, v, u, w52, ln), ((ctl(v, u, 4, Ln.State.ans(s), w4, c4), means.move(Bs.Two(z), v, u, pt, s, good.of(ds, z, s, Ru.known(z, ds, s, hm, r, re)), me)), re)))
    case Bs.Asked{+b, +req, +ds, +s} Tuple{+at, Tuple{Tuple{+nw, +more}, Tuple{Tuple{Tuple{+c3, +c4}, +me}, +re}}}:
      (at.mv(z, Ln.Lines(ds), zc, v, u, e3, at), ((ctl(v, u, G.Wait.wide(), 0, w52, nw), more), (((ctl(v, u, 3, Ln.Buf.number(b), w3, c3), ctl(v, u, 4, req, w4, c4)),
        means.move(Bs.Two(z), v, u, pt, s, good.of(Con{Ln.Do.ask{b, req}, ds}, z, s, Ru.known(z, Con{Ln.Do.ask{b, req}, ds}, s, hm, r, re)), me)), re)))
    case Bs.Short{} Tuple{+at, Tuple{+nw, +fr}}:
      (at.mv(z, [Bt.Stop5Instr()], zc, v, u, e3, at), (ctl(v, u, G.Wait.wide(), 0, w52, nw), fr))
    case Bs.Out{} Tuple{+nw, +fr}:
      (ctl(v, u, G.Wait.wide(), 0, w52, nw), fr)

def here.move(+z: X.Fixed, +fine: X.Fixed.fine(z), +r: Ru.Rich(z), +v: Mm.Buffers, +u: Mm.Buffers, +pt: Parts(Bs.Two(z), v, u), +p: Bs.Place, +zc: S.Cpu, h: Bs.Here(z, p, zc, v)) -> Bs.Here(z, p, zc, u):
  ((+co, +pl), +sp) = h
  ((common.move(z, Bs.Place.status(p), v, u, pt, co), pl), spot.move(z, fine, r, v, u, pt, both.at(Nat.sub(Sl.Slice.links(Bs.Two(z)), 50n), v, u, 50n, 2n, {==}, pt.w50(Bs.Two(z), v, u, pt)),
    both.at(2n, v, u, 3n, 0n, {==}, pt.w34(Bs.Two(z), v, u, pt)), both.at(2n, v, u, 3n, 1n, {==}, pt.w34(Bs.Two(z), v, u, pt)), pt.e3(Bs.Two(z), v, u, pt), Li.fine.most(z, fine), p, zc, sp))

# The law
# -------

def move(rich: Li.Riches()) -> Bw.Move.law():
  +z => +fine => +p => +zc => +v => +u => h => nr => here.move(z, fine, rich(z)(fine), v, u, parts.of(Bs.Two(z), v, u, nr), p, zc, h)
