import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../tuning.bend as Tune
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/state.bend as St
import ../../Link/proofs/step.bend as Sp
import ../../Link/proofs/boot.bend as Bt
import ./lanes_boot.bend as Lb

# The registers of the one lane at the first turn, all of them
# ============================================================
#
# The program of the lanes reads the registers 12 to 20 when it collects. They are the control words 20 to 28 of ./lanes_boot.bend. Blank: nothing is known of the word, and no function reads it.

def Rest() -> List<&2, Nt.Wd>:
  [St.Blank(), St.Blank(), St.Blank(), St.Blank(), Lb.First(), Lb.Old(), Nt.Wd.num{0n}, St.Blank(), St.Blank(), Lb.Lim(), St.Blank(), Lb.First(), Lb.Old()]

def Regs() -> List<&2, Nt.Wd>:
  List.append(&2, Nt.Wd, Lb.Regs(), Rest())

def blank.of(+n: Re.Nums, +m: Mm.Buffers, +i: Nat, +lo: U32, +hi: U32, h: W.Holds(m, 0, St.At(i), lo, hi)) -> St.Has(n, St.Blank(), m, 0, i):
  (lo, (hi, (Unit{}, h)))

def blank.has(+n: Re.Nums, +m: Mm.Buffers, +i: Nat, h: St.Has(n, Nt.Wd.num{0n}, m, 0, i)) -> St.Has(n, St.Blank(), m, 0, i):
  (lo, (hi, (_, x))) = h
  (lo, (hi, (Unit{}, x)))

def blank.wide(+n: Re.Nums, +m: Mm.Buffers, +all: U32, w: Lb.Wide(m, all)) -> St.Has(n, St.Blank(), m, 0, 26n):
  match w:
    case Inl{x}: blank.of(n, m, 26n, 0, 0, x)
    case Inr{Tuple{x, _}}: blank.of(n, m, 26n, 1, 0, x)

def Both(+n: Re.Nums, +m: Mm.Buffers, +i: Nat) -> Data:
  K.P2(St.Has(n, St.Blank(), m, 0, i), St.Has(n, St.Blank(), m, 0, 1n+i))

def blank.counts(+n: Re.Nums, +w: Bool, +m: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, c: St.Counts(w, m, b, i, p)) -> Both(n, m, i):
  (+q, (_, (_, (_, (x, y))))) = c
  (blank.of(n, m, i, St.Shown(w, p), 0, x), blank.of(n, m, 1n+i, St.Shown(w, q), 0, y))

# LEMMA: the first words and the words of More are the registers
def words(+n: Re.Nums, +m: Mm.Buffers, +all: U32, a: St.Words(Lb.Regs(), n, m, 0, 8n), b: Both(n, m, 16n), c: Both(n, m, 18n), h: Lb.More(n, m, all)) -> St.Words(Regs(), n, m, 0, 8n):
  (a0, (a1, (a2, (a3, (a4, (a5, (a6, (a7, _)))))))) = a
  (b0, b1) = b
  (c0, c1) = c
  ((d0, (d1, (d2, (d3, (d4, _))))), ((e, _), ((f0, (f1, _)), w))) = h
  (a0, (a1, (a2, (a3, (a4, (a5, (a6, (a7, (b0, (b1, (c0, (c1, (d0, (d1, (d2, (blank.has(n, m, 23n, d3), (blank.has(n, m, 24n, d4), (e, (blank.wide(n, m, all, w), (f0, (f1, Unit{})))))))))))))))))))))

# LEMMA: the machine at the first turn stands for the state with all registers
def inv(+n: Re.Nums, +top: Nat, +two: U32, +max: Nat, +oks: List<&2, Bool>, +m: Mm.Buffers, +all: U32, h: Sp.Inv(n, top, two, Bt.Boot.state.of(Lb.Regs(), max, oks), Nil{}, Nil{}, True{}, m), more: Lb.More(n, m, all)) ->
  Sp.Inv(n, top, two, Bt.Boot.state.of(Regs(), max, oks), Nil{}, Nil{}, True{}, m):
  (calm, (room, ((a, (ws, (+c1, (u, +c2)))), rest))) = h
  +p = Rt.Start.pages(~Tune.layout())
  +w = Re.Nums.has_host(n)
  (calm, (room, ((words(n, m, all, a, blank.counts(n, w, m, 1, 16n, p, c1), blank.counts(n, w, m, 2, 18n, 1n, c2), more), (ws, (c1, (u, c2)))), rest)))

def ok() -> St.Regs(Regs()):
  ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))
