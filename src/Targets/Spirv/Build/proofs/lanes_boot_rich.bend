# A driver that refuses nothing has the pages of the start
# ========================================================
#
# LAW rich: Rich of ./lanes_boot_runs.bend, from what is true of each program.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../shared/target.bend as T
import ../../tuning.bend as Tune
import ../../Model/impl.bend as Sv
import ../../Link/impl.bend as Lk
import ../../Link/proofs/rel.bend as Re
import ../group.bend as Bg
import ./lanes_boot.bend as Lb
import ./lanes_boot_open.bend as Bo
import ./lanes_boot_runs.bend as Ru
import ./lanes_boot_steps.bend as Bs
import ./lanes_four.bend as R
import ./lanes_linked.bend as Lk2
import ./lanes_loaded.bend as Ld
import ./lanes_now.bend as N
import ./lanes_program.bend as Pr
import ./lanes_x2.bend as X

# MINE, in ./lanes_boot_enough.bend
def Enough(+z: X.Fixed) -> Type:
  {Bs.Free(z) == True{} : Bool} -> Li.Le(Rt.Start.pages(~Tune.layout()), U32.to_nat(X.Fixed.most(z)))

def Enough.law() -> Type:
  @+z: X.Fixed -> X.Fixed.fine(z) -> Enough(z)

def half(t: Nat, k: Nat, h: Gc.Le(Nat.double(t), Nat.double(k))) -> {Nat.is_lt(t, 1n+k) == True{} : Bool}:
  match t k h:
    case 0n _ _:
      {==}
    case 1n+t2 0n h:
      K.ff({Nat.is_lt(1n+t2, 1n) == True{} : Bool}, h)
    case 1n+(+t2) 1n+(+k2) h:
      half(t2, k2, h)

def few(+top: Nat, +two: Nat, e: {two == Nat.double(top) : Nat}, t: Gc.Le(two, 512n)) -> Bo.Few(Bg.Slice.pages(U32.from_nat(top))):
  Bo.few(top, half(top, 256n, (%e : Gc.Le(_, 512n); t)))

def top.two(+st: Pr.Blocks(), +ps: List<&2, Fs.Part>, +nn: Re.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Re.Marks(), +code: List<&2, U32>, m: Ld.Linked(nn, y, top, two, ms, code, Fs.Prog{st, ps})) -> {two == Nat.double(top) : Nat}:
  (+bs, (_, (_, (+e1, +e2)))) = m
  e2

def either(free: Bool, +n: U32, +most: U32, few: Bo.Few(n), h: {free == True{} : Bool} -> Li.Le(Rt.Start.pages(~Tune.layout()), U32.to_nat(most))) -> Gc.Alt({free == False{} : Bool}, Gc.And(Bo.Few(n), Gc.Le(U32.to_nat(Lb.Pages()), U32.to_nat(most)))):
  match free:
    case False{}:
      Inl{{==}}
    case True{}:
      Inr{(few, h({==}))}

def few.of(z: X.Fixed, h: X.Fixed.fine(z)) -> Bo.Few(Ru.Pages(z)):
  match z h:
    case X.Fixed{R.Run{Fs.Prog{+st, +ps}, +i, +rs, +free}, X.Made{N.Prog{_, +nn, +y, +top, +two, +ms}, _, _, +code}, +pages0, _, +lim} Tuple{Tuple{_, Tuple{+t, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +m}}}}}}}, _}:
      few(top, two, top.two(st, ps, nn, y, top, two, ms, code, m), t)

# LAW
def rich(en: Enough.law()) -> @+z: X.Fixed -> X.Fixed.fine(z) -> Ru.Rich(z):
  +z => +h => either(Bs.Free(z), Ru.Pages(z), X.Fixed.most(z), few.of(z, h), en(z)(h))
