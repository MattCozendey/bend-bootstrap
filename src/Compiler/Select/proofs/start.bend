# selection: the registers of a module at its start
# =================================================
#
# The proofs are for any layout of the memory; a module has Rt.Layout.main(). Its numbers have
# names of their own in Link (Start.regs), and Bend counts them up to compare them. That takes
# 10 seconds, so it is done once, here.

import Base
import ../../Native/impl.bend as Nt
import ../../Runtime/impl.bend as Rt
import ../../../Shared/proofs/kit.bend as K
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/program.bend as Rup

# two lists have the same words, one by one: this takes one field at a time out of Start.regs,
# without counting it
def Same(xs: List<&2, Nt.Wd>, ys: List<&2, Nt.Wd>) -> Data:
  match xs ys:
    case Nil{} Nil{}:
      Unit
    case Con{x, xs} Con{y, ys}:
      K.P2({x == y : Nt.Wd}, Same(xs, ys))
    case _ _:
      Empty

def same.eq(xs: List<&2, Nt.Wd>, ys: List<&2, Nt.Wd>, h: Same(xs, ys)) -> {xs == ys : List<&2, Nt.Wd>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      match h:
    case Con{_, _} Nil{}:
      match h:
    case Con{x, +xs} Con{y, +ys}:
      (e, r) = h
      %same.eq(xs, ys, r) : {Con{x, xs} == Con{y, _} : List<&2, Nt.Wd>}
      %e : {Con{x, xs} == Con{_, xs} : List<&2, Nt.Wd>}
      {==}

# y stands for the layout of a module: the kernel in Lean counts each number up when there is no
# variable
def regs.of(~memory: Rt.Layout, +y: Rt.Layout, +e: {memory == y : Rt.Layout}) -> Same(Rup.Start.regs(~memory), Gc.Regs.words(Gc.Start.regs(y))):
  +eo = {(%e : {Rt.Old.start(~memory) == Rt.Layout.old(_) : Nat}; K.prev.eq(Rt.Old.start(~memory), Rt.Layout.old(memory), {==})) : {Rt.Old.start(~memory) == Rt.Layout.old(y) : Nat}}
  +ek = {(%e : {Rt.Old.slack(~memory) == Rt.Layout.slack(_) : Nat}; K.prev.eq(Rt.Old.slack(~memory), Rt.Layout.slack(memory), {==})) : {Rt.Old.slack(~memory) == Rt.Layout.slack(y) : Nat}}
  +ep = {(%e : {Rt.Start.pages(~memory) == Rt.Layout.pages(_) : Nat}; {==}) : {Rt.Start.pages(~memory) == Rt.Layout.pages(y) : Nat}}
  +old = {(%eo : {Nt.Wd.adr{Rt.Old.start(~memory)} == Nt.Wd.adr{_} : Nt.Wd}; {==}) : {Nt.Wd.adr{Rt.Old.start(~memory)} == Nt.Wd.adr{Rt.Layout.old(y)} : Nt.Wd}}
  +full = {(%eo : {Nt.Wd.adr{Nat.add(Rt.Old.slack(~memory), Rt.Old.start(~memory))} == Nt.Wd.adr{Nat.add(Rt.Layout.slack(y), _)} : Nt.Wd}; %ek : {Nt.Wd.adr{Nat.add(Rt.Old.slack(~memory), Rt.Old.start(~memory))} == Nt.Wd.adr{Nat.add(_, Rt.Old.start(~memory))} : Nt.Wd}; {==}) : {Nt.Wd.adr{Nat.add(Rt.Old.slack(~memory), Rt.Old.start(~memory))} == Nt.Wd.adr{Nat.add(Rt.Layout.slack(y), Rt.Layout.old(y))} : Nt.Wd}}
  +lim = {(%e : {Rt.Nursery.lim(~memory) == Rt.Layout.lim(_) : Nat}; K.prev.eq(Rt.Nursery.lim(~memory), Rt.Layout.lim(memory), {==})) : {Rt.Nursery.lim(~memory) == Rt.Layout.lim(y) : Nat}}
  ((%e : {Nt.Wd.adr{Rt.Nursery.start(~memory)} == Nt.Wd.adr{Rt.Layout.start(_)} : Nt.Wd}; {==}),
    ((%lim : {Nt.Wd.adr{Rt.Nursery.lim(~memory)} == Nt.Wd.adr{_} : Nt.Wd}; {==}),
      (old, (full, (old, (full,
        ((%ep : {Nt.Wd.adr{Nat.mul(Rt.Start.pages(~memory), Nt.Page.words())} == Nt.Wd.adr{Nat.mul(_, Nt.Page.words())} : Nt.Wd}; {==}),
          ({==}, Unit{}))))))))

# LAW: they are the registers at the start of the layout of a module
def regs.main(~memory: Rt.Layout) -> {Rup.Start.regs(~memory) == Gc.Regs.words(Gc.Start.regs(memory)) : List<&2, Nt.Wd>}:
  same.eq(Rup.Start.regs(~memory), Gc.Regs.words(Gc.Start.regs(memory)), regs.of(~memory, memory, {==}))

# the most pages of a memory, as the laws of Select and those of the heap have it
def pages.most() -> {U32.to_nat(Gc.Pages.most()) == 65536n : Nat}:
  %{{==} : {65536 == Gc.Pages.most() : U32}} : {U32.to_nat(_) == 65536n : Nat}
  K.most.number()
