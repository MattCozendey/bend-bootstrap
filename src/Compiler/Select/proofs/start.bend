# selection: the registers of a module at its start
# =================================================
#
# The proofs are for any layout of the memory; a module has Rt.Layout.main(). Its numbers have
# names of their own in Link (Start.regs). Bend has to count each of them up to compare it, so
# this is done once, here.

import Base
import ../../Native/impl.bend as Nt
import ../../Runtime/impl.bend as Rt
import ../../Link/spec.bend as Ls
import ../../Runtime/proofs/gc_spec.bend as Gc

def regs.of(-a: Nat, -b: Nat, -c: Nat, -d: Nat, -k: Nat, -a2: Nat, -b2: Nat, -c2: Nat, -d2: Nat, -k2: Nat, ea: {a == a2 : Nat}, eb: {b == b2 : Nat}, ec: {c == c2 : Nat}, ed: {d == d2 : Nat}, ek: {k == k2 : Nat}) ->
  {[Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, Nt.Wd.adr{c}, Nt.Wd.adr{d}, Nt.Wd.adr{k}, Nt.Wd.nil{}] ==
    [Nt.Wd.adr{a2}, Nt.Wd.adr{b2}, Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, Nt.Wd.adr{c2}, Nt.Wd.adr{d2}, Nt.Wd.adr{k2}, Nt.Wd.nil{}] : List<&2, Nt.Wd>}:
  %ea : {[Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, Nt.Wd.adr{c}, Nt.Wd.adr{d}, Nt.Wd.adr{k}, Nt.Wd.nil{}] == [Nt.Wd.adr{_}, Nt.Wd.adr{b2}, Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, Nt.Wd.adr{c2}, Nt.Wd.adr{d2}, Nt.Wd.adr{k2}, Nt.Wd.nil{}] : List<&2, Nt.Wd>}
  %eb : {[Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, Nt.Wd.adr{c}, Nt.Wd.adr{d}, Nt.Wd.adr{k}, Nt.Wd.nil{}] == [Nt.Wd.adr{a}, Nt.Wd.adr{_}, Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, Nt.Wd.adr{c2}, Nt.Wd.adr{d2}, Nt.Wd.adr{k2}, Nt.Wd.nil{}] : List<&2, Nt.Wd>}
  %ec : {[Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, Nt.Wd.adr{c}, Nt.Wd.adr{d}, Nt.Wd.adr{k}, Nt.Wd.nil{}] == [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, Nt.Wd.adr{_}, Nt.Wd.adr{d2}, Nt.Wd.adr{k2}, Nt.Wd.nil{}] : List<&2, Nt.Wd>}
  %ed : {[Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, Nt.Wd.adr{c}, Nt.Wd.adr{d}, Nt.Wd.adr{k}, Nt.Wd.nil{}] == [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, Nt.Wd.adr{c}, Nt.Wd.adr{_}, Nt.Wd.adr{k2}, Nt.Wd.nil{}] : List<&2, Nt.Wd>}
  %ek : {[Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, Nt.Wd.adr{c}, Nt.Wd.adr{d}, Nt.Wd.adr{k}, Nt.Wd.nil{}] == [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, Nt.Wd.adr{c}, Nt.Wd.adr{d}, Nt.Wd.adr{_}, Nt.Wd.nil{}] : List<&2, Nt.Wd>}
  {==}

def lim.eq() -> {Rt.Nursery.lim() == Rt.Layout.lim(Rt.Layout.main()) : Nat}:
  {==}

def old.eq() -> {Rt.Old.start() == Rt.Layout.old(Rt.Layout.main()) : Nat}:
  {==}

def slack.eq() -> {Rt.Old.slack() == Rt.Layout.slack(Rt.Layout.main()) : Nat}:
  {==}

def full.eq() -> {Nat.add(Rt.Old.slack(), Rt.Old.start()) == Nat.add(Rt.Layout.slack(Rt.Layout.main()), Rt.Layout.old(Rt.Layout.main())) : Nat}:
  %slack.eq() : {Nat.add(Rt.Old.slack(), Rt.Old.start()) == Nat.add(_, Rt.Layout.old(Rt.Layout.main())) : Nat}
  %old.eq() : {Nat.add(Rt.Old.slack(), Rt.Old.start()) == Nat.add(Rt.Old.slack(), _) : Nat}
  {==}

def pages.eq() -> {Rt.Start.pages() == Rt.Layout.pages(Rt.Layout.main()) : Nat}:
  {==}

def end.eq() -> {Nat.mul(Rt.Start.pages(), Nt.Page.words()) == Nat.mul(Rt.Layout.pages(Rt.Layout.main()), Nt.Page.words()) : Nat}:
  %pages.eq() : {Nat.mul(Rt.Start.pages(), Nt.Page.words()) == Nat.mul(_, Nt.Page.words()) : Nat}
  {==}

# LAW: they are the registers at the start of the layout of a module
def regs.main() -> {Ls.Start.regs() == Gc.Regs.words(Gc.Start.regs(Rt.Layout.main())) : List<&2, Nt.Wd>}:
  +y = Rt.Layout.main()
  regs.of(Rt.Nursery.start(), Rt.Nursery.lim(), Rt.Old.start(), Nat.add(Rt.Old.slack(), Rt.Old.start()), Nat.mul(Rt.Start.pages(), Nt.Page.words()),
    Rt.Layout.start(y), Rt.Layout.lim(y), Rt.Layout.old(y), Nat.add(Rt.Layout.slack(y), Rt.Layout.old(y)), Nat.mul(Rt.Layout.pages(y), Nt.Page.words()), {==}, lim.eq(), old.eq(), full.eq(), end.eq())
