# roles: the heap in which Rt.run gets its row
# ============================================
#
# Rt.alloc ends in one of two ways (collect_talk.bend, alloc.run): the row is at Reg.hp and nothing moved (Cs.Free), or a collection made room
# (Ck2.Row). Here each of them is what enter_way.bend asks for (Space), with the heap that the laws of Select speak of (Ss.Here.live).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_major.bend as Mj
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./collect_heap.bend as Ch
import ./collect_role.bend as Cl
import ./collect_run.bend as Cr
import ./collect_start.bend as Cs
import ./enter_way.bend as Ew

def Ws() -> Data:
  List<&2, Nt.Wd>

# Here.live
# ---------

def live.at(+z: Rt.Layout, +max: Nat, +m: Ws(), +r: Sp.Regs, g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), fit: Sp.Regs.fit(z, r, new, old), pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, ok: En.Engine(g), em: {Hp.Eng.max(g) == max : Nat}) ->
  Hp.Live(z, Sp.Lim.none{}, max, r, g, new, old):
  match g pg ok em:
    case Hp.Eng{+pages, +most, +oks} pg +ok em:
      (({==}, (fit, (pg, En.engine.heap(Hp.Eng{pages, most, oks}, ok)))), ((Unit{}, Unit{}), em))

def live.fit(-z: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, g: Hp.Eng, -new: Ch.Spots(), -old: Ch.Spots(), h: Hp.Live(z, q, max, r, g, new, old)) -> Sp.Regs.fit(z, r, new, old):
  match g h:
    case Hp.Eng{_, _, _} Tuple{Tuple{_, Tuple{fit, _}}, _}:
      fit

def live.pages(-z: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, g: Hp.Eng, -new: Ch.Spots(), -old: Ch.Spots(), h: Hp.Live(z, q, max, r, g, new, old)) -> {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}:
  match g h:
    case Hp.Eng{_, _, _} Tuple{Tuple{_, Tuple{_, Tuple{pg, _}}}, _}:
      pg

def live.max(-z: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, g: Hp.Eng, -new: Ch.Spots(), -old: Ch.Spots(), h: Hp.Live(z, q, max, r, g, new, old)) -> {Hp.Eng.max(g) == max : Nat}:
  match g h:
    case Hp.Eng{_, _, _} Tuple{_, Tuple{_, em}}:
      em

# Space
# -----

def some.words(b: Nat, h: Sp.Le(1n, b)) -> Sp.Le(1n, Nt.Byte.words(b)):
  match b h:
    case 0n e:
      K.ff(Sp.Le(1n, 0n), e)
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n+(+p) _:
      K.le.add(1n, Nt.Byte.words(p))

def inside(+w: Nat, +a: Nat, +end: Nat, +one: Sp.Le(1n, w), +le: Sp.Le(Nat.add(w, a), end)) -> Sp.Le(1n+a, end):
  L.lin([w, a, end], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.C{1n}, L.V{0n}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (one, (le, Unit{})), {==})

# FACT: a row of b bytes at the address a, before Reg.hp
def space(+z: Rt.Layout, +fine: Sp.Layout.fine(z), +b: Nat, +some: Sp.Le(1n, b), +a: Nat, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g),
  an: Hp.Spots.apart(new, a, Nt.Byte.words(b)), ao: Hp.Spots.apart(old, a, Nt.Byte.words(b)), +le: Sp.Le(Nat.add(Nt.Byte.words(b), a), Sp.Regs.end(r)), h: Cl.Behind(z, r, b, a)) -> Ew.Space(z, Ss.Here{m, r, g, new, old}, a, b):
  (three, (+start, (below, two))) = h
  +w = Nt.Byte.words(b)
  +end = Nat.mul(Hp.Eng.pages(g), Nt.Page.words())
  +le2 = {(%pg : Sp.Le(Nat.add(w, a), _); le) : Sp.Le(Nat.add(w, a), end)}
  ((K.le.trans(4n, Rt.Layout.start(z), a, Mj.fine.start(z, fine), start), start), ((an, ao), (below, ((two, three), (inside(w, a, end, some.words(b, some), le2), (le2, En.cap.of(g, end, ok, {==})))))))
