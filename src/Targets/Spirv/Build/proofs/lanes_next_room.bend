# The list of the watched frames and the pages at a call, from the run of Native
# ==============================================================================
#
# At each call Lane.tight of ./lanes_block.bend says what the list of the lane has: LEMMA room, as N.Room.now has it. And Engine.is of ./lanes_turns.bend says how long the memory is: LEMMA pages.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Nn
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as Gl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Cd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/writes.bend as W
import ./lanes_block.bend as Bl
import ./lanes_due_places.bend as Dp
import ./lanes_halt_trees.bend as Ht
import ./lanes_next_notes.bend as No
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_turns.bend as Tu
import ./lanes_watch.bend as Wa

def Words() -> Data:
  List<&2, Nt.Wd>

# The list
# --------

def late(+w: Nat) -> {Nat.add(959n, w) == 1n+Nat.add(w, 958n) : Nat}:
  Li.eq([w], [], Li.E.a{Li.E.k{959n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{958n}}}, Unit{}, {==}, {==})

def based(+m: Words(), +start: Nat, +lim: Nat, +w: Nat, +old: Nat, +r: Gc.Regs, +ly: S.Lay, +n: Nat, +x: Nat, mk: Cd.Marks(m, w, n, x), +lx: Gc.Le(x, 24n), +ln: Gc.Le(n, 24n)) -> N.Room.now(m, No.Sp(start, lim, w, old, r, ly), n):
  (a, b) = mk
  ((%Equal.sym(Nat, Nat.sub(1n+Nat.add(w, 0n), 1n), w, No.head(w)) : {Nt.Mem.get(m, _) == Nt.Wd.num{n} : Nt.Wd}; a), (x, ((%late(w) : {Nt.Mem.get(m, _) == Nt.Wd.num{x} : Nt.Wd}; b), (lx, ln))))

def count(+zs: Gc.Tree, +ys: Gc.Tree, +m: Words(), h: Bl.Stands(zs, ys, m)) -> {Gc.Tree.count(ys) == Gc.Tree.count(zs) : Nat}:
  match h:
    case Inl{+e}:
      Equal.cong(Gc.Tree, Nat, z => Gc.Tree.count(z), ys, zs, Equal.sym(Gc.Tree, zs, ys, e))
    case Inr{Tuple{+ds, Tuple{_, r}}}:
      Equal.sym(Nat, Gc.Tree.count(zs), Gc.Tree.count(ys), Ht.rep.count(ds, zs, ys, r))

# LEMMA
def room(x: Ss.Fix, p: Bl.Where, s: S.Space, +l: Nat, +y: Rt.Layout, +cs: S.Cells, +m: Words(), +g: Hp.Eng, +zs: Gc.Tree, w: Bl.Where.is(l, y, cs, s, p), t: Bl.Lane.tight(x, p, Bl.Space.here(s, m, g), zs), +ln: Gc.Le(Gc.Tree.count(zs), 24n)) -> N.Room.now(m, s, Gc.Tree.count(zs)):
  match x p s w t:
    case Ss.Fix{+y0, +lq, +max, +st, +ps} Bl.Where{+q, +us, +ks, +wa, +k, +far} S.Space{+start, +lim, +base, +old, +r, S.Lay{+new, +olds}} Tuple{_, Tuple{_, Tuple{+e, Tuple{lk, _}}}} Tuple{_, Tuple{Tuple{+ys, Tuple{sd, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{mk, _}}}}}}}}, _}}:
      +b = {Equal.trans(Nat, base, Nat.add(wa, 960n), Nat.add(960n, wa), Equal.sym(Nat, Nat.add(wa, 960n), base, e), K.add.comm(wa, 960n)) : {base == Nat.add(960n, wa) : Nat}}
      %Equal.sym(Nat, base, Nat.add(960n, wa), b) : N.Room.now(m, S.Space{start, lim, _, old, r, S.Lay{new, olds}}, Gc.Tree.count(zs))
      based(m, start, lim, wa, old, r, S.Lay{new, olds}, Gc.Tree.count(zs), k, (%count(zs, ys, m, sd) : Cd.Marks(m, wa, _, k); mk), lk, ln)

# The pages
# ---------

# the first lane has a memory of q pages. A helper is told only how far its own one goes
def Top(l: Nat, +s: S.Space, +q: Nat) -> Data:
  match l:
    case 0n:
      Gc.Le(N.Space.last(s), Dp.Total(q))
    case 1n+_:
      Unit

def Paged(+l: Nat, +s: S.Space, +v: Mm.Buffers, +q: Nat) -> Data:
  Gc.And(Dp.Small(q), Gc.And(Wa.Pages(v, q), Top(l, s, q)))

def last(x: Ss.Fix, p: Bl.Where, s: S.Space, +m: Words(), +g: Hp.Eng, +zs: Gc.Tree, t: Bl.Lane.tight(x, p, Bl.Space.here(s, m, g), zs)) -> {N.Space.last(s) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}:
  match x p s t:
    case Ss.Fix{_, _, _, _, _} Bl.Where{_, _, _, _, _, _} S.Space{_, _, _, _, _, S.Lay{_, _}} Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}, _}}:
      e

def helper(+j: Nat, +s: S.Space, +v: Mm.Buffers, +u: U32, +o: {U32.is_lt(u, 65536) == True{} : Bool}, e: {W.Size(v, 1) == Some{U32.mul(u, 16384)} : Maybe<&2, U32>}) -> Hp.Ex(Nat, q => Paged(1n+j, s, v, q)):
  (U32.to_nat(u), (Np.lt.nat(u, 65536, o), ((%Equal.sym(U32, U32.from_nat(U32.to_nat(u)), u, Nn.from.to(u)) : {W.Size(v, 1) == Some{U32.mul(_, 16384)} : Maybe<&2, U32>}; e), Unit{})))

# LEMMA
def pages(l: Nat, p: Bl.Where, +x: Ss.Fix, +s: S.Space, +m: Words(), +g: Hp.Eng, +zs: Gc.Tree, +v: Mm.Buffers, h: Tu.Engine.is(l, p, v, g), t: Bl.Lane.tight(x, p, Bl.Space.here(s, m, g), zs)) -> Hp.Ex(Nat, q => Paged(l, s, v, q)):
  match l p h t:
    case 0n +p0 Tuple{Tuple{+q, Tuple{+le, Tuple{o, Tuple{e, _}}}}, _} t0:
      (q, (o, (e, (%Equal.sym(Nat, N.Space.last(s), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), last(x, p0, s, m, g, zs, t0)) : Gc.Le(_, Dp.Total(q)); (%Dp.total(q) : Gc.Le(Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), _); Gl.le.mul(Hp.Eng.pages(g), q, Nt.Page.words(), le))))))
    case 1n+(+j) Bl.Where{_, _, _, _, _, Some{+n}} Tuple{_, Tuple{+u, Tuple{Tuple{+o, e}, _}}} _:
      helper(j, s, v, u, o, e)
    case 1n+(+j) Bl.Where{_, _, _, _, _, None{}} h _:
      Empty.absurd(Hp.Ex(Nat, q => Paged(1n+j, s, v, q)), h)
