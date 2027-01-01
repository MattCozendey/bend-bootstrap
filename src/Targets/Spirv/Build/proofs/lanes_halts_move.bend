# The checkpoint on other buffers
# ===============================
#
# N.Check.now with the same cells, on buffers that have the same words of the first lane for it, and the same words of the checkpoint. far: a word that is not before the checkpoint ends.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Lh
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Gt
import ./lanes_halt_same.bend as Hx
import ./lanes_halts_check.bend as Hc

def Mem() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Lanes() -> Data:
  List<&2, S.Lane>

def Same(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +i: U32) -> Data:
  {S.Link(w, two, i) == S.Link(v, two, i) : Maybe<&2, U32>}

def rests(ss: Lanes(), +y: Rt.Layout, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +b: Nat, +e: Same(v, w, two, G.At.class()), h: N.Root.rests(ss, y, two, v, mo, ck, b)) -> N.Root.rests(ss, y, two, w, mo, ck, b):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{_, _}, _} Inl{a}:
      Inl{a}
    case Con{S.Lane{_, _}, _} Inr{Tuple{+c, Tuple{+a, r}}}:
      Inr{(c, (E.link.move(v, w, two, G.At.class(), c, e, a), r))}

def room(ss: Lanes(), +y: Rt.Layout, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +d: Ss.Call, +b: Nat, +e: Same(v, w, two, G.At.class()), h: N.Root.room(Some{d}, ss, y, two, v, b)) -> N.Root.room(Some{d}, ss, y, two, w, b):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{_, S.Space{_, _, _, _, _, _}}, _} Tuple{+c, Tuple{+a, r}}:
      (c, (E.link.move(v, w, two, G.At.class(), c, e, a), r))

# what the buffers have of the checkpoint that ends at b
def Region(+y: Rt.Layout, +v: Mm.Buffers, +w: Mm.Buffers, +b: Nat) -> Data:
  S.Words.both(Nat.double(E.Below(y, b)), v, 1, Nat.double(Rt.Layout.old(y)), w, 1, Nat.double(Rt.Layout.old(y)))

def Regions(+y: Rt.Layout, +v: Mm.Buffers, +w: Mm.Buffers, +far: Nat) -> Type:
  @+b: Nat -> Gc.Le(b, far) -> Region(y, v, w, b)

def apart.none(+a: Nat, +n: Nat) -> Hp.Spots.apart(Nil{}, a, n):
  Unit{}

def go(+g: N.Prog, +q: Ss.Fix, +c: Mem(), +shown: Spots(), +notes: Spots(), +ss: Lanes(), +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +d: Ss.Call, +b: Nat, +n: Nat, +l0: Same(v, w, N.Prog.two(g), G.At.class()), +l1: Same(v, w, N.Prog.two(g), G.At.hole()), +l2: Same(v, w, N.Prog.two(g), G.At.last()), +lk: E.Links.same(E.Marks(), v, w, N.Prog.two(g)), up: E.Ends.up(v, w), rg: Region(N.Prog.layout(g), v, w, b),
  +at: N.Check.at(g, q, S.Cells{c, shown, notes, ss}, v, Some{d}, b), kp: N.Check.kept(N.Prog.layout(g), Some{d}, b, mo, S.Cells{c, shown, notes, ss}), hn: S.Link.is(v, N.Prog.two(g), G.At.hole(), S.Bytes(n)), hh: Gc.Alt({n == 0n : Nat}, Gc.And({mo == G.Mode.many() : U32}, Gc.And(N.Spaces.past(ss, Nat.add(n, b)), Hp.Spots.apart(List.append(&2, Gc.Spot, shown, notes), b, n)))),
  la: S.Link.is(v, N.Prog.two(g), G.At.last(), 0), re: N.Root.rests(ss, N.Prog.layout(g), N.Prog.two(g), v, mo, Some{d}, b), ro: N.Root.room(Some{d}, ss, N.Prog.layout(g), N.Prog.two(g), v, b), to: N.Check.told(Some{d}, g, S.Cells{c, shown, notes, ss}, v, mo, b)) -> N.Check.now(g, q, S.Cells{c, shown, notes, ss}, w, mo, Some{d}):
  +two = N.Prog.two(g)
  +y = N.Prog.layout(g)
  (b, (E.check(g, q, c, shown, notes, ss, w, d, b, E.stays(g, q, c, c, v, w, d, b, Nil{}, lk, up, apart.none(Rt.Layout.old(y), E.Below(y, b)), apart.none(Rt.Bottom.frame(), 2n), (Nil{}, ({==}, Unit{})), E.held(g, q, c, shown, notes, ss, v, d, b, at))), (kp, ((n, (E.link.move(v, w, two, G.At.hole(), S.Bytes(n), l1, hn), hh)), (E.link.move(v, w, two, G.At.last(), 0, l2, la),
    (rests(ss, y, two, v, w, mo, Some{d}, b, l0, re), (room(ss, y, two, v, w, d, b, l0, ro), Gt.told.go(g, d, c, shown, notes, ss, c, shown, notes, ss, v, w, mo, b, to, Gt.link.top(v, w, two, lk), rg, {==}))))))))

# LEMMA
def check(+g: N.Prog, +q: Ss.Fix, +c: Mem(), +shown: Spots(), +notes: Spots(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +r: Gc.Regs, +ly: S.Lay, +rest: Lanes(), +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +d: Ss.Call, lk: E.Links.same(Gt.Marks(), v, w, N.Prog.two(g)), up: E.Ends.up(v, w), rg: Regions(N.Prog.layout(g), v, w, start),
  h: N.Check.now(g, q, S.Cells{c, shown, notes, Con{S.Lane{0n, S.Space{start, lim, base, od, r, ly}}, rest}}, v, mo, Some{d})) -> N.Check.now(g, q, S.Cells{c, shown, notes, Con{S.Lane{0n, S.Space{start, lim, base, od, r, ly}}, rest}}, w, mo, Some{d}):
  (+l0, (+l1, (+l2, +lm))) = lk
  (+b, (+at, (+kp, ((+n, (hn, hh)), (la, (re, (ro, to))))))) = h
  +ss = {Con{S.Lane{0n, S.Space{start, lim, base, od, r, ly}}, rest} : Lanes()}
  +y = N.Prog.layout(g)
  +bs = {Hc.start.past(start, lim, base, od, r, ly, rest, b, L.fst(N.Spaces.past(ss, b), Hp.Spots.apart(List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y)), Rt.Layout.old(y), Nat.sub(b, Rt.Layout.old(y))), Hc.past.of(y, d, b, mo, c, shown, notes, ss, kp))) : Gc.Le(b, start)}
  go(g, q, c, shown, notes, ss, v, w, mo, d, b, n, l0, l1, l2, lm, up, rg(b)(bs), at, kp, hn, hh, la, re, ro, to)
