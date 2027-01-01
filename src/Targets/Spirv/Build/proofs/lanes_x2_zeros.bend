# X2: control is 0 behind the machine of the first lane
# =====================================================
#
# The first module writes none of these words. So when the host has given control a slice for each lane, all that the other lanes need of it is there: LEMMA rest (Rest of ./lanes_boots_act.bend, as if one lane had been in the last dispatch, in the
# epoch 0) and LEMMA blank (the words of the first lane).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_first.bend as Fi
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_solo.bend as So

def link(+i: U32, +v: Mm.Buffers, +two: Nat, +z: Fi.Zero(128n, v, two), +h: S.Yes(Nat.is_lt(U32.to_nat(i), 128n))) -> S.Link.is(v, two, i, 0):
  %U.back(i) : S.Link.is(v, two, _, 0)
  Fi.zero.at(128n, v, two, U32.to_nat(i), z, h)

def rests(+v: Mm.Buffers, +two: Nat, +z: Fi.Zero(128n, v, two)) -> A.Rests(v, two, 0):
  (Inl{link(G.At.full(), v, two, z, {==})}, (link(G.At.echo(), v, two, z, {==}), ((link(17, v, two, z, {==}), (link(44, v, two, z, {==}), link(45, v, two, z, {==}))), (0, (link(G.At.made(), v, two, z, {==}), {==})))))

def quiet(k: Nat, +n: Lr.Nums, +two: Nat, +bs: Mm.Buffers, o: Fi.Silent(k, bs, two)) -> A.Quiet(k, n, two, 0, bs):
  match k o:
    case 0n _:
      Unit{}
    case 1n++p Tuple{Tuple{+v, Tuple{Tuple{f, Tuple{st, hv}}, +z}}, more}:
      ((v, ((f, (st, Fi.blank(n, v, hv))), Inr{(link(G.At.epoch(), v, two, z, {==}), rests(v, two, z))})), quiet(p, n, two, bs, more))

def zeros(+bs: Mm.Buffers, +two: Nat, +f: Hp.Ex(U32, z => Fi.Fine(bs, two, z)), +b: Fi.Behind(bs, two)) -> Fi.Zero(128n, Fi.Slice(bs, 0n, two), two):
  match f:
    case Tuple{+z, +h}:
      Fi.zero.slice(128n, 0n, bs, two, Fi.Slice(bs, 0n, two), Fi.view(0n, bs, two, z, h, {==}), b, {==}, {==})

def view(+bs: Mm.Buffers, +two: Nat, f: Hp.Ex(U32, z => Fi.Fine(bs, two, z))) -> S.View.of(bs, 0n, two, Fi.Slice(bs, 0n, two)):
  match f:
    case Tuple{+z, +h}:
      Fi.view(0n, bs, two, z, h, {==})

def fits(+bs: Mm.Buffers, +two: Nat, f: Hp.Ex(U32, z => Fi.Fine(bs, two, z))) -> A.Fits(two):
  match f:
    case Tuple{_, Tuple{_, Tuple{_, h}}}:
      h

def silent(+bs: Mm.Buffers, +two: Nat, f: Hp.Ex(U32, z => Fi.Fine(bs, two, z)), +b: Fi.Behind(bs, two)) -> Fi.Silent(63n, bs, two):
  match f:
    case Tuple{+z, +h}:
      Fi.silent(63n, bs, two, z, h, b, {==})

# LEMMA
def rest(+g: N.Prog, +bs: Mm.Buffers, +f: Hp.Ex(U32, z => Fi.Fine(bs, N.Prog.two(g), z)), +b: Fi.Behind(bs, N.Prog.two(g))) -> A.Rest(g, 0, 0, 1n, bs):
  +two = N.Prog.two(g)
  +z = {Fi.zero.first(128n, bs, two, b, {==}) : Fi.Zero(128n, bs, two)}
  +v = {Fi.Slice(bs, 0n, two) : Mm.Buffers}
  +zv = {zeros(bs, two, f, b) : Fi.Zero(128n, v, two)}
  +o = {silent(bs, two, f, b) : Fi.Silent(63n, bs, two)}
  (((fits(bs, two, f), {==}), (quiet(63n, N.Prog.nums(g), two, bs, o), ((v, (view(bs, two, f), (0, (link(109, v, two, zv, {==}), Inr{({==}, {==})})))), Unit{}))),
    ((link(G.At.epochs(), bs, two, z, {==}), (Inl{({==}, (0, (link(G.At.width(), bs, two, z, {==}), {==})))}, link(G.At.pieces(), bs, two, z, {==}))),
      ({==}, (link(G.At.parity(), bs, two, z, {==}), Fi.banks(63n, bs, two, z, {==}, o)))))

# LEMMA
def blank(+v: Mm.Buffers, +two: Nat, +z: Fi.Zero(128n, v, two)) -> So.Blank(v, two):
  (((link(17, v, two, z, {==}), (link(20, v, two, z, {==}), (link(21, v, two, z, {==}), (link(44, v, two, z, {==}), link(45, v, two, z, {==}))))),
    (((link(G.At.park(), v, two, z, {==}), link(G.At.echo(), v, two, z, {==})), ((0, (link(G.At.mode(), v, two, z, {==}), Inr{{==}})), (link(G.At.epoch(), v, two, z, {==}), {==}))),
      ((0, (link(G.At.class(), v, two, z, {==}), {==})), (link(G.At.ground(), v, two, z, {==}), (link(G.At.hole(), v, two, z, {==}), (link(G.At.last(), v, two, z, {==}), (link(G.At.used(), v, two, z, {==}), link(G.At.away.now(), v, two, z, {==})))))))),
    (link(G.At.asks(), v, two, z, {==}), link(G.At.short(), v, two, z, {==})))
