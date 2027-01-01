# The words that Halt reads
# =========================
#
# Hr.Ready of ./lanes_halt_run.bend names 26 words. Here they are the words that are there, as in ./lanes_home_kept.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/halt_text.bend as Ht
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S
import ./lanes_halt_run.bend as Hr
import ./lanes_halt_same.bend as Hx
import ./lanes_home_kept.bend as Hk

def Vals.of(+v: Mm.Buffers, +two: Nat) -> Hr.Vals:
  Hr.Vals{Hk.link(v, two, G.At.last()), Hk.link(v, two, G.At.ground()), Hk.link(v, two, G.At.hole()), Hk.link(v, two, G.At.many()), Hk.link(v, two, G.At.used()), Hk.link(v, two, U32.inc(G.At.used())), Hk.link(v, two, G.At.away.now()), Hk.link(v, two, G.At.epoch()), Hk.link(v, two, G.At.mode()), Hk.link(v, two, G.At.echo()), Hk.link(v, two, G.At.class()), Hk.ctl(v, 24), Hk.ctl(v, G.Pages.all()), Hk.ctl(v, 16), Hk.ctl(v, 18), Hk.ctl(v, 20), Hk.ctl(v, 22), Hk.ctl(v, 26), Hk.ctl(v, 23), Hk.ctl(v, 27), Hk.ctl(v, G.Reg.start()), Hk.ctl(v, G.Reg.lim()), Hk.ctl(v, G.Reg.old()), Hk.ctl(v, G.Reg.gaps()), Hk.ctl(v, G.Reg.slide()), Hk.ctl(v, G.Host.stops())}

def all(+two: Nat, +v: Mm.Buffers, +h: Hk.Long(two, v)) -> V.All(Hr.Before(Vals.of(v, two)), Ln.Areas(Ln.Halves(two)), 0, v):
  ((Hk.link.at(two, v, 127n, {==}, h), {==}), ((Hk.link.at(two, v, 124n, {==}, h), {==}), ((Hk.link.at(two, v, 125n, {==}, h), {==}), ((Hk.link.at(two, v, 55n, {==}, h), {==}), ((Hk.link.at(two, v, 80n, {==}, h), {==}), ((Hk.link.at(two, v, 81n, {==}, h), {==}), ((Hk.link.at(two, v, 84n, {==}, h), {==}), ((Hk.link.at(two, v, 47n, {==}, h), {==}), ((Hk.link.at(two, v, 49n, {==}, h), {==}), ((Hk.link.at(two, v, 104n, {==}, h), {==}), ((Hk.link.at(two, v, 100n, {==}, h), {==}), ((Hk.ctl.at(two, v, 24n, {==}, h), {==}), ((Hk.ctl.at(two, v, 34n, {==}, h), {==}), ((Hk.ctl.at(two, v, 16n, {==}, h), {==}), ((Hk.ctl.at(two, v, 18n, {==}, h), {==}), ((Hk.ctl.at(two, v, 20n, {==}, h), {==}), ((Hk.ctl.at(two, v, 22n, {==}, h), {==}), ((Hk.ctl.at(two, v, 26n, {==}, h), {==}), ((Hk.ctl.at(two, v, 23n, {==}, h), {==}), ((Hk.ctl.at(two, v, 27n, {==}, h), {==}), ((Hk.ctl.at(two, v, 40n, {==}, h), {==}), ((Hk.ctl.at(two, v, 50n, {==}, h), {==}), ((Hk.ctl.at(two, v, 42n, {==}, h), {==}), ((Hk.ctl.at(two, v, 44n, {==}, h), {==}), ((Hk.ctl.at(two, v, 56n, {==}, h), {==}), ((Hk.ctl.at(two, v, 12n, {==}, h), {==}), Unit{}))))))))))))))))))))))))))

def Facts.at(+vs: List<&2, U32>, +two: Nat, +m: U32, +pc: U32, +wi: U32) -> Data:
  Le.Has.all(V.Un(Ht.Facts(0, 0, m, pc, wi), Ln.Areas(Ln.Halves(two))), vs)

# LEMMA
def ready(+two: Nat, +v: Mm.Buffers, +vs: List<&2, U32>, +n: U32, +m: U32, +pc: U32, +wi: U32, +h: Hk.Long(two, v), +rm: Le.Room(vs), +f: Facts.at(vs, two, m, pc, wi)) -> Hr.Ready(Vals.of(v, two), vs, v, two, n, 0, m, pc, wi):
  (Hk.small(two, v, h), (rm, (f, all(two, v, h))))

# LEMMA: the class that is said
def class(+two: Nat, +v: Mm.Buffers, +c: U32, +h: S.Link.is(v, two, G.At.class(), c)) -> {Hx.Class(Vals.of(v, two)) == c : U32}:
  Hk.val.eq(v, 0, U32.add(Gr.U(Sl.Slice.links(two)), G.At.class()), c, h)
