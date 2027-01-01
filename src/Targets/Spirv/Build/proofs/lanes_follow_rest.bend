import Base
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_rest.bend as Lr
import ./lanes_follow_way.bend as Fw

# Rest.law of ./lanes_follow_way.bend
# ===================================

def status(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, p: N.Break.puts(v, w, two)) -> S.Control.is(w, 0, 0):
  (p0, _) = p
  (a, _) = p0
  a

def grown(+v: Mm.Buffers, +w: Mm.Buffers, p: N.Break.grown(v, w)) -> S.Control.is(v, 0, 0):
  (a, _) = p
  a

def ready(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, g: N.Break.grown(v, w), u: N.Unread(waits, v, w), +p: N.Break.puts(v, w, two), a: F.Answers(Md.Has.host(most), most, v, w), h: Fw.Ready(two, most, n, waits, Con{w, hs}, us, m, d, v)) ->
  Fw.Ready(two, most, n, waits, hs, us, m, d, w):
  (f, h1) = h
  (s, h2) = h1
  (h3, l) = h2
  (_, r) = h3
  (f, (Lr.rest(Md.Has.host(most), most, two, n, waits, hs, m, v, w, grown(v, w, g), u, p, a, s), ((status(v, w, two, p), r), l)))

# LAW, found
def rest() -> Fw.Rest.law():
  +two => +most => +n => +waits => +hs => +us => +m => +d => +v => +w => _ => g => u => +p => a => h =>
    ready(two, most, n, waits, hs, us, m, d, v, w, g, u, p, a, h)
