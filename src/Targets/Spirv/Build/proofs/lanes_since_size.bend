# A walk keeps the size of control
# ================================
#
# LEMMA since: after any turns since the call (N.Since) the buffer 0 has the size that it had there.
import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_follow_keeps.bend as Fk
import ./lanes_scan_state.bend as Ss

def Vs() -> Data:
  List<&2, U32>

def Same(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  {W.Size(w, 0) == W.Size(v, 0) : Maybe<&2, U32>}

def trans(+v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, a: Same(v, u), b: Same(u, w)) -> Same(v, w):
  Equal.trans(Maybe<&2, U32>, W.Size(w, 0), W.Size(u, 0), W.Size(v, 0), b, a)

def turned(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: N.Turned(two, vs, v, ws, u)) -> Same(v, u):
  (_, r) = h
  Fk.run.size(vs, v, ws, u, r, 0)

def puts(+v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, h: N.Break.puts(v, u, two)) -> Same(v, u):
  (_, (_, s)) = h
  s

def within(j: Nat, +waits: Bool, +last: Bool, +l: Nat, +g: N.Prog, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: N.Within.go(j, waits, last, l, g, vs, v, d, w, hs)) -> Same(v, w):
  match j h:
    case 0n Tuple{_, Tuple{+e, _}}:
      %Equal.sym(Mm.Buffers, w, v, e) : Same(v, _)
      {==}
    case 1n+k Inl{Tuple{+ws, Tuple{+u, Tuple{+gs, Tuple{Tuple{+t, _}, Tuple{_, r}}}}}}:
      trans(v, u, w, turned(N.Prog.two(g), vs, v, ws, u, t), within(k, False{}, last, l, g, ws, u, d, w, gs, r))
    case 1n+k Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{+b, _}, r}}}}}:
      trans(v, u, w, Ss.size(N.Prog.two(g), vs, v, ws, u, 0, b), within(k, False{}, last, l, g, ws, u, d, w, hs, r))
    case 1n+k Inr{Inr{Tuple{+u, Tuple{+b, Tuple{Tuple{+p, _}, r}}}}}:
      trans(v, u, w, puts(v, u, N.Prog.two(g), p), within(k, b, last, l, g, vs, u, d, w, hs, r))

def since.go(j: Nat, +waits: Bool, +last: Bool, +l: Nat, +g: N.Prog, +vs: Vs(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: N.Since.go(j, waits, last, l, g, vs, v, d, w, hs)) -> Same(v, w):
  match j h:
    case 0n h:
      within(0n, waits, last, l, g, vs, v, d, w, hs, h)
    case 1n+(+k) Inl{r}:
      within(1n+k, waits, last, l, g, vs, v, d, w, hs, r)
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{+t, _}, r}}}}}:
      trans(v, u, w, turned(N.Prog.two(g), vs, v, ws, u, t), since.go(k, False{}, last, l, g, ws, u, d, w, hs, r))
    case 1n+(+k) Inr{Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{+b, _}, r}}}}}}:
      trans(v, u, w, Ss.size(N.Prog.two(g), vs, v, ws, u, 0, b), since.go(k, False{}, last, l, g, ws, u, d, w, hs, r))
    case 1n+(+k) Inr{Inr{Inr{Tuple{+u, Tuple{+b, Tuple{Tuple{+p, _}, r}}}}}}:
      trans(v, u, w, puts(v, u, N.Prog.two(g), p), since.go(k, b, last, l, g, vs, u, d, w, hs, r))

# LEMMA
def since(+j: Nat, +l: Nat, +g: N.Prog, +c: S.Cpu, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +last: Bool, +hs: N.Halfs(), h: N.Since(j, l, g, c, v, d, w, last, hs)) -> {W.Size(w, 0) == W.Size(v, 0) : Maybe<&2, U32>}:
  since.go(j, False{}, last, l, g, S.Cpu.vars(c, Gr.U(N.Prog.two(g))), v, d, w, hs, h)
