# The host answers between two dispatches, and the first module is behind a call
# ==============================================================================
#
# The walk since the call (N.Since) has a break where a dispatch ended. LEMMA walk: a break at its end. LEMMA stands: so the state Stands of lanes_solo_call.bend holds of the buffers with the answer. What the host writes are acts of
# lanes_boots_act.bend: with no question, or with one for pages.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ./lanes_apart.bend as Ap
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_boots.bend as B
import ./lanes_walk_more.bend as Wm
import ./lanes_solo_call.bend as Ca

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# The walk
# --------

def within(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +vs: Wm.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +u: Mm.Buffers, +next: Bool, +p: N.Break.puts(w, u, N.Prog.two(g)), +q: N.Break.next(la, w, u, next), +sv: N.Served(l, w, u), h: N.Within.go(j, a, la, l, g, vs, v, d, w, hs)) ->
  N.Within.go(1n+j, a, next, l, g, vs, v, d, u, hs):
  match j h:
    case 0n Tuple{e, Tuple{+e2, Tuple{c, +e3}}}:
      Inr{Inr{(u, (next, (((%e2 : N.Break.puts(_, u, N.Prog.two(g)); p), ((%e3 : N.Break.next(_, v, u, next); (%e2 : N.Break.next(la, _, u, next); q)), (%e2 : N.Served(l, _, u); sv))), (e, ({==}, (c, {==}))))))}}
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u1, Tuple{+gs, Tuple{r, Tuple{e, rest}}}}}}:
      Inl{(ws, (u1, (gs, (r, (e, within(k, False{}, la, l, g, ws, u1, d, w, gs, u, next, p, q, sv, rest))))))}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u1, Tuple{r, rest}}}}}:
      Inr{Inl{(ws, (u1, (r, within(k, False{}, la, l, g, ws, u1, d, w, hs, u, next, p, q, sv, rest))))}}
    case 1n+(+k) Inr{Inr{Tuple{+u1, Tuple{+b, Tuple{r, rest}}}}}:
      Inr{Inr{(u1, (b, (r, within(k, b, la, l, g, vs, u1, d, w, hs, u, next, p, q, sv, rest))))}}

# LEMMA
def walk(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +vs: Wm.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +u: Mm.Buffers, +next: Bool, +p: N.Break.puts(w, u, N.Prog.two(g)), +q: N.Break.next(la, w, u, next), +sv: N.Served(l, w, u), h: N.Since.go(j, a, la, l, g, vs, v, d, w, hs)) ->
  N.Since.go(1n+j, a, next, l, g, vs, v, d, u, hs):
  match j h:
    case 0n Tuple{e, Tuple{+e2, Tuple{c, +e3}}}:
      Inr{Inr{Inr{(u, (next, (((%e2 : N.Break.puts(_, u, N.Prog.two(g)); p), ((%e3 : N.Break.next(_, v, u, next); (%e2 : N.Break.next(la, _, u, next); q)), (%e2 : N.Served(l, _, u); sv))), (e, ({==}, (c, {==}))))))}}}
    case 1n+(+k) Inl{x}:
      Inl{within(1n+k, a, la, l, g, vs, v, d, w, hs, u, next, p, q, sv, x)}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u1, Tuple{r, rest}}}}}:
      Inr{Inl{(ws, (u1, (r, walk(k, False{}, la, l, g, ws, u1, d, w, hs, u, next, p, q, sv, rest))))}}
    case 1n+(+k) Inr{Inr{Inl{Tuple{+ws, Tuple{+u1, Tuple{r, rest}}}}}}:
      Inr{Inr{Inl{(ws, (u1, (r, walk(k, False{}, la, l, g, ws, u1, d, w, hs, u, next, p, q, sv, rest))))}}}
    case 1n+(+k) Inr{Inr{Inr{Tuple{+u1, Tuple{+b, Tuple{r, rest}}}}}}:
      Inr{Inr{Inr{(u1, (b, (r, walk(k, b, la, l, g, vs, u1, d, w, hs, u, next, p, q, sv, rest))))}}}

# The memory
# ----------

# all words that the memory of w has are in u too, and it is no shorter
def Longer(+w: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, n => Hp.Ex(U32, n2 => Gc.And(Gc.And({W.Size(w, 1) == Some{n} : Mu()}, {W.Size(u, 1) == Some{n2} : Mu()}), Gc.Le(U32.to_nat(U32.shrn(n, 1n)), U32.to_nat(U32.shrn(n2, 1n))))))

# a word that is there stays
def Stays(+w: Mm.Buffers, +u: Mm.Buffers, +i: U32) -> Type:
  @+x: U32 -> {Me.Read(w, 1, i) == Some{x} : Mu()} -> {Me.Read(u, 1, i) == Some{x} : Mu()}

def size.one(+w: Mm.Buffers, +n: U32, +m: U32, a: {W.Size(w, 1) == Some{n} : Mu()}, b: {W.Size(w, 1) == Some{m} : Mu()}) -> {n == m : U32}:
  K.some.inj(U32, n, m, Equal.trans(Mu(), Some{n}, W.Size(w, 1), Some{m}, Equal.sym(Mu(), W.Size(w, 1), Some{n}, a), b))

def real(+y: Rt.Layout, +c: S.Cells, +w: Mm.Buffers, +u: Mm.Buffers, l: Longer(w, u), h: N.Cells.real(y, w, c)) -> N.Cells.real(y, u, c):
  match c l h:
    case S.Cells{_, +shown, +notes, +ss} Tuple{+n, Tuple{+n2, Tuple{Tuple{+s1, s2}, +le}}} Tuple{a, Tuple{+m, Tuple{b, d}}}:
      +ps = {List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y))) : List<&2, Gc.Spot>}
      (a, (n2, (s2, Ap.within.up(ps, 0n, U32.to_nat(U32.shrn(m, 1n)), U32.to_nat(U32.shrn(n2, 1n)), (%size.one(w, n, m, s1, b) : Gc.Le(U32.to_nat(U32.shrn(_, 1n)), U32.to_nat(U32.shrn(n2, 1n))); le), d))))

