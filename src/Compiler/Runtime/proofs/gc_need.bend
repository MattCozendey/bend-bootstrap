# collector: the memory that a collection asks for
# ================================================
#
# For a run in the bounds of Lim.most{l, a0}. The numbers of the layout are variables
# here: O the first word of the old space, S spare, K slack, Y the nursery, G the words of
# a grow, P those of the largest memory; H is half of 40 + l.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_free.bend as Fe
import ./gc_ensure.bend as En
import ../../../Shared/proofs/nums.bend as Nu

# Sums
# ----

# the numbers [l, a0, O, S, K, Y, G, H, P, full]
def Few(+l: Nat, +a0: Nat, +o: Nat, +s: Nat, +k: Nat, +y: Nat, +g: Nat, +h: Nat, +p: Nat, +full: Nat) -> Data:
  Sp.And(Sp.Le(full, Nat.add(o, Nat.add(Nat.add(Nu.n40(), l), Nat.add(h, k)))), Sp.And(Sp.Le(Nat.add(h, h), Nat.add(Nu.n40(), l)),
    Sp.Le(Nat.add(Nat.mul(3n, l), Nat.add(Nat.mul(2n, a0), Nat.add(o, Nat.add(Nat.mul(2n, Nat.add(k, Nat.add(y, s))), Nat.add(Nu.n240(), g))))), p)))

def Need.sum() -> L.E:
  +z = {L.C{0n} : L.E}
  +x = {L.P{L.V{4n}, L.P{L.V{5n}, L.V{3n}}} : L.E}
  L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, z}}}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, z}}, L.P{L.V{2n}, L.P{L.P{x, L.P{x, z}}, L.P{L.C{Nu.n240()}, L.V{6n}}}}}}

def Full.fact() -> L.F:
  L.F{L.V{9n}, L.P{L.V{2n}, L.P{L.P{L.C{Nu.n40()}, L.V{0n}}, L.P{L.V{7n}, L.V{4n}}}}}

def Half.fact() -> L.F:
  L.F{L.P{L.V{7n}, L.V{7n}}, L.P{L.C{Nu.n40()}, L.V{0n}}}

def Need.fact() -> L.F:
  L.F{Need.sum(), L.V{8n}}

# Rt.reserve: a copy of the nursery and the n roots
def need.reserve(+l: Nat, +a0: Nat, +o: Nat, +s: Nat, +k: Nat, +y: Nat, +g: Nat, +h: Nat, +p: Nat, +full: Nat, +few: Few(l, a0, o, s, k, y, g, h, p, full), +r: Nat, +used: Nat, +n: Nat,
  +fr: Sp.Le(r, Nat.add(s, Nat.add(a0, full))), +fu: Sp.Le(used, y), +fn: Sp.Le(n, Nu.n40())) -> Sp.Le(Nat.add(g, Nat.add(used, Nat.add(n, r))), p):
  (f1, (f5, f6)) = few
  L.lin([l, a0, o, s, k, y, g, h, p, full, r, used, n], L.P{L.V{6n}, L.P{L.V{11n}, L.P{L.V{12n}, L.V{10n}}}}, L.V{8n},
    [Full.fact(), Half.fact(), Need.fact(), L.F{L.V{10n}, L.P{L.V{3n}, L.P{L.V{1n}, L.V{9n}}}}, L.F{L.V{11n}, L.V{5n}}, L.F{L.V{12n}, L.C{Nu.n40()}}], (f1, (f5, (f6, (fr, (fu, (fn, Unit{})))))), {==})

# Rt.major: a copy of the old space, from o to t, and the roots
def need.major(+l: Nat, +a0: Nat, +o: Nat, +s: Nat, +k: Nat, +y: Nat, +g: Nat, +h: Nat, +p: Nat, +full: Nat, +few: Few(l, a0, o, s, k, y, g, h, p, full), +r: Nat, +used: Nat, +n: Nat, +t: Nat, +d: Nat,
  +fr: Sp.Le(r, Nat.add(s, Nat.add(a0, full))), +fu: Sp.Le(used, y), +fn: Sp.Le(n, Nu.n40()), +ft: Sp.Le(t, Nat.add(used, Nat.add(n, r))), +fd: Sp.Le(Nat.add(o, d), t)) -> Sp.Le(Nat.add(g, Nat.add(d, Nat.add(n, t))), p):
  (f1, (f5, f6)) = few
  +ar = {L.F{L.V{10n}, L.P{L.V{3n}, L.P{L.V{1n}, L.V{9n}}}} : L.F}
  +au = {L.F{L.V{11n}, L.V{5n}} : L.F}
  +an = {L.F{L.V{12n}, L.C{Nu.n40()}} : L.F}
  +at = {L.F{L.V{13n}, L.P{L.V{11n}, L.P{L.V{12n}, L.V{10n}}}} : L.F}
  L.lin([l, a0, o, s, k, y, g, h, p, full, r, used, n, t, d], L.P{L.V{6n}, L.P{L.V{14n}, L.P{L.V{12n}, L.V{13n}}}}, L.V{8n},
    [Full.fact(), Full.fact(), Half.fact(), Need.fact(), ar, ar, au, au, an, an, an, at, at, L.F{L.P{L.V{2n}, L.V{14n}}, L.V{13n}}],
    (f1, (f1, (f5, (f6, (fr, (fr, (fu, (fu, (fn, (fn, (fn, (ft, (ft, (fd, Unit{})))))))))))))), {==})

# Rt.room: a words past t, and the spare ones
def need.room(+l: Nat, +a0: Nat, +o: Nat, +s: Nat, +k: Nat, +y: Nat, +g: Nat, +h: Nat, +p: Nat, +full: Nat, +few: Few(l, a0, o, s, k, y, g, h, p, full), +t: Nat, +a: Nat, +ft: Sp.Le(t, full), +fa: Sp.Le(a, a0)) ->
  Sp.Le(Nat.add(g, Nat.add(s, Nat.add(a, t))), p):
  (f1, (f5, f6)) = few
  L.lin([l, a0, o, s, k, y, g, h, p, full, t, a], L.P{L.V{6n}, L.P{L.V{3n}, L.P{L.V{11n}, L.V{10n}}}}, L.V{8n},
    [Full.fact(), Half.fact(), Need.fact(), L.F{L.V{10n}, L.V{9n}}, L.F{L.V{11n}, L.V{1n}}], (f1, (f5, (f6, (ft, (fa, Unit{}))))), {==})

def half.mono(a: Nat, b: Nat, h: Sp.Le(a, b)) -> Sp.Le(Nt.Nat.half(a), Nt.Nat.half(b)):
  match a b:
    case 0n +b0:
      K.le.of_zero(Nt.Nat.half(b0))
    case 1n +b0:
      K.le.of_zero(Nt.Nat.half(b0))
    case 2n+(+p) 0n:
      K.ff(Sp.Le(1n+Nt.Nat.half(p), 0n), h)
    case 2n+(+p) 1n:
      K.ff(Sp.Le(1n+Nt.Nat.half(p), 0n), h)
    case 2n+p 2n+q:
      half.mono(p, q, h)

# Reg.full after Rt.major, which kept u words
def need.full(+l: Nat, +o: Nat, +k: Nat, +u: Nat, +fu: Sp.Le(u, Nat.add(Nu.n40(), l))) -> Sp.Le(Nat.add(k, Nat.add(Nt.Nat.half(u), Nat.add(u, o))), Nat.add(o, Nat.add(Nat.add(Nu.n40(), l), Nat.add(Nt.Nat.half(Nat.add(Nu.n40(), l)), k)))):
  L.lin([l, o, k, u, Nt.Nat.half(u), Nt.Nat.half(Nat.add(Nu.n40(), l))], L.P{L.V{2n}, L.P{L.V{4n}, L.P{L.V{3n}, L.V{1n}}}}, L.P{L.V{1n}, L.P{L.P{L.C{Nu.n40()}, L.V{0n}}, L.P{L.V{5n}, L.V{2n}}}},
    [L.F{L.V{3n}, L.P{L.C{Nu.n40()}, L.V{0n}}}, L.F{L.V{4n}, L.V{5n}}], (fu, (half.mono(u, Nat.add(Nu.n40(), l), fu), Unit{})), {==})
