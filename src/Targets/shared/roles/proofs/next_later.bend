# roles: more steps before a stretch
# ==================================
#
# FACT later: what a stretch of a main with n steps comes to (Main.next of steps.bend) holds for k + n steps too, when k of them go before it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Ro
import ./state.bend as Sa
import ./steps.bend as St

def fuel(+b: Nat, +c: Nat, +k: Nat, +n: Nat, +m: Nat, +up: Gc.Le(Nat.add(k, b), c), h: St.Fuel(b, n, m)) -> St.Fuel(c, Nat.add(k, n), m):
  (+lt, +le) = h
  (K.lt.le.lt(m, n, Nat.add(k, n), lt, L.le.up(k, n)),
    L.lin([b, c, k, n, m], L.P{L.V{2n}, L.V{3n}}, L.P{L.V{1n}, L.V{4n}}, [L.F{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}, L.F{L.V{3n}, L.P{L.V{0n}, L.V{4n}}}], (up, (le, Unit{})), {==}))

def more(+b: Nat, +c: Nat, +k: Nat, +n: Nat, +e: Nt.Res, +up: Gc.Le(Nat.add(k, b), c), h: Ss.Ends.more(b, n, e)) -> Ss.Ends.more(c, Nat.add(k, n), e):
  (q, +lt) = h
  (q, K.le.lt(Nat.add(k, n), c, L.lin([b, c, k, n], L.P{L.C{1n}, L.P{L.V{2n}, L.V{3n}}}, L.V{1n}, [L.F{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{0n}}], (up, (K.lt.le(n, b, lt), Unit{})), {==})))

def ends(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: St.Far, +b: Nat, +c: Nat, +k: Nat, +n: Nat, +e: Nt.Res, +up: Gc.Le(Nat.add(k, b), c), h: St.Main.ends(names, r, run, t, a, b, n, e)) -> St.Main.ends(names, r, run, t, a, c, Nat.add(k, n), e):
  match h:
    case Inl{Inl{w}}:
      Inl{Inl{w}}
    case Inl{Inr{m}}:
      Inl{Inr{more(b, c, k, n, e, up, m)}}
    case Inr{x}:
      Inr{x}

def goes(+r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: St.Far, +b: Nat, +c: Nat, +k: Nat, +n: Nat, +e: Nt.Res, +up: Gc.Le(Nat.add(k, b), c), h: St.Main.goes(r, run, t, a, b, n, e)) -> St.Main.goes(r, run, t, a, c, Nat.add(k, n), e):
  (+p, (+d, (+rs, (+o, (+ws, (+h, (+m, (x, (f, more))))))))) = h
  (p, (d, (rs, (o, (ws, (h, (m, (x, (fuel(b, c, k, n, m, up, f), more)))))))))

def cut(+r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: St.Far, +b: Nat, +c: Nat, +k: Nat, +n: Nat, +e: Nt.Res, +up: Gc.Le(Nat.add(k, b), c), h: St.Main.cut(r, run, t, a, b, n, e)) -> St.Main.cut(r, run, t, a, c, Nat.add(k, n), e):
  (+p, (+v, (+y, (+f, (+j, (+rs, (+o, (+ws, (+h, (+m, (x, (u, more)))))))))))) = h
  (p, (v, (y, (f, (j, (rs, (o, (ws, (h, (m, (x, (fuel(b, c, k, n, m, up, u), more))))))))))))

# FACT: k steps go before it
def later(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: St.Far, +b: Nat, +c: Nat, +k: Nat, +n: Nat, +e: Nt.Res, +up: Gc.Le(Nat.add(k, b), c), h: St.Main.next(names, r, run, t, a, b, n, e)) -> St.Main.next(names, r, run, t, a, c, Nat.add(k, n), e):
  match h:
    case Inl{x}:
      Inl{ends(names, r, run, t, a, b, c, k, n, e, up, x)}
    case Inr{Inl{x}}:
      Inr{Inl{goes(r, run, t, a, b, c, k, n, e, up, x)}}
    case Inr{Inr{x}}:
      Inr{Inr{cut(r, run, t, a, b, c, k, n, e, up, x)}}
