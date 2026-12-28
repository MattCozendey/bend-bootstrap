# arrays: Rt.tidy.live, which looks for a mark
# ============================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_ops.bend as Ao
import ./arr_marks.bend as Mk

# n marks from x on are 0
def Zeros(n: Nat, +ws: List<&2, Nt.Wd>, +x: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Sp.And(A.Is(ws, x, Nt.Wd.num{0n}), Zeros(p, ws, 1n+x))

def Live.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.live()}) == Some{Rt.Fun.tidy.live()} : Maybe<&2, Nt.Fun>}

def Live.run(+k: Nat, +x: Nat, +e: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.tidy.live()}, [Nt.Wd.adr{x}, Nt.Wd.adr{e}], s, fs)

# the 1 + n marks from x on are 0, or one of them is perhaps 1
def Lives(+n: Nat, +ws: List<&2, Nt.Wd>, +x: Nat, +s: Nt.State, +r: Nt.Res) -> Data:
  Sp.Alt(Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}, Zeros(1n+n, ws, x)), {r == Nt.Res.ret{Nt.Wd.num{1n}, s} : Nt.Res})

# a mark is 1
def live.yes(s: Nt.State, +q: Nat, +x: Nat, +e: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Live.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in: Sp.Le(1n+x, A.Flat.end(f)), +i: A.Is(Nt.Flat.ws(f), x, Nt.Wd.num{1n})) -> {Live.run(1n+q, x, e, s, fs) == Nt.Res.ret{Nt.Wd.num{1n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D.fun.run(Rt.Fun.tidy.live(), q, [Nt.Wd.adr{x}, Nt.Wd.adr{e}], s0, fs, Nt.Res.ret{Nt.Wd.num{1n}, s0}, found, {==},
        (Nt.Wd.num{1n}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{x}}, x, Nt.Wd.num{1n}, hf, {==}, in, i), Inr{({==}, (Nt.Wd.num{1n}, ({==}, {==})))})))

def live.last(s: Nt.State, +q: Nat, +x: Nat, +e: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Live.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in: Sp.Le(1n+x, A.Flat.end(f)), +i: A.Is(Nt.Flat.ws(f), x, Nt.Wd.num{0n}), +eq: {x == e : Nat}) -> {Live.run(1n+q, x, e, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D.fun.run(Rt.Fun.tidy.live(), q, [Nt.Wd.adr{x}, Nt.Wd.adr{e}], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, s0}, found, {==},
        (Nt.Wd.num{0n}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{x}}, x, Nt.Wd.num{0n}, hf, {==}, in, i), Inl{({==},
          Inl{(O.some(Bool, Nat.is_eq(x, e), True{}, (%eq : {Nat.is_eq(x, _) == True{} : Bool}; K.eq.refl(x))), (Nt.Wd.num{0n}, ({==}, {==})))})})))

def live.next(s: Nt.State, +q: Nat, +x: Nat, +e: Nat, +f: Nt.Wd, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +found: Live.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +fx: {Nt.Nat.fits(1n+x) == True{} : Bool}, +in: Sp.Le(1n+x, A.Flat.end(f)), +i: A.Is(Nt.Flat.ws(f), x, Nt.Wd.num{0n}), +lt: Sp.Le(1n+x, e),
  h: {Live.run(q, 1n+x, e, s, fs) == o : Nt.Res}) -> {Live.run(1n+q, x, e, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D.fun.run(Rt.Fun.tidy.live(), q, [Nt.Wd.adr{x}, Nt.Wd.adr{e}], s0, fs, o, found, {==},
        (Nt.Wd.num{0n}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{x}}, x, Nt.Wd.num{0n}, hf, {==}, in, i), Inl{({==},
          Inr{(O.some(Bool, Nat.is_eq(x, e), False{}, M.ne.lt(x, e, lt)), ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{e}],
            (Ao.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+x}, Some{[Nt.Wd.adr{e}]}, [Nt.Wd.adr{e}], Ao.plus(x, 1n, 1n+x, {==}, fx), {==}), h)))})})))

def lives.up(+p: Nat, +ws: List<&2, Nt.Wd>, +x: Nat, +s: Nt.State, +r: Nt.Res, +o: Nt.Res, +i: A.Is(ws, x, Nt.Wd.num{0n}), up: @+w: Nt.Res -> {r == w : Nt.Res} -> {o == w : Nt.Res}, h: Lives(p, ws, 1n+x, s, r)) -> Lives(1n+p, ws, x, s, o):
  match h:
    case Inl{Tuple{e, z}}:
      Inl{(up(Nt.Res.ret{Nt.Wd.num{0n}, s}, e), (i, z))}
    case Inr{e}:
      Inr{up(Nt.Res.ret{Nt.Wd.num{1n}, s}, e)}

# LAW: Rt.tidy.live gives 0 only when the marks from x to e are 0
def live.run(n: Nat, +j: Nat, +x: Nat, +e: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Live.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +ee: {Nat.add(n, x) == e : Nat}, +hi: Sp.Le(1n+e, A.Flat.end(f)), h: Mk.Bits(1n+n, Nt.Flat.ws(f), x)) ->
  Lives(n, Nt.Flat.ws(f), x, s, Live.run(Nat.add(n, 1n+j), x, e, s, fs)):
  match n h:
    case 0n Tuple{Inl{+z}, _}:
      Inl{(live.last(s, j, x, e, f, fs, found, hf, (%Equal.sym(Nat, x, e, ee) : Sp.Le(1n+_, A.Flat.end(f)); hi), z, ee), (z, Unit{}))}
    case 0n Tuple{Inr{+z}, _}:
      Inr{live.yes(s, j, x, e, f, fs, found, hf, (%Equal.sym(Nat, x, e, ee) : Sp.Le(1n+_, A.Flat.end(f)); hi), z)}
    case 1n+(+p) Tuple{Inr{+z}, _}:
      Inr{live.yes(s, Nat.add(p, 1n+j), x, e, f, fs, found, hf, L.lin([p, x, e, A.Flat.end(f)], L.P{L.C{1n}, L.V{1n}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}], (L.le.eq(1n+Nat.add(p, x), e, ee), (hi, Unit{})), {==}), z)}
    case 1n+(+p) Tuple{Inl{+z}, more}:
      +end = A.Flat.end(f)
      +lt = {L.lin([p, x, e], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (L.le.eq(1n+Nat.add(p, x), e, ee), Unit{}), {==}) : Sp.Le(1n+x, e)}
      +in = {K.le.trans(1n+x, e, end, lt, K.le.trans(e, 1n+e, end, L.le.up(1n, e), hi)) : Sp.Le(1n+x, end)}
      lives.up(p, Nt.Flat.ws(f), x, s, Live.run(Nat.add(p, 1n+j), 1n+x, e, s, fs), Live.run(1n+Nat.add(p, 1n+j), x, e, s, fs), z,
        +w => g => live.next(s, Nat.add(p, 1n+j), x, e, f, w, fs, found, hf, Ft.below(1n+x, end, c, in), in, z, lt, g),
        live.run(p, j, 1n+x, e, s, f, fs, found, hf, c, Equal.trans(Nat, Nat.add(p, 1n+x), 1n+Nat.add(p, x), e, L.ring([p, x], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==}), ee), hi, more))
