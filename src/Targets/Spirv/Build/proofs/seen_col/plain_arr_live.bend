# arr_live.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_live.bend as Me0
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/arr_marks.bend as Mk

def Live.run(+own9: Gv9.Low, +k: Nat, +x: Nat, +e: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.tidy.live()}, [Nt.Wd.adr{x}, Nt.Wd.adr{e}], s, fs)

def live.yes(+own9: Gv9.Low, s: Nt.State, +q: Nat, +x: Nat, +e: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Live.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in: Sp.Le(1n+x, A.Flat.end(f)), +i: A.Is(Nt.Flat.ws(f), x, Nt.Wd.num{1n})) -> {Live.run(own9, 1n+q, x, e, s, fs) == Nt.Res.ret{Nt.Wd.num{1n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D0.fun.run(own9, Rt.Fun.tidy.live(), q, [Nt.Wd.adr{x}, Nt.Wd.adr{e}], s0, fs, Nt.Res.ret{Nt.Wd.num{1n}, s0}, found, {==},
        (Nt.Wd.num{1n}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{x}}, x, Nt.Wd.num{1n}, hf, {==}, in, i), Inr{({==}, (Nt.Wd.num{1n}, ({==}, {==})))})), {==})

def live.last(+own9: Gv9.Low, s: Nt.State, +q: Nat, +x: Nat, +e: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Live.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in: Sp.Le(1n+x, A.Flat.end(f)), +i: A.Is(Nt.Flat.ws(f), x, Nt.Wd.num{0n}), +eq: {x == e : Nat}) -> {Live.run(own9, 1n+q, x, e, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D0.fun.run(own9, Rt.Fun.tidy.live(), q, [Nt.Wd.adr{x}, Nt.Wd.adr{e}], s0, fs, Nt.Res.ret{Nt.Wd.num{0n}, s0}, found, {==},
        (Nt.Wd.num{0n}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{x}}, x, Nt.Wd.num{0n}, hf, {==}, in, i), Inl{({==},
          Inl{(O.some(Bool, Nat.is_eq(x, e), True{}, (%eq : {Nat.is_eq(x, _) == True{} : Bool}; K.eq.refl(x))), (Nt.Wd.num{0n}, ({==}, {==})))})})), {==})

def live.next(+own9: Gv9.Low, s: Nt.State, +q: Nat, +x: Nat, +e: Nat, +f: Nt.Wd, +o: Nt.Res, +fs: List<&2, Nt.Fun>, +found: Me0.Live.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +fx: {Nt.Nat.fits(1n+x) == True{} : Bool}, +in: Sp.Le(1n+x, A.Flat.end(f)), +i: A.Is(Nt.Flat.ws(f), x, Nt.Wd.num{0n}), +lt: Sp.Le(1n+x, e),
  h: {Live.run(own9, q, 1n+x, e, s, fs) == o : Nt.Res}) -> {Live.run(own9, 1n+q, x, e, s, fs) == o : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      D0.fun.run(own9, Rt.Fun.tidy.live(), q, [Nt.Wd.adr{x}, Nt.Wd.adr{e}], s0, fs, o, found, {==},
        (Nt.Wd.num{0n}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{x}}, x, Nt.Wd.num{0n}, hf, {==}, in, i), Inl{({==},
          Inr{(O.some(Bool, Nat.is_eq(x, e), False{}, M.ne.lt(x, e, lt)), ([Nt.Wd.adr{1n+x}, Nt.Wd.adr{e}],
            (Ao.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+x}, Some{[Nt.Wd.adr{e}]}, [Nt.Wd.adr{e}], Ao.plus(x, 1n, 1n+x, {==}, fx), {==}), h)))})})), {==})

def live.run(+own9: Gv9.Low, n: Nat, +j: Nat, +x: Nat, +e: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Me0.Live.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +ee: {Nat.add(n, x) == e : Nat}, +hi: Sp.Le(1n+e, A.Flat.end(f)), h: Mk.Bits(1n+n, Nt.Flat.ws(f), x)) ->
  Me0.Lives(n, Nt.Flat.ws(f), x, s, Live.run(own9, Nat.add(n, 1n+j), x, e, s, fs)):
  match n h:
    case 0n Tuple{Inl{+z}, _}:
      Inl{(live.last(own9, s, j, x, e, f, fs, found, hf, (%Equal.sym(Nat, x, e, ee) : Sp.Le(1n+_, A.Flat.end(f)); hi), z, ee), (z, Unit{}))}
    case 0n Tuple{Inr{+z}, _}:
      Inr{live.yes(own9, s, j, x, e, f, fs, found, hf, (%Equal.sym(Nat, x, e, ee) : Sp.Le(1n+_, A.Flat.end(f)); hi), z)}
    case 1n+(+p) Tuple{Inr{+z}, _}:
      Inr{live.yes(own9, s, Nat.add(p, 1n+j), x, e, f, fs, found, hf, L.lin([p, x, e, A.Flat.end(f)], L.P{L.C{1n}, L.V{1n}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}], (L.le.eq(1n+Nat.add(p, x), e, ee), (hi, Unit{})), {==}), z)}
    case 1n+(+p) Tuple{Inl{+z}, more}:
      +end = A.Flat.end(f)
      +lt = {L.lin([p, x, e], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (L.le.eq(1n+Nat.add(p, x), e, ee), Unit{}), {==}) : Sp.Le(1n+x, e)}
      +in = {K.le.trans(1n+x, e, end, lt, K.le.trans(e, 1n+e, end, L.le.up(1n, e), hi)) : Sp.Le(1n+x, end)}
      Me0.lives.up(p, Nt.Flat.ws(f), x, s, Live.run(own9, Nat.add(p, 1n+j), 1n+x, e, s, fs), Live.run(own9, 1n+Nat.add(p, 1n+j), x, e, s, fs), z,
        +w => g => live.next(own9, s, Nat.add(p, 1n+j), x, e, f, w, fs, found, hf, Ft.below(1n+x, end, c, in), in, z, lt, g),
        live.run(own9, p, j, 1n+x, e, s, f, fs, found, hf, c, Equal.trans(Nat, Nat.add(p, 1n+x), 1n+Nat.add(p, x), e, L.ring([p, x], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==}), ee), hi, more))
