# gc_copy.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/gc_copy.bend as Me0
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ./plain_gc_ops.bend as O0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M

def Next(+own9: Gv9.Low, +q: Nat, +all: Nat, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +a: Nat, +b: Nat, +end: Nat) -> Type:
  @+p: Nat -> @+m: List<&2, Nt.Wd> -> {4n+p == all : Nat} -> Me0.Fine(p, 4n+a, 4n+b, end) -> {Sp0.Fn.run(own9, q, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{4n+a}, Nt.Wd.adr{4n+b}, Nt.Wd.num{p}], Hp.State.of(m, r, g), fs) == Me0.Done(p, m, r, g, 4n+a, 4n+b) : Nt.Res}

def Rest(+own9: Gv9.Low, +j: Nat, +i: Nat, +p: Nat, +q: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +a: Nat, +b: Nat, +n: Nat) -> Data:
  D0.Does(own9, Rt.Copy.words(j, i, Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.Ret(Nt.Wd.num{0n}), Me0.Go()), q, [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs, Me0.Done(p, m, r, g, Nat.add(i, a), Nat.add(i, b)))

def copy.jump(+own9: Gv9.Low, +p: Nat, +q: Nat, +all: Nat, +sum: {4n+p == all : Nat}, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +a: Nat, +b: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +fine: Me0.Fine(p, 4n+a, 4n+b, end), next: Next(own9, q, all, r, g, fs, a, b, end)) ->
  Rest(own9, 0n, 4n, p, q, m, r, g, fs, a, b, 4n+p):
  +le = L.fst(Sp.Le(Nat.add(p, 4n+a), 4n+b), Sp.Le(Nat.add(p, 4n+b), end), fine)
  +hi = L.snd(Sp.Le(Nat.add(p, 4n+a), 4n+b), Sp.Le(Nat.add(p, 4n+b), end), fine)
  +fb = {L.F{L.P{L.V{0n}, L.P{L.C{4n}, L.V{2n}}}, L.V{3n}} : L.F}
  +fa = {L.F{L.P{L.V{0n}, L.P{L.C{4n}, L.V{1n}}}, L.P{L.C{4n}, L.V{2n}}} : L.F}
  ([Nt.Wd.adr{4n+a}, Nt.Wd.adr{4n+b}, Nt.Wd.num{p}],
    (Me0.three(Nt.Op.fit(Nt.Nat.fits(4n+a), Nt.Wd.adr{4n+a}), Nt.Op.fit(Nt.Nat.fits(4n+b), Nt.Wd.adr{4n+b}), Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{4n+p}, Nt.Wd.num{4n}), Nt.Wd.adr{4n+a}, Nt.Wd.adr{4n+b}, Nt.Wd.num{p},
        O.fit.yes(Nt.Wd.adr{4n+a}, Nt.Nat.fits(4n+a), Ft.below(4n+a, end, c, L.lin([p, a, b, end], L.P{L.C{4n}, L.V{1n}}, L.V{3n}, [fa, fb], (le, (hi, Unit{})), {==}))),
        O.fit.yes(Nt.Wd.adr{4n+b}, Nt.Nat.fits(4n+b), Ft.below(4n+b, end, c, L.lin([p, a, b, end], L.P{L.C{4n}, L.V{2n}}, L.V{3n}, [fb], (hi, Unit{}), {==}))),
        Me0.less(4n, p, Ft.below(p, end, c, L.lin([p, a, b, end], L.V{0n}, L.V{3n}, [fb], (hi, Unit{}), {==})))),
      next(p, m, sum, fine)))

def words.run(+own9: Gv9.Low, j: Nat, +i: Nat, p: Nat, +q: Nat, +all: Nat, +sum: {Nat.add(i, p) == all : Nat}, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +a: Nat, +b: Nat, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
  +c: Ft.Cap(Sp.Pages.most(), end), +fine: Me0.Fine(p, Nat.add(i, a), Nat.add(i, b), end), +two: Sp.Le(Gv9.Lo(own9), b), +four: {Nat.add(j, i) == 4n : Nat}, next: Next(own9, q, all, r, g, fs, a, b, end), +low9: Sp.Le(Gv9.Lo(own9), a), +fr9: Gv9.Free(own9, Nat.add(i, b), p), +fl9: Gv9.Free(own9, Nat.add(i, a), p)) -> Rest(own9, j, i, p, q, m, r, g, fs, a, b, Nat.add(i, p)):
  match j p:
    case 0n +p0:
      %Equal.sym(Nat, i, 4n, four) : Rest(own9, 0n, _, p0, q, m, r, g, fs, a, b, Nat.add(_, p0))
      copy.jump(own9, p0, q, all, (%four : {Nat.add(_, p0) == all : Nat}; sum : {4n+p0 == all : Nat}), m, r, g, fs, a, b, end, c, (%four : Me0.Fine(p0, Nat.add(_, a), Nat.add(_, b), end); fine : Me0.Fine(p0, 4n+a, 4n+b, end)), next)
    case 1n+(+j0) 0n:
      %Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : Rest(own9, 1n+j0, i, 0n, q, m, r, g, fs, a, b, _)
      Inl{(O.some(Bool, Nat.is_eq(i, i), True{}, K.eq.refl(i)), (Nt.Wd.num{0n}, ({==}, {==})))}
    case 1n+(+j0) 1n+(+p0):
      +a1 = Nat.add(i, a)
      +b1 = Nat.add(i, b)
      +w = Nt.Mem.get(m, a1)
      +le = L.fst(Sp.Le(Nat.add(1n+p0, a1), b1), Sp.Le(Nat.add(1n+p0, b1), end), fine)
      +hi = L.snd(Sp.Le(Nat.add(1n+p0, a1), b1), Sp.Le(Nat.add(1n+p0, b1), end), fine)
      +hi1 = L.le.skip(1n, p0, b1, end, hi)
      +m2 = Nt.Wds.set(m, b1, w)
      +ls = {[Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{1n+Nat.add(i, p0)}] : List<&2, Nt.Wd>}
      +rest = words.run(own9, j0, 1n+i, p0, q, all, (%K.add.succ(i, p0) : {_ == all : Nat}; sum : {1n+Nat.add(i, p0) == all : Nat}), m2, r, g, fs, a, b, end, e, c,
        (L.lin([p0, a1, b1], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le, Unit{}), {==}),
          L.le.slide(1n, p0, b1, end, hi)), two,
        Equal.trans(Nat, Nat.add(j0, 1n+i), 1n+Nat.add(j0, i), 4n, K.add.succ(j0, i), four), next, low9, Gv9.cut(own9, Nat.add(i, b), 1n+p0, 1n, p0, K.le.refl(1n+p0), fr9), Gv9.cut(own9, Nat.add(i, a), 1n+p0, 1n, p0, K.le.refl(1n+p0), fl9))
      %Equal.sym(Nat, Nat.add(i, 1n+p0), 1n+Nat.add(i, p0), K.add.succ(i, p0)) : Rest(own9, 1n+j0, i, 1n+p0, q, m, r, g, fs, a, b, _)
      Inr{(O.some(Bool, Nat.is_eq(1n+Nat.add(i, p0), i), False{}, M.ne.gt(1n+Nat.add(i, p0), i, K.le.add(i, p0))),
        (b1, (w, (Hp.State.of(m2, r, g), ({==},
          (O0.load(own9, m, Hp.Eng.pages(g), end, a, i, e, L.lin([p0, a1, b1, end], L.P{L.C{1n}, L.V{1n}}, L.V{3n},
              [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.V{3n}}], (le, (hi, Unit{})), {==}), K.le.trans(Gv9.Lo(own9), a, a1, low9, L.le.up(i, a)), Gv9.cut(own9, Nat.add(i, a), 1n+p0, 0n, 1n, K.le.of_zero(p0), fl9)),
            (O0.store(own9, m, r, g, end, b1, w, e, hi1, K.le.trans(Gv9.Lo(own9), b, b1, two, L.le.up(i, b)), Gv9.cut(own9, Nat.add(i, b), 1n+p0, 0n, 1n, K.le.of_zero(p0), fr9)),
              (%Me0.step(p0, m, a1, b1, le) : D0.Does(own9, Rt.Copy.words(j0, 1n+i, Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.Ret(Nt.Wd.num{0n}), Me0.Go()), q, ls, Hp.State.of(m2, r, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(_, r, g)}); rest
                : D0.Does(own9, Rt.Copy.words(j0, 1n+i, Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.Ret(Nt.Wd.num{0n}), Me0.Go()), q, ls, Hp.State.of(m2, r, g), fs, Me0.Done(1n+p0, m, r, g, a1, b1))))))))))}

def copy.run(+own9: Gv9.Low, k: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>},
  +a: Nat, +b: Nat, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +fine: Me0.Fine(n, a, b, end), +two: Sp.Le(Gv9.Lo(own9), b), +h: Sp.Le(1n+n, k), +low9: Sp.Le(Gv9.Lo(own9), a), +fr9: Gv9.Free(own9, b, n), +fl9: Gv9.Free(own9, a, n)) ->
  {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs) == Me0.Done(n, m, r, g, a, b) : Nt.Res}:
  match k:
    case 0n:
      K.ff({Sp0.Fn.run(own9, 0n, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs) == Me0.Done(n, m, r, g, a, b) : Nt.Res}, h)
    case 1n+(+q):
      D0.fun.run(own9, Rt.Fun.copy(), q, [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs, Me0.Done(n, m, r, g, a, b), found, {==},
        words.run(own9, 4n, 0n, n, q, n, {==}, m, r, g, fs, a, b, end, e, c, fine, two, {==},
          +p => +m2 => +sum => f2 => copy.run(own9, q, p, m2, r, g, fs, found, 4n+a, 4n+b, end, e, c, f2, K.le.trans(Gv9.Lo(own9), b, 4n+b, two, L.le.up(4n, b)),
            K.le.trans(1n+p, 4n+p, q, L.le.up(3n, 1n+p), (%Equal.sym(Nat, 4n+p, n, sum) : Sp.Le(_, q); h : Sp.Le(4n+p, q))), K.le.trans(Gv9.Lo(own9), a, 4n+a, low9, L.le.up(4n, a)), Gv9.cut(own9, b, n, 4n, p, (%sum : Sp.Le(4n+p, _); K.le.refl(4n+p)), fr9), Gv9.cut(own9, a, n, 4n, p, (%sum : Sp.Le(4n+p, _); K.le.refl(4n+p)), fl9)), low9, fr9, fl9), {==})
