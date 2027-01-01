# collector: the copy of a cell in a round
# ========================================
#
# ./gc_copy.bend for a run under a rule that allows the words of the cell and of its new place (./round_kit.bend)

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/checked.bend as Ck
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_held.bend as Hd
import ./round_kit.bend as Rk
import ./round_does.bend as D0
import ./gc_copy.bend as Me0

def Done(+n: Nat, +m: List<&2, Nt.Wd>, +r: Rk.Regs, +g: Hp.Eng, +a: Nat, +b: Nat) -> Nt.Res:
  Nt.Res.ret{Nt.Wd.num{0n}, Rk.State.of(Me0.Copied(n, m, a, b), r, g)}

def Next(+rl: Ck.Rule, +q: Nat, +all: Nat, +r: Rk.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +a: Nat, +b: Nat, +end: Nat) -> Type:
  @+p: Nat -> @+m: List<&2, Nt.Wd> -> {4n+p == all : Nat} -> Me0.Fine(p, 4n+a, 4n+b, end) -> {D0.Fn.run(rl, q, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{4n+a}, Nt.Wd.adr{4n+b}, Nt.Wd.num{p}], Rk.State.of(m, r, g), fs) == Done(p, m, r, g, 4n+a, 4n+b) : Nt.Res}

def Rest(+rl: Ck.Rule, +j: Nat, +i: Nat, +p: Nat, +q: Nat, +m: List<&2, Nt.Wd>, +r: Rk.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +a: Nat, +b: Nat, +n: Nat) -> Data:
  D0.Does(False{}, rl, Rt.Copy.words(j, i, Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.Ret(Nt.Wd.num{0n}), Me0.Go()), q, [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}], Rk.State.of(m, r, g), fs, Done(p, m, r, g, Nat.add(i, a), Nat.add(i, b)))

def copy.jump(+rl: Ck.Rule, +p: Nat, +q: Nat, +all: Nat, +sum: {4n+p == all : Nat}, +m: List<&2, Nt.Wd>, +r: Rk.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +a: Nat, +b: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +fine: Me0.Fine(p, 4n+a, 4n+b, end), next: Next(rl, q, all, r, g, fs, a, b, end)) ->
  Rest(rl, 0n, 4n, p, q, m, r, g, fs, a, b, 4n+p):
  +le = L.fst(Sp.Le(Nat.add(p, 4n+a), 4n+b), Sp.Le(Nat.add(p, 4n+b), end), fine)
  +hi = L.snd(Sp.Le(Nat.add(p, 4n+a), 4n+b), Sp.Le(Nat.add(p, 4n+b), end), fine)
  +fb = {L.F{L.P{L.V{0n}, L.P{L.C{4n}, L.V{2n}}}, L.V{3n}} : L.F}
  +fa = {L.F{L.P{L.V{0n}, L.P{L.C{4n}, L.V{1n}}}, L.P{L.C{4n}, L.V{2n}}} : L.F}
  ([Nt.Wd.adr{4n+a}, Nt.Wd.adr{4n+b}, Nt.Wd.num{p}],
    (Me0.three(Nt.Op.fit(Nt.Nat.fits(4n+a), Nt.Wd.adr{4n+a}), Nt.Op.fit(Nt.Nat.fits(4n+b), Nt.Wd.adr{4n+b}), Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{4n+p}, Nt.Wd.num{4n}), Nt.Wd.adr{4n+a}, Nt.Wd.adr{4n+b}, Nt.Wd.num{p},
        O.fit.yes(Nt.Wd.adr{4n+a}, Nt.Nat.fits(4n+a), Ft.below(4n+a, end, c, L.lin([p, a, b, end], L.P{L.C{4n}, L.V{1n}}, L.V{3n}, [fa, fb], (le, (hi, Unit{})), {==}))),
        O.fit.yes(Nt.Wd.adr{4n+b}, Nt.Nat.fits(4n+b), Ft.below(4n+b, end, c, L.lin([p, a, b, end], L.P{L.C{4n}, L.V{2n}}, L.V{3n}, [fb], (hi, Unit{}), {==}))),
        Me0.less(4n, p, Ft.below(p, end, c, L.lin([p, a, b, end], L.V{0n}, L.V{3n}, [fb], (hi, Unit{}), {==})))),
      Equal.trans(Nt.Res, D0.Jump(False{}, rl, q, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{4n+a}, Nt.Wd.adr{4n+b}, Nt.Wd.num{p}], Rk.State.of(m, r, g), fs), D0.Fn.run(rl, q, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{4n+a}, Nt.Wd.adr{4n+b}, Nt.Wd.num{p}], Rk.State.of(m, r, g), fs), Done(p, m, r, g, 4n+a, 4n+b),
        D0.jump.call(rl, q, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{4n+a}, Nt.Wd.adr{4n+b}, Nt.Wd.num{p}], Rk.State.of(m, r, g), fs, {==}), next(p, m, sum, fine))))

def words.run(+rl: Ck.Rule, j: Nat, +i: Nat, p: Nat, +q: Nat, +all: Nat, +sum: {Nat.add(i, p) == all : Nat}, +m: List<&2, Nt.Wd>, +r: Rk.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +a: Nat, +b: Nat, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
  +c: Ft.Cap(Sp.Pages.most(), end), +fine: Me0.Fine(p, Nat.add(i, a), Nat.add(i, b), end), +two: Sp.Le(2n, b), +four: {Nat.add(j, i) == 4n : Nat}, next: Next(rl, q, all, r, g, fs, a, b, end), +low9: Sp.Le(2n, a), +fr9: Rk.Free(rl, Nat.add(i, b), p), +fl9: Rk.Free(rl, Nat.add(i, a), p)) -> Rest(rl, j, i, p, q, m, r, g, fs, a, b, Nat.add(i, p)):
  match j p:
    case 0n +p0:
      %Equal.sym(Nat, i, 4n, four) : Rest(rl, 0n, _, p0, q, m, r, g, fs, a, b, Nat.add(_, p0))
      copy.jump(rl, p0, q, all, (%four : {Nat.add(_, p0) == all : Nat}; sum : {4n+p0 == all : Nat}), m, r, g, fs, a, b, end, c, (%four : Me0.Fine(p0, Nat.add(_, a), Nat.add(_, b), end); fine : Me0.Fine(p0, 4n+a, 4n+b, end)), next)
    case 1n+(+j0) 0n:
      %Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : Rest(rl, 1n+j0, i, 0n, q, m, r, g, fs, a, b, _)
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
      +rest = words.run(rl, j0, 1n+i, p0, q, all, (%K.add.succ(i, p0) : {_ == all : Nat}; sum : {1n+Nat.add(i, p0) == all : Nat}), m2, r, g, fs, a, b, end, e, c,
        (L.lin([p0, a1, b1], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le, Unit{}), {==}),
          L.le.slide(1n, p0, b1, end, hi)), two,
        Equal.trans(Nat, Nat.add(j0, 1n+i), 1n+Nat.add(j0, i), 4n, K.add.succ(j0, i), four), next, low9, Rk.cut(rl, Nat.add(i, b), 1n+p0, 1n, p0, K.le.refl(1n+p0), fr9), Rk.cut(rl, Nat.add(i, a), 1n+p0, 1n, p0, K.le.refl(1n+p0), fl9))
      %Equal.sym(Nat, Nat.add(i, 1n+p0), 1n+Nat.add(i, p0), K.add.succ(i, p0)) : Rest(rl, 1n+j0, i, 1n+p0, q, m, r, g, fs, a, b, _)
      Inr{(O.some(Bool, Nat.is_eq(1n+Nat.add(i, p0), i), False{}, M.ne.gt(1n+Nat.add(i, p0), i, K.le.add(i, p0))),
        (b1, (w, (Rk.State.of(m2, r, g), ({==},
          (Rk.load(rl, m, Hp.Eng.pages(g), end, a, i, e, L.lin([p0, a1, b1, end], L.P{L.C{1n}, L.V{1n}}, L.V{3n},
              [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.V{3n}}], (le, (hi, Unit{})), {==}), K.le.trans(2n, a, a1, low9, L.le.up(i, a)), Rk.cut(rl, Nat.add(i, a), 1n+p0, 0n, 1n, K.le.of_zero(p0), fl9)),
            (Rk.store(rl, m, r, g, end, b1, w, e, hi1, K.le.trans(2n, b, b1, two, L.le.up(i, b)), Rk.cut(rl, Nat.add(i, b), 1n+p0, 0n, 1n, K.le.of_zero(p0), fr9)),
              (%Me0.step(p0, m, a1, b1, le) : D0.Does(False{}, rl, Rt.Copy.words(j0, 1n+i, Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.Ret(Nt.Wd.num{0n}), Me0.Go()), q, ls, Rk.State.of(m2, r, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, Rk.State.of(_, r, g)}); rest
                : D0.Does(False{}, rl, Rt.Copy.words(j0, 1n+i, Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.Ret(Nt.Wd.num{0n}), Me0.Go()), q, ls, Rk.State.of(m2, r, g), fs, Done(1n+p0, m, r, g, a1, b1))))))))))}

def copy.run(+rl: Ck.Rule, k: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +r: Rk.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>},
  +a: Nat, +b: Nat, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +fine: Me0.Fine(n, a, b, end), +two: Sp.Le(2n, b), +h: Sp.Le(1n+n, k), +low9: Sp.Le(2n, a), +fr9: Rk.Free(rl, b, n), +fl9: Rk.Free(rl, a, n)) ->
  {D0.Fn.run(rl, k, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}], Rk.State.of(m, r, g), fs) == Done(n, m, r, g, a, b) : Nt.Res}:
  match k:
    case 0n:
      K.ff({D0.Fn.run(rl, 0n, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}], Rk.State.of(m, r, g), fs) == Done(n, m, r, g, a, b) : Nt.Res}, h)
    case 1n+(+q):
      D0.fun.run(rl, Rt.Fun.copy(), q, [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}], Rk.State.of(m, r, g), fs, Done(n, m, r, g, a, b), found, {==},
        words.run(rl, 4n, 0n, n, q, n, {==}, m, r, g, fs, a, b, end, e, c, fine, two, {==},
          +p => +m2 => +sum => f2 => copy.run(rl, q, p, m2, r, g, fs, found, 4n+a, 4n+b, end, e, c, f2, K.le.trans(2n, b, 4n+b, two, L.le.up(4n, b)),
            K.le.trans(1n+p, 4n+p, q, L.le.up(3n, 1n+p), (%Equal.sym(Nat, 4n+p, n, sum) : Sp.Le(_, q); h : Sp.Le(4n+p, q))), K.le.trans(2n, a, 4n+a, low9, L.le.up(4n, a)), Rk.cut(rl, b, n, 4n, p, (%sum : Sp.Le(4n+p, _); K.le.refl(4n+p)), fr9), Rk.cut(rl, a, n, 4n, p, (%sum : Sp.Le(4n+p, _); K.le.refl(4n+p)), fl9)), low9, fr9, fl9), {==})
