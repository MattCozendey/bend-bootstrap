# collector: Rt.move in a round
# =============================
#
# ./gc_move.bend for a run under a rule that allows the words of the cell and of its new place (./round_kit.bend)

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
import ./gc_copy.bend as Cp
import ./gc_move.bend as Me0
import ./round_copy.bend as Cp1

def move.old(+rl: Ck.Rule, +q: Nat, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +b: Nat, +m: List<&2, Nt.Wd>, +r: Rk.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.move()}) == Some{Rt.Fun.move()} : Maybe<&2, Nt.Fun>},
  +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +mark: {Nt.Mem.get(m, a) == Nt.Wd.fwd{b} : Nt.Wd}, +la: Sp.Le(1n+a, end), +lb: Sp.Le(1n+b, end), +low9: Sp.Le(2n, a), +fl9: Rk.Free(rl, a, 1n)) ->
  {D0.Fn.run(rl, 1n+q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, a, o}], Rk.State.of(m, r, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, b, o}, Rk.State.of(m, r, g)} : Nt.Res}:
  D0.fun.run(rl, Rt.Fun.move(), q, [Nt.Wd.ptr{t, d, a, o}], Rk.State.of(m, r, g), fs, Nt.Res.ret{Nt.Wd.ptr{t, d, b, o}, Rk.State.of(m, r, g)}, found, {==},
    (Nt.Wd.fwd{b}, (Equal.trans(Maybe<&2, Nt.Wd>, Ck.Mem.load(rl, m, Hp.Eng.pages(g), Nt.Wd.ptr{t, d, a, o}, 0n), Some{Nt.Mem.get(m, a)}, Some{Nt.Wd.fwd{b}}, Rk.load.ptr(rl, m, Hp.Eng.pages(g), end, t, d, a, o, 0n, e, la, low9, fl9), O.some(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.fwd{b}, mark)),
      Inl{({==}, (Nt.Wd.ptr{t, d, b, o}, (Me0.with.at(Nt.Op.move{}, Nt.Op.run(Nt.Op.adr{}, Nt.Wd.fwd{b}, Me0.any()), Nt.Wd.ptr{t, d, a, o}, Nt.Wd.adr{b}, Some{Nt.Wd.ptr{t, d, b, o}}, O.adr.fwd(b, Me0.any(), Ft.below(b, end, c, K.le.trans(b, 1n+b, end, K.le.succ(b, b, K.le.refl(b)), lb))),
        O.move(t, d, a, o, b, Ft.eight(b, end, c, lb))), {==})))})), {==})

def Rest(+rl: Ck.Rule, +j: Nat, +i: Nat, +p: Nat, +q: Nat, +m: List<&2, Nt.Wd>, +r: Rk.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +b: Nat, +v: Nt.Wd, +n: Nat) -> Data:
  D0.Does(False{}, rl, Rt.Copy.words(j, i, Rt.L(0n), Rt.L(3n), Rt.L(2n), Nt.Ins.ret{Rt.L(4n)}, Me0.Call()), q, [Nt.Wd.ptr{t, d, a, o}, v, Nt.Wd.num{n}, Nt.Wd.adr{b}, Nt.Wd.ptr{t, d, b, o}], Rk.State.of(m, r, g), fs,
    Nt.Res.ret{Nt.Wd.ptr{t, d, b, o}, Rk.State.of(Cp.Copied(p, m, Nat.add(i, a), Nat.add(i, b)), r, g)})

def rest.call(+rl: Ck.Rule, +p: Nat, +q: Nat, +m: List<&2, Nt.Wd>, +r: Rk.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +copy: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>}, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +b: Nat, +v: Nt.Wd, +end: Nat,
  +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +fine: Cp.Fine(p, 4n+a, 4n+b, end), +two: Sp.Le(2n, b), h: Sp.Le(1n+p, q), +low9: Sp.Le(2n, a), +fr9: Rk.Free(rl, 4n+b, p), +fl9: Rk.Free(rl, 4n+a, p)) -> Rest(rl, 0n, 4n, p, q, m, r, g, fs, t, d, o, a, b, v, 4n+p):
  +w = {Nt.Wd.ptr{t, d, a, o} : Nt.Wd}
  +le = L.fst(Sp.Le(Nat.add(p, 4n+a), 4n+b), Sp.Le(Nat.add(p, 4n+b), end), fine)
  +hi = L.snd(Sp.Le(Nat.add(p, 4n+a), 4n+b), Sp.Le(Nat.add(p, 4n+b), end), fine)
  ([Nt.Wd.adr{4n+a}, Nt.Wd.adr{4n+b}, Nt.Wd.num{p}], (Nt.Wd.num{0n}, (Rk.State.of(Cp.Copied(p, m, 4n+a, 4n+b), r, g),
    (Cp.three(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, w, Me0.any()), Some{Nt.Wd.num{4n}}), Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{b}, Nt.Wd.num{4n}), Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{4n+p}, Nt.Wd.num{4n}), Nt.Wd.adr{4n+a}, Nt.Wd.adr{4n+b}, Nt.Wd.num{p},
        Me0.with(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, w, Me0.any()), Nt.Wd.adr{a}, Nt.Wd.num{4n}, Some{Nt.Wd.adr{4n+a}},
          O.adr.ptr(t, d, a, o, Me0.any(), Ft.below(a, end, c, L.lin([p, a, b, end], L.V{1n}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.C{4n}, L.V{1n}}}, L.P{L.C{4n}, L.V{2n}}}, L.F{L.P{L.V{0n}, L.P{L.C{4n}, L.V{2n}}}, L.V{3n}}], (le, (hi, Unit{})), {==}))), O.plus(a, 4n, Ft.below(4n+a, end, c, L.lin([p, a, b, end], L.P{L.C{4n}, L.V{1n}}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.C{4n}, L.V{1n}}}, L.P{L.C{4n}, L.V{2n}}}, L.F{L.P{L.V{0n}, L.P{L.C{4n}, L.V{2n}}}, L.V{3n}}], (le, (hi, Unit{})), {==})))),
        O.plus(b, 4n, Ft.below(4n+b, end, c, L.lin([p, a, b, end], L.P{L.C{4n}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.C{4n}, L.V{2n}}}, L.V{3n}}], (hi, Unit{}), {==}))),
        Cp.less(4n, p, Ft.below(p, end, c, L.lin([p, a, b, end], L.V{0n}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.C{4n}, L.V{2n}}}, L.V{3n}}], (hi, Unit{}), {==})))),
      (Cp1.copy.run(rl, q, p, m, r, g, fs, copy, 4n+a, 4n+b, end, e, c, fine, K.le.trans(2n, b, 4n+b, two, L.le.up(4n, b)), h, K.le.trans(2n, a, 4n+a, low9, L.le.up(4n, a)), fr9, fl9), (Nt.Wd.ptr{t, d, b, o}, ({==}, {==})))))))

def rest.run(+rl: Ck.Rule, j: Nat, +i: Nat, p: Nat, +q: Nat, +m: List<&2, Nt.Wd>, +r: Rk.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +copy: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>}, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +b: Nat, +v: Nt.Wd,
  +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +fine: Cp.Fine(p, Nat.add(i, a), Nat.add(i, b), end), +two: Sp.Le(2n, b), +four: {Nat.add(j, i) == 4n : Nat}, +h: Sp.Le(1n+p, q), +low9: Sp.Le(2n, a), +fr9: Rk.Free(rl, Nat.add(i, b), p), +fl9: Rk.Free(rl, Nat.add(i, a), p)) -> Rest(rl, j, i, p, q, m, r, g, fs, t, d, o, a, b, v, Nat.add(i, p)):
  match j p:
    case 0n +p0:
      %Equal.sym(Nat, i, 4n, four) : Rest(rl, 0n, _, p0, q, m, r, g, fs, t, d, o, a, b, v, Nat.add(_, p0))
      rest.call(rl, p0, q, m, r, g, fs, copy, t, d, o, a, b, v, end, e, c, (%four : Cp.Fine(p0, Nat.add(_, a), Nat.add(_, b), end); fine : Cp.Fine(p0, 4n+a, 4n+b, end)), two, h, low9, (%four : Rk.Free(rl, Nat.add(_, b), p0); fr9), (%four : Rk.Free(rl, Nat.add(_, a), p0); fl9))
    case 1n+(+j0) 0n:
      %Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : Rest(rl, 1n+j0, i, 0n, q, m, r, g, fs, t, d, o, a, b, v, _)
      Inl{(O.some(Bool, Nat.is_eq(i, i), True{}, K.eq.refl(i)), (Nt.Wd.ptr{t, d, b, o}, ({==}, {==})))}
    case 1n+(+j0) 1n+(+p0):
      +a1 = Nat.add(i, a)
      +b1 = Nat.add(i, b)
      +x = Nt.Mem.get(m, a1)
      +le = L.fst(Sp.Le(Nat.add(1n+p0, a1), b1), Sp.Le(Nat.add(1n+p0, b1), end), fine)
      +hi = L.snd(Sp.Le(Nat.add(1n+p0, a1), b1), Sp.Le(Nat.add(1n+p0, b1), end), fine)
      +m2 = Nt.Wds.set(m, b1, x)
      +ls = {[Nt.Wd.ptr{t, d, a, o}, v, Nt.Wd.num{1n+Nat.add(i, p0)}, Nt.Wd.adr{b}, Nt.Wd.ptr{t, d, b, o}] : List<&2, Nt.Wd>}
      +code = Rt.Copy.words(j0, 1n+i, Rt.L(0n), Rt.L(3n), Rt.L(2n), Nt.Ins.ret{Rt.L(4n)}, Me0.Call())
      +rest = rest.run(rl, j0, 1n+i, p0, q, m2, r, g, fs, copy, t, d, o, a, b, v, end, e, c, (L.lin([p0, a1, b1], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le, Unit{}), {==}), L.le.slide(1n, p0, b1, end, hi)), two,
        Equal.trans(Nat, Nat.add(j0, 1n+i), 1n+Nat.add(j0, i), 4n, K.add.succ(j0, i), four), K.le.trans(1n+p0, 2n+p0, q, K.le.succ(p0, p0, K.le.refl(p0)), h), low9, Rk.cut(rl, Nat.add(i, b), 1n+p0, 1n, p0, K.le.refl(1n+p0), fr9), Rk.cut(rl, Nat.add(i, a), 1n+p0, 1n, p0, K.le.refl(1n+p0), fl9))
      %Equal.sym(Nat, Nat.add(i, 1n+p0), 1n+Nat.add(i, p0), K.add.succ(i, p0)) : Rest(rl, 1n+j0, i, 1n+p0, q, m, r, g, fs, t, d, o, a, b, v, _)
      Inr{(O.some(Bool, Nat.is_eq(1n+Nat.add(i, p0), i), False{}, M.ne.gt(1n+Nat.add(i, p0), i, K.le.add(i, p0))),
        (b1, (x, (Rk.State.of(m2, r, g), ({==}, (Rk.load.ptr(rl, m, Hp.Eng.pages(g), end, t, d, a, o, i, e, L.lin([p0, a1, b1, end], L.P{L.C{1n}, L.V{1n}}, L.V{3n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.V{3n}}], (le, (hi, Unit{})), {==}), K.le.trans(2n, a, a1, low9, L.le.up(i, a)), Rk.cut(rl, Nat.add(i, a), 1n+p0, 0n, 1n, K.le.of_zero(p0), fl9)),
          (Rk.store(rl, m, r, g, end, b1, x, e, L.le.skip(1n, p0, b1, end, hi), K.le.trans(2n, b, b1, two, L.le.up(i, b)), Rk.cut(rl, Nat.add(i, b), 1n+p0, 0n, 1n, K.le.of_zero(p0), fr9)),
            (%Cp.step(p0, m, a1, b1, le) : D0.Does(False{}, rl, code, q, ls, Rk.State.of(m2, r, g), fs, Nt.Res.ret{Nt.Wd.ptr{t, d, b, o}, Rk.State.of(_, r, g)}); rest
              : D0.Does(False{}, rl, code, q, ls, Rk.State.of(m2, r, g), fs, Nt.Res.ret{Nt.Wd.ptr{t, d, b, o}, Rk.State.of(Cp.Copied(1n+p0, m, a1, b1), r, g)})))))))))}

def move.new(+rl: Ck.Rule, +q: Nat, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +p: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.move()}) == Some{Rt.Fun.move()} : Maybe<&2, Nt.Fun>}, +copy: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>},
  +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +quiet: {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), Me0.any()) == Some{False{}} : Maybe<&2, Bool>}, +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{1n+p}} : Maybe<&2, Nt.Wd>},
  +le: Sp.Le(1n+Nat.add(p, a), top), +hi: Sp.Le(1n+Nat.add(p, top), end), +two: Sp.Le(2n, a), +h: Sp.Le(1n+p, q), +fr9: Rk.Free(rl, top, 1n+p), +fl9: Rk.Free(rl, a, 1n+p)) ->
  {D0.Fn.run(rl, 1n+q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, a, o}], Rk.State.of(m, Rk.Regs{hp, lim, from, to, top, us}, g), fs) ==
    Nt.Res.ret{Nt.Wd.ptr{t, d, top, o}, Rk.State.of(Me0.Mem.moved(1n+p, m, a, top), Rk.Regs{hp, lim, from, to, 1n+Nat.add(p, top), us}, g)} : Nt.Res}:
  +w = {Nt.Wd.ptr{t, d, a, o} : Nt.Wd}
  +v = Nt.Mem.get(m, a)
  +f = {Nt.Wd.fwd{top} : Nt.Wd}
  +r = {Rk.Regs{hp, lim, from, to, top, us} : Rk.Regs}
  +r2 = {Rk.Regs{hp, lim, from, to, 1n+Nat.add(p, top), us} : Rk.Regs}
  +m1 = Nt.Wds.set(m, top, v)
  +m2 = Nt.Wds.set(m1, a, f)
  +fa9 = Rk.cut(rl, a, 1n+p, 0n, 1n, K.le.of_zero(p), fl9)
  +la = L.lin([p, a, top, end], L.P{L.C{1n}, L.V{1n}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}}], (le, (hi, Unit{})), {==})
  +lt = L.le.skip(1n, p, top, end, hi)
  +lp = L.lin([p, a, top, end], L.P{L.C{1n}, L.V{0n}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}}], (hi, Unit{}), {==})
  +code = Rt.Copy.words(3n, 1n, Rt.L(0n), Rt.L(3n), Rt.L(2n), Nt.Ins.ret{Rt.L(4n)}, Me0.Call())
  +ls = {[w, v, Nt.Wd.num{1n+p}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, top, o}] : List<&2, Nt.Wd>}
  +two2 = K.le.trans(2n, a, top, two, K.le.trans(a, 1n+a, top, K.le.succ(a, a, K.le.refl(a)), L.le.skip(1n, p, a, top, le)))
  +rest = rest.run(rl, 3n, 1n, p, q, m2, r2, g, fs, copy, t, d, o, a, top, v, end, e, c, (L.lin([p, a, top], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (le, Unit{}), {==}), L.lin([p, a, top, end], L.P{L.V{0n}, L.P{L.C{1n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}}], (hi, Unit{}), {==})), two2, {==}, h, two, Rk.cut(rl, top, 1n+p, 1n, p, K.le.refl(1n+p), fr9), Rk.cut(rl, a, 1n+p, 1n, p, K.le.refl(1n+p), fl9))
  +same = Equal.trans(List<&2, Nt.Wd>, Cp.Copied(p, m2, 1n+a, 1n+top), Nt.Wds.set(Cp.Copied(p, m1, 1n+a, 1n+top), a, f), Me0.Mem.moved(1n+p, m, a, top),
    Me0.copied.mark(p, m1, a, f, 1n+a, 1n+top, K.le.refl(1n+a), L.lin([p, a, top], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (le, Unit{}), {==})),
    Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => Nt.Wds.set(ws, a, f), Cp.Copied(p, m1, 1n+a, 1n+top), Cp.Copied(1n+p, m, a, top), Cp.step(p, m, a, top, le)))
  D0.fun.run(rl, Rt.Fun.move(), q, [w], Rk.State.of(m, r, g), fs, Nt.Res.ret{Nt.Wd.ptr{t, d, top, o}, Rk.State.of(Me0.Mem.moved(1n+p, m, a, top), r2, g)}, found, {==},
    (v, (Rk.load.ptr(rl, m, Hp.Eng.pages(g), end, t, d, a, o, 0n, e, la, two, fa9),
      Inr{(quiet, (Nt.Wd.num{1n+p}, (O.size(t, d, a, o, v, 1n+p, size, Ft.below(1n+p, end, c, lp)), (Nt.Wd.adr{top}, ({==},
        (Nt.Wd.adr{1n+Nat.add(p, top)}, (O.plus(top, 1n+p, Ft.below(1n+Nat.add(p, top), end, c, hi)),
          (top, (v, (Rk.State.of(m1, r2, g), ({==}, ({==}, (Rk.store(rl, m, r2, g, end, top, v, e, lt, two2, Rk.cut(rl, top, 1n+p, 0n, 1n, K.le.of_zero(p), fr9)),
            (a, (f, (Rk.State.of(m2, r2, g), ({==}, (O.fwd(top, Me0.any(), Ft.eight(top, end, c, lt)), (Rk.store(rl, m1, r2, g, end, a, f, e, la, two, fa9),
              (Nt.Wd.ptr{t, d, top, o}, (O.move(t, d, a, o, top, Ft.eight(top, end, c, lt)),
                (%same : D0.Does(False{}, rl, code, q, ls, Rk.State.of(m2, r2, g), fs, Nt.Res.ret{Nt.Wd.ptr{t, d, top, o}, Rk.State.of(_, r2, g)}); rest
                  : D0.Does(False{}, rl, code, q, ls, Rk.State.of(m2, r2, g), fs, Nt.Res.ret{Nt.Wd.ptr{t, d, top, o}, Rk.State.of(Me0.Mem.moved(1n+p, m, a, top), r2, g)})))))))))))))))))))))))})), {==})

def move.cell(+rl: Ck.Rule, +q: Nat, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, k: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.move()}) == Some{Rt.Fun.move()} : Maybe<&2, Nt.Fun>}, +copy: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>},
  +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +quiet: {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), Me0.any()) == Some{False{}} : Maybe<&2, Bool>}, +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, k),
  +le: Sp.Le(Nat.add(k, a), top), +hi: Sp.Le(Nat.add(k, top), end), +two: Sp.Le(2n, a), +h: Sp.Le(k, q), +fr9: Rk.Free(rl, top, k), +fa9: Rk.Free(rl, a, k)) ->
  {D0.Fn.run(rl, 1n+q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, a, o}], Rk.State.of(m, Rk.Regs{hp, lim, from, to, top, us}, g), fs) ==
    Nt.Res.ret{Nt.Wd.ptr{t, d, top, o}, Rk.State.of(Me0.Mem.moved(k, m, a, top), Rk.Regs{hp, lim, from, to, Nat.add(k, top), us}, g)} : Nt.Res}:
  match k:
    case 0n:
      K.ff({D0.Fn.run(rl, 1n+q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, a, o}], Rk.State.of(m, Rk.Regs{hp, lim, from, to, top, us}, g), fs) ==
        Nt.Res.ret{Nt.Wd.ptr{t, d, top, o}, Rk.State.of(Me0.Mem.moved(0n, m, a, top), Rk.Regs{hp, lim, from, to, top, us}, g)} : Nt.Res}, some)
    case 1n+(+p):
      move.new(rl, q, t, d, o, a, p, m, hp, lim, from, to, top, us, g, fs, found, copy, end, e, c, quiet, size, le, hi, two, h, fr9, fa9)
