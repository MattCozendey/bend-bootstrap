# collector: Rt.move
# ==================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_copy.bend as Cp

def two(-a: Maybe<&2, Nt.Wd>, -b: Maybe<&2, Nt.Wd>, -x: Nt.Wd, -y: Nt.Wd, e: {a == Some{x} : Maybe<&2, Nt.Wd>}, f: {b == Some{y} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Wds.cons(a, Nt.Wds.cons(b, Some{Nil{}})) == Some{[x, y]} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : {Nt.Wds.cons(_, Nt.Wds.cons(b, Some{Nil{}})) == Some{[x, y]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, b, Some{y}, f) : {Nt.Wds.cons(Some{x}, Nt.Wds.cons(_, Some{Nil{}})) == Some{[x, y]} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

# an operation on a word that is known
def with(-o: Nt.Op, -a: Maybe<&2, Nt.Wd>, -x: Nt.Wd, -y: Nt.Wd, -r: Maybe<&2, Nt.Wd>, e: {a == Some{x} : Maybe<&2, Nt.Wd>}, h: {Nt.Op.run(o, x, y) == r : Maybe<&2, Nt.Wd>}) ->
  {Nt.Exp.op.run(o, a, Some{y}) == r : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : {Nt.Exp.op.run(o, _, Some{y}) == r : Maybe<&2, Nt.Wd>}
  h

def with.at(-o: Nt.Op, -b: Maybe<&2, Nt.Wd>, -x: Nt.Wd, -y: Nt.Wd, -r: Maybe<&2, Nt.Wd>, e: {b == Some{y} : Maybe<&2, Nt.Wd>}, h: {Nt.Op.run(o, x, y) == r : Maybe<&2, Nt.Wd>}) ->
  {Nt.Exp.op.run(o, Some{x}, b) == r : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, b, Some{y}, e) : {Nt.Exp.op.run(o, Some{x}, _) == r : Maybe<&2, Nt.Wd>}
  h

# the word that an operation on one word takes besides (Select's Exp.any)
def any() -> Nt.Wd:
  Nt.Wd.none{}

# a cell that has moved
def move.old(+q: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +b: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.move()}) == Some{Rt.Fun.move()} : Maybe<&2, Nt.Fun>},
  +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +mark: {Nt.Mem.get(m, a) == Nt.Wd.fwd{b} : Nt.Wd}, +la: Sp.Le(1n+a, end), +lb: Sp.Le(1n+b, end)) ->
  {Sp.Fn.run(1n+q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, a}], Hp.State.of(m, r, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, b}, Hp.State.of(m, r, g)} : Nt.Res}:
  D.fun.run(Rt.Fun.move(), q, [Nt.Wd.ptr{t, d, a}], Hp.State.of(m, r, g), fs, Nt.Res.ret{Nt.Wd.ptr{t, d, b}, Hp.State.of(m, r, g)}, found, {==},
    (Nt.Wd.fwd{b}, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.Mem.load(m, Hp.Eng.pages(g), Nt.Wd.ptr{t, d, a}, 0n), Some{Nt.Mem.get(m, a)}, Some{Nt.Wd.fwd{b}}, O.load.ptr(m, Hp.Eng.pages(g), end, t, d, a, 0n, e, la), O.some(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.fwd{b}, mark)),
      Inl{({==}, (Nt.Wd.ptr{t, d, b}, (with.at(Nt.Op.move{}, Nt.Op.run(Nt.Op.adr{}, Nt.Wd.fwd{b}, any()), Nt.Wd.ptr{t, d, a}, Nt.Wd.adr{b}, Some{Nt.Wd.ptr{t, d, b}}, O.adr.fwd(b, any(), Ft.below(b, end, c, K.le.trans(b, 1n+b, end, K.le.succ(b, b, K.le.refl(b)), lb))),
        O.move(t, d, a, b, Ft.eight(b, end, c, lb))), {==})))})))

# the memory after the move of a cell of n words from a to b
def Mem.moved(+n: Nat, +m: List<&2, Nt.Wd>, +a: Nat, +b: Nat) -> List<&2, Nt.Wd>:
  Nt.Wds.set(Cp.Copied(n, m, a, b), a, Nt.Wd.fwd{b})

# a cell that has not moved
def move.new(+q: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +p: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.move()}) == Some{Rt.Fun.move()} : Maybe<&2, Nt.Fun>}, +copy: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>},
  +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +quiet: {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), any()) == Some{False{}} : Maybe<&2, Bool>}, +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{1n+p}} : Maybe<&2, Nt.Wd>},
  +le: Sp.Le(1n+Nat.add(p, a), top), +hi: Sp.Le(1n+Nat.add(p, top), end), +h: Sp.Le(1n+p, q)) ->
  {Sp.Fn.run(1n+q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, a}], Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g), fs) ==
    Nt.Res.ret{Nt.Wd.ptr{t, d, top}, Hp.State.of(Mem.moved(1n+p, m, a, top), Sp.Regs{hp, lim, from, to, 1n+Nat.add(p, top), full, en, next}, g)} : Nt.Res}:
  +w = {Nt.Wd.ptr{t, d, a} : Nt.Wd}
  +v = Nt.Mem.get(m, a)
  +r = {Sp.Regs{hp, lim, from, to, top, full, en, next} : Sp.Regs}
  +r2 = {Sp.Regs{hp, lim, from, to, 1n+Nat.add(p, top), full, en, next} : Sp.Regs}
  +m1 = Nt.Wds.set(m, top, v)
  +m2 = Cp.Copied(p, m1, 1n+a, 1n+top)
  +env = {[p, a, top, end] : List<&2, Nat>}
  +f1 = {L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}} : L.F}
  +f2 = {L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}} : L.F}
  +la = L.lin(env, L.P{L.C{1n}, L.V{1n}}, L.V{3n}, [f1, f2], (le, (hi, Unit{})), {==})
  +lt = L.lin(env, L.P{L.C{1n}, L.V{2n}}, L.V{3n}, [f2], (hi, Unit{}), {==})
  +lp = L.lin(env, L.P{L.C{1n}, L.V{0n}}, L.V{3n}, [f2], (hi, Unit{}), {==})
  +ls = {[w, v, Nt.Wd.num{1n+p}, Nt.Wd.adr{top}] : List<&2, Nt.Wd>}
  D.fun.run(Rt.Fun.move(), q, [w], Hp.State.of(m, r, g), fs, Nt.Res.ret{Nt.Wd.ptr{t, d, top}, Hp.State.of(Mem.moved(1n+p, m, a, top), r2, g)}, found, {==},
    (v, (O.load.ptr(m, Hp.Eng.pages(g), end, t, d, a, 0n, e, la),
      Inr{(quiet, (Nt.Wd.num{1n+p}, (O.size(t, d, a, v, 1n+p, size, Ft.below(1n+p, end, c, lp)), (Nt.Wd.adr{top}, ({==},
        (Nt.Wd.adr{1n+Nat.add(p, top)}, (O.plus(top, 1n+p, Ft.below(1n+Nat.add(p, top), end, c, hi)),
          (top, (v, (Hp.State.of(m1, r2, g), ({==}, ({==}, (O.store(m, r2, g, end, top, v, e, lt),
            ([Nt.Wd.adr{1n+a}, Nt.Wd.adr{1n+top}, Nt.Wd.num{p}], (Nt.Wd.num{0n}, (Hp.State.of(m2, r2, g),
              (Cp.three(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, w, any()), Some{Nt.Wd.num{1n}}), Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{top}, Nt.Wd.num{1n}), Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+p}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+a}, Nt.Wd.adr{1n+top}, Nt.Wd.num{p},
                  with(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, w, any()), Nt.Wd.adr{a}, Nt.Wd.num{1n}, Some{Nt.Wd.adr{1n+a}}, O.adr.ptr(t, d, a, any(), Ft.below(a, end, c, K.le.trans(a, 1n+a, end, K.le.succ(a, a, K.le.refl(a)), la))),
                    O.plus(a, 1n, Ft.below(1n+a, end, c, la))),
                  O.plus(top, 1n, Ft.below(1n+top, end, c, lt)),
                  Cp.less(1n, p, Ft.below(p, end, c, K.le.trans(p, 1n+p, end, K.le.succ(p, p, K.le.refl(p)), lp)))),
                (Cp.copy.run(q, p, m1, r2, g, fs, copy, 1n+a, 1n+top, end, e, c,
                    (L.lin(env, L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.V{2n}}, [f1], (le, Unit{}), {==}), L.lin(env, L.P{L.V{0n}, L.P{L.C{1n}, L.V{2n}}}, L.V{3n}, [f2], (hi, Unit{}), {==})), h),
                  (a, (Nt.Wd.fwd{top}, (Hp.State.of(Nt.Wds.set(m2, a, Nt.Wd.fwd{top}), r2, g), ({==}, (O.fwd(top, any(), Ft.eight(top, end, c, lt)),
                    (O.store(m2, r2, g, end, a, Nt.Wd.fwd{top}, e, la),
                      (Nt.Wd.ptr{t, d, top}, (O.move(t, d, a, top, Ft.eight(top, end, c, lt)),
                        (%Cp.step(p, m, a, top, le) : {Nt.Res.ret{Nt.Wd.ptr{t, d, top}, Hp.State.of(Nt.Wds.set(m2, a, Nt.Wd.fwd{top}), r2, g)} == Nt.Res.ret{Nt.Wd.ptr{t, d, top}, Hp.State.of(Nt.Wds.set(_, a, Nt.Wd.fwd{top}), r2, g)} : Nt.Res}; {==}
                          : {Nt.Res.ret{Nt.Wd.ptr{t, d, top}, Hp.State.of(Nt.Wds.set(m2, a, Nt.Wd.fwd{top}), r2, g)} == Nt.Res.ret{Nt.Wd.ptr{t, d, top}, Hp.State.of(Mem.moved(1n+p, m, a, top), r2, g)} : Nt.Res})))))))))))))))))))))))))))})))

# the same, for a cell of k words
def move.cell(+q: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, k: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.move()}) == Some{Rt.Fun.move()} : Maybe<&2, Nt.Fun>}, +copy: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>},
  +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +quiet: {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), any()) == Some{False{}} : Maybe<&2, Bool>}, +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, k),
  +le: Sp.Le(Nat.add(k, a), top), +hi: Sp.Le(Nat.add(k, top), end), +h: Sp.Le(k, q)) ->
  {Sp.Fn.run(1n+q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, a}], Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g), fs) ==
    Nt.Res.ret{Nt.Wd.ptr{t, d, top}, Hp.State.of(Mem.moved(k, m, a, top), Sp.Regs{hp, lim, from, to, Nat.add(k, top), full, en, next}, g)} : Nt.Res}:
  match k:
    case 0n:
      K.ff({Sp.Fn.run(1n+q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, a}], Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g), fs) ==
        Nt.Res.ret{Nt.Wd.ptr{t, d, top}, Hp.State.of(Mem.moved(0n, m, a, top), Sp.Regs{hp, lim, from, to, top, full, en, next}, g)} : Nt.Res}, some)
    case 1n+(+p):
      move.new(q, t, d, a, p, m, hp, lim, from, to, top, full, en, next, g, fs, found, copy, end, e, c, quiet, size, le, hi, h)
