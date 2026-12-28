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
import ./gc_mem.bend as M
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
  {Sp.Fn.run(1n+q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, a, False{}}], Hp.State.of(m, r, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, b, False{}}, Hp.State.of(m, r, g)} : Nt.Res}:
  D.fun.run(Rt.Fun.move(), q, [Nt.Wd.ptr{t, d, a, False{}}], Hp.State.of(m, r, g), fs, Nt.Res.ret{Nt.Wd.ptr{t, d, b, False{}}, Hp.State.of(m, r, g)}, found, {==},
    (Nt.Wd.fwd{b}, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.Mem.load(m, Hp.Eng.pages(g), Nt.Wd.ptr{t, d, a, False{}}, 0n), Some{Nt.Mem.get(m, a)}, Some{Nt.Wd.fwd{b}}, O.load.ptr(m, Hp.Eng.pages(g), end, t, d, a, 0n, e, la), O.some(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.fwd{b}, mark)),
      Inl{({==}, (Nt.Wd.ptr{t, d, b, False{}}, (with.at(Nt.Op.move{}, Nt.Op.run(Nt.Op.adr{}, Nt.Wd.fwd{b}, any()), Nt.Wd.ptr{t, d, a, False{}}, Nt.Wd.adr{b}, Some{Nt.Wd.ptr{t, d, b, False{}}}, O.adr.fwd(b, any(), Ft.below(b, end, c, K.le.trans(b, 1n+b, end, K.le.succ(b, b, K.le.refl(b)), lb))),
        O.move(t, d, a, b, Ft.eight(b, end, c, lb))), {==})))})))

# the memory after the move of a cell of n words from a to b
def Mem.moved(+n: Nat, +m: List<&2, Nt.Wd>, +a: Nat, +b: Nat) -> List<&2, Nt.Wd>:
  Nt.Wds.set(Cp.Copied(n, m, a, b), a, Nt.Wd.fwd{b})

# Stores
# ------

# a store before the words vs, and these
def set.swap(m: List<&2, Nt.Wd>, a: Nat, b: Nat, +w: Nt.Wd, +v: Nt.Wd, h: Sp.Le(1n+a, b)) -> {Nt.Wds.set(Nt.Wds.set(m, a, w), b, v) == Nt.Wds.set(Nt.Wds.set(m, b, v), a, w) : List<&2, Nt.Wd>}:
  match m a b:
    case +m0 +a0 0n:
      K.ff({Nt.Wds.set(Nt.Wds.set(m0, a0, w), 0n, v) == Nt.Wds.set(Nt.Wds.set(m0, 0n, v), a0, w) : List<&2, Nt.Wd>}, h)
    case Nil{} 0n 1n+_:
      {==}
    case Con{_, _} 0n 1n+_:
      {==}
    case Nil{} 1n+(+p) 1n+(+q):
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => Con{Nt.Wd.raw{Nil{}}, ws}, Nt.Wds.set(Nt.Wds.set(Nil{}, p, w), q, v), Nt.Wds.set(Nt.Wds.set(Nil{}, q, v), p, w), set.swap(Nil{}, p, q, w, v, h))
    case Con{+x, +rest} 1n+(+p) 1n+(+q):
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => Con{x, ws}, Nt.Wds.set(Nt.Wds.set(rest, p, w), q, v), Nt.Wds.set(Nt.Wds.set(rest, q, v), p, w), set.swap(rest, p, q, w, v, h))

def put.mark(vs: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd, +b: Nat, +h: Sp.Le(1n+a, b)) -> {Nt.Mem.put(vs, Nt.Wds.set(m, a, w), b) == Nt.Wds.set(Nt.Mem.put(vs, m, b), a, w) : List<&2, Nt.Wd>}:
  match vs:
    case Nil{}:
      {==}
    case Con{+v, +rest}:
      %Equal.sym(List<&2, Nt.Wd>, Nt.Wds.set(Nt.Wds.set(m, a, w), b, v), Nt.Wds.set(Nt.Wds.set(m, b, v), a, w), set.swap(m, a, b, w, v, h)) : {Nt.Mem.put(rest, _, 1n+b) == Nt.Wds.set(Nt.Mem.put(rest, Nt.Wds.set(m, b, v), 1n+b), a, w) : List<&2, Nt.Wd>}
      put.mark(rest, Nt.Wds.set(m, b, v), a, w, 1n+b, K.le.succ(1n+a, b, h))

# the mark of a cell can be there before its words are copied
def copied.mark(+n: Nat, +m: List<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd, +x: Nat, +b: Nat, +h: Sp.Le(1n+a, x), +g: Sp.Le(1n+a, b)) -> {Cp.Copied(n, Nt.Wds.set(m, a, w), x, b) == Nt.Wds.set(Cp.Copied(n, m, x, b), a, w) : List<&2, Nt.Wd>}:
  %Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(n, Nt.Wds.set(m, a, w), x), Hp.Mem.words(n, m, x), M.words.high(n, m, a, w, x, h)) : {Nt.Mem.put(_, Nt.Wds.set(m, a, w), b) == Nt.Wds.set(Cp.Copied(n, m, x, b), a, w) : List<&2, Nt.Wd>}
  put.mark(Hp.Mem.words(n, m, x), m, a, w, b, g)

# The words after the first one
# -----------------------------

# the code for the words from the fourth on
def Call() -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.copy(), [Rt.Plus(Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Rt.N(4n)), Rt.Plus(Rt.L(3n), Rt.N(4n)), Rt.Sub(Rt.L(2n), Rt.N(4n))], Nt.Ins.ret{Rt.L(4n)}}

# what is left to do after i words of the cell at a, whose new place is b: p words of n
def Rest(+j: Nat, +i: Nat, +p: Nat, +q: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +t: Nt.Cell, +d: Bool, +a: Nat, +b: Nat, +v: Nt.Wd, +n: Nat) -> Data:
  D.Does(Rt.Copy.words(j, i, Rt.L(0n), Rt.L(3n), Rt.L(2n), Nt.Ins.ret{Rt.L(4n)}, Call()), q, [Nt.Wd.ptr{t, d, a, False{}}, v, Nt.Wd.num{n}, Nt.Wd.adr{b}, Nt.Wd.ptr{t, d, b, False{}}], Hp.State.of(m, r, g), fs,
    Nt.Res.ret{Nt.Wd.ptr{t, d, b, False{}}, Hp.State.of(Cp.Copied(p, m, Nat.add(i, a), Nat.add(i, b)), r, g)})

def rest.call(+p: Nat, +q: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +copy: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>}, +t: Nt.Cell, +d: Bool, +a: Nat, +b: Nat, +v: Nt.Wd, +end: Nat,
  +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +fine: Cp.Fine(p, 4n+a, 4n+b, end), +two: Sp.Le(2n, b), h: Sp.Le(1n+p, q)) -> Rest(0n, 4n, p, q, m, r, g, fs, t, d, a, b, v, 4n+p):
  +w = {Nt.Wd.ptr{t, d, a, False{}} : Nt.Wd}
  +le = L.fst(Sp.Le(Nat.add(p, 4n+a), 4n+b), Sp.Le(Nat.add(p, 4n+b), end), fine)
  +hi = L.snd(Sp.Le(Nat.add(p, 4n+a), 4n+b), Sp.Le(Nat.add(p, 4n+b), end), fine)
  ([Nt.Wd.adr{4n+a}, Nt.Wd.adr{4n+b}, Nt.Wd.num{p}], (Nt.Wd.num{0n}, (Hp.State.of(Cp.Copied(p, m, 4n+a, 4n+b), r, g),
    (Cp.three(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, w, any()), Some{Nt.Wd.num{4n}}), Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{b}, Nt.Wd.num{4n}), Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{4n+p}, Nt.Wd.num{4n}), Nt.Wd.adr{4n+a}, Nt.Wd.adr{4n+b}, Nt.Wd.num{p},
        with(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, w, any()), Nt.Wd.adr{a}, Nt.Wd.num{4n}, Some{Nt.Wd.adr{4n+a}},
          O.adr.ptr(t, d, a, any(), Ft.below(a, end, c, L.lin([p, a, b, end], L.V{1n}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.C{4n}, L.V{1n}}}, L.P{L.C{4n}, L.V{2n}}}, L.F{L.P{L.V{0n}, L.P{L.C{4n}, L.V{2n}}}, L.V{3n}}], (le, (hi, Unit{})), {==}))), O.plus(a, 4n, Ft.below(4n+a, end, c, L.lin([p, a, b, end], L.P{L.C{4n}, L.V{1n}}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.C{4n}, L.V{1n}}}, L.P{L.C{4n}, L.V{2n}}}, L.F{L.P{L.V{0n}, L.P{L.C{4n}, L.V{2n}}}, L.V{3n}}], (le, (hi, Unit{})), {==})))),
        O.plus(b, 4n, Ft.below(4n+b, end, c, L.lin([p, a, b, end], L.P{L.C{4n}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.C{4n}, L.V{2n}}}, L.V{3n}}], (hi, Unit{}), {==}))),
        Cp.less(4n, p, Ft.below(p, end, c, L.lin([p, a, b, end], L.V{0n}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.C{4n}, L.V{2n}}}, L.V{3n}}], (hi, Unit{}), {==})))),
      (Cp.copy.run(q, p, m, r, g, fs, copy, 4n+a, 4n+b, end, e, c, fine, K.le.trans(2n, b, 4n+b, two, L.le.up(4n, b)), h), (Nt.Wd.ptr{t, d, b, False{}}, ({==}, {==})))))))

def rest.run(j: Nat, +i: Nat, p: Nat, +q: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +copy: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>}, +t: Nt.Cell, +d: Bool, +a: Nat, +b: Nat, +v: Nt.Wd,
  +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +fine: Cp.Fine(p, Nat.add(i, a), Nat.add(i, b), end), +two: Sp.Le(2n, b), +four: {Nat.add(j, i) == 4n : Nat}, +h: Sp.Le(1n+p, q)) -> Rest(j, i, p, q, m, r, g, fs, t, d, a, b, v, Nat.add(i, p)):
  match j p:
    case 0n +p0:
      %Equal.sym(Nat, i, 4n, four) : Rest(0n, _, p0, q, m, r, g, fs, t, d, a, b, v, Nat.add(_, p0))
      rest.call(p0, q, m, r, g, fs, copy, t, d, a, b, v, end, e, c, (%four : Cp.Fine(p0, Nat.add(_, a), Nat.add(_, b), end); fine : Cp.Fine(p0, 4n+a, 4n+b, end)), two, h)
    case 1n+(+j0) 0n:
      %Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : Rest(1n+j0, i, 0n, q, m, r, g, fs, t, d, a, b, v, _)
      Inl{(O.some(Bool, Nat.is_eq(i, i), True{}, K.eq.refl(i)), (Nt.Wd.ptr{t, d, b, False{}}, ({==}, {==})))}
    case 1n+(+j0) 1n+(+p0):
      +a1 = Nat.add(i, a)
      +b1 = Nat.add(i, b)
      +x = Nt.Mem.get(m, a1)
      +le = L.fst(Sp.Le(Nat.add(1n+p0, a1), b1), Sp.Le(Nat.add(1n+p0, b1), end), fine)
      +hi = L.snd(Sp.Le(Nat.add(1n+p0, a1), b1), Sp.Le(Nat.add(1n+p0, b1), end), fine)
      +m2 = Nt.Wds.set(m, b1, x)
      +ls = {[Nt.Wd.ptr{t, d, a, False{}}, v, Nt.Wd.num{1n+Nat.add(i, p0)}, Nt.Wd.adr{b}, Nt.Wd.ptr{t, d, b, False{}}] : List<&2, Nt.Wd>}
      +code = Rt.Copy.words(j0, 1n+i, Rt.L(0n), Rt.L(3n), Rt.L(2n), Nt.Ins.ret{Rt.L(4n)}, Call())
      +rest = rest.run(j0, 1n+i, p0, q, m2, r, g, fs, copy, t, d, a, b, v, end, e, c, (L.lin([p0, a1, b1], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le, Unit{}), {==}), L.lin([p0, b1, end], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (hi, Unit{}), {==})), two,
        Equal.trans(Nat, Nat.add(j0, 1n+i), 1n+Nat.add(j0, i), 4n, K.add.succ(j0, i), four), K.le.trans(1n+p0, 2n+p0, q, K.le.succ(p0, p0, K.le.refl(p0)), h))
      %Equal.sym(Nat, Nat.add(i, 1n+p0), 1n+Nat.add(i, p0), K.add.succ(i, p0)) : Rest(1n+j0, i, 1n+p0, q, m, r, g, fs, t, d, a, b, v, _)
      Inr{(O.some(Bool, Nat.is_eq(1n+Nat.add(i, p0), i), False{}, M.ne.gt(1n+Nat.add(i, p0), i, K.le.add(i, p0))),
        (b1, (x, (Hp.State.of(m2, r, g), ({==}, (O.load.ptr(m, Hp.Eng.pages(g), end, t, d, a, i, e, L.lin([p0, a1, b1, end], L.P{L.C{1n}, L.V{1n}}, L.V{3n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.V{3n}}], (le, (hi, Unit{})), {==})),
          (O.store(m, r, g, end, b1, x, e, L.lin([p0, a1, b1, end], L.P{L.C{1n}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.V{3n}}], (hi, Unit{}), {==}), K.le.trans(2n, b, b1, two, L.le.up(i, b))),
            (%Cp.step(p0, m, a1, b1, le) : D.Does(code, q, ls, Hp.State.of(m2, r, g), fs, Nt.Res.ret{Nt.Wd.ptr{t, d, b, False{}}, Hp.State.of(_, r, g)}); rest
              : D.Does(code, q, ls, Hp.State.of(m2, r, g), fs, Nt.Res.ret{Nt.Wd.ptr{t, d, b, False{}}, Hp.State.of(Cp.Copied(1n+p0, m, a1, b1), r, g)})))))))))}

# a cell that has not moved
def move.new(+q: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +p: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.move()}) == Some{Rt.Fun.move()} : Maybe<&2, Nt.Fun>}, +copy: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>},
  +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +quiet: {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), any()) == Some{False{}} : Maybe<&2, Bool>}, +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{1n+p}} : Maybe<&2, Nt.Wd>},
  +le: Sp.Le(1n+Nat.add(p, a), top), +hi: Sp.Le(1n+Nat.add(p, top), end), +two: Sp.Le(2n, a), +h: Sp.Le(1n+p, q)) ->
  {Sp.Fn.run(1n+q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, a, False{}}], Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g), fs) ==
    Nt.Res.ret{Nt.Wd.ptr{t, d, top, False{}}, Hp.State.of(Mem.moved(1n+p, m, a, top), Sp.Regs{hp, lim, from, to, 1n+Nat.add(p, top), full, en, next}, g)} : Nt.Res}:
  +w = {Nt.Wd.ptr{t, d, a, False{}} : Nt.Wd}
  +v = Nt.Mem.get(m, a)
  +f = {Nt.Wd.fwd{top} : Nt.Wd}
  +r = {Sp.Regs{hp, lim, from, to, top, full, en, next} : Sp.Regs}
  +r2 = {Sp.Regs{hp, lim, from, to, 1n+Nat.add(p, top), full, en, next} : Sp.Regs}
  +m1 = Nt.Wds.set(m, top, v)
  +m2 = Nt.Wds.set(m1, a, f)
  +la = L.lin([p, a, top, end], L.P{L.C{1n}, L.V{1n}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}}], (le, (hi, Unit{})), {==})
  +lt = L.lin([p, a, top, end], L.P{L.C{1n}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}}], (hi, Unit{}), {==})
  +lp = L.lin([p, a, top, end], L.P{L.C{1n}, L.V{0n}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}}], (hi, Unit{}), {==})
  +code = Rt.Copy.words(3n, 1n, Rt.L(0n), Rt.L(3n), Rt.L(2n), Nt.Ins.ret{Rt.L(4n)}, Call())
  +ls = {[w, v, Nt.Wd.num{1n+p}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, top, False{}}] : List<&2, Nt.Wd>}
  +two2 = K.le.trans(2n, a, top, two, K.le.trans(a, 1n+a, top, K.le.succ(a, a, K.le.refl(a)), L.lin([p, a, top], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (le, Unit{}), {==})))
  +rest = rest.run(3n, 1n, p, q, m2, r2, g, fs, copy, t, d, a, top, v, end, e, c, (L.lin([p, a, top], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (le, Unit{}), {==}), L.lin([p, a, top, end], L.P{L.V{0n}, L.P{L.C{1n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}}], (hi, Unit{}), {==})), two2, {==}, h)
  +same = Equal.trans(List<&2, Nt.Wd>, Cp.Copied(p, m2, 1n+a, 1n+top), Nt.Wds.set(Cp.Copied(p, m1, 1n+a, 1n+top), a, f), Mem.moved(1n+p, m, a, top),
    copied.mark(p, m1, a, f, 1n+a, 1n+top, K.le.refl(1n+a), L.lin([p, a, top], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (le, Unit{}), {==})),
    Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => Nt.Wds.set(ws, a, f), Cp.Copied(p, m1, 1n+a, 1n+top), Cp.Copied(1n+p, m, a, top), Cp.step(p, m, a, top, le)))
  D.fun.run(Rt.Fun.move(), q, [w], Hp.State.of(m, r, g), fs, Nt.Res.ret{Nt.Wd.ptr{t, d, top, False{}}, Hp.State.of(Mem.moved(1n+p, m, a, top), r2, g)}, found, {==},
    (v, (O.load.ptr(m, Hp.Eng.pages(g), end, t, d, a, 0n, e, la),
      Inr{(quiet, (Nt.Wd.num{1n+p}, (O.size(t, d, a, v, 1n+p, size, Ft.below(1n+p, end, c, lp)), (Nt.Wd.adr{top}, ({==},
        (Nt.Wd.adr{1n+Nat.add(p, top)}, (O.plus(top, 1n+p, Ft.below(1n+Nat.add(p, top), end, c, hi)),
          (top, (v, (Hp.State.of(m1, r2, g), ({==}, ({==}, (O.store(m, r2, g, end, top, v, e, lt, two2),
            (a, (f, (Hp.State.of(m2, r2, g), ({==}, (O.fwd(top, any(), Ft.eight(top, end, c, lt)), (O.store(m1, r2, g, end, a, f, e, la, two),
              (Nt.Wd.ptr{t, d, top, False{}}, (O.move(t, d, a, top, Ft.eight(top, end, c, lt)),
                (%same : D.Does(code, q, ls, Hp.State.of(m2, r2, g), fs, Nt.Res.ret{Nt.Wd.ptr{t, d, top, False{}}, Hp.State.of(_, r2, g)}); rest
                  : D.Does(code, q, ls, Hp.State.of(m2, r2, g), fs, Nt.Res.ret{Nt.Wd.ptr{t, d, top, False{}}, Hp.State.of(Mem.moved(1n+p, m, a, top), r2, g)})))))))))))))))))))))))})))

# the same, for a cell of k words
def move.cell(+q: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, k: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.move()}) == Some{Rt.Fun.move()} : Maybe<&2, Nt.Fun>}, +copy: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>},
  +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +quiet: {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, a), any()) == Some{False{}} : Maybe<&2, Bool>}, +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, k),
  +le: Sp.Le(Nat.add(k, a), top), +hi: Sp.Le(Nat.add(k, top), end), +two: Sp.Le(2n, a), +h: Sp.Le(k, q)) ->
  {Sp.Fn.run(1n+q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, a, False{}}], Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g), fs) ==
    Nt.Res.ret{Nt.Wd.ptr{t, d, top, False{}}, Hp.State.of(Mem.moved(k, m, a, top), Sp.Regs{hp, lim, from, to, Nat.add(k, top), full, en, next}, g)} : Nt.Res}:
  match k:
    case 0n:
      K.ff({Sp.Fn.run(1n+q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, a, False{}}], Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g), fs) ==
        Nt.Res.ret{Nt.Wd.ptr{t, d, top, False{}}, Hp.State.of(Mem.moved(0n, m, a, top), Sp.Regs{hp, lim, from, to, top, full, en, next}, g)} : Nt.Res}, some)
    case 1n+(+p):
      move.new(q, t, d, a, p, m, hp, lim, from, to, top, full, en, next, g, fs, found, copy, end, e, c, quiet, size, le, hi, two, h)
