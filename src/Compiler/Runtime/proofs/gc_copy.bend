# collector: Rt.copy
# ==================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft

# m with the n words from a on also from b on
def Copied(+n: Nat, +m: List<&2, Nt.Wd>, +a: Nat, +b: Nat) -> List<&2, Nt.Wd>:
  Nt.Mem.put(Hp.Mem.words(n, m, a), m, b)

# the first word, then the others
def step(+p: Nat, +m: List<&2, Nt.Wd>, +a: Nat, +b: Nat, +h: Sp.Le(1n+Nat.add(p, a), b)) ->
  {Copied(p, Nt.Wds.set(m, b, Nt.Mem.get(m, a)), 1n+a, 1n+b) == Copied(1n+p, m, a, b) : List<&2, Nt.Wd>}:
  Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => Nt.Mem.put(ws, Nt.Wds.set(m, b, Nt.Mem.get(m, a)), 1n+b), Hp.Mem.words(p, Nt.Wds.set(m, b, Nt.Mem.get(m, a)), 1n+a), Hp.Mem.words(p, m, 1n+a),
    M.words.low(p, m, b, Nt.Mem.get(m, a), 1n+a, L.lin([p, a, b], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (h, Unit{}), {==})))

# how a copy ends
def Done(+n: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +a: Nat, +b: Nat) -> Nt.Res:
  Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Copied(n, m, a, b), r, g)}

# the premises: the words are apart, and below the end of the memory
def Fine(+n: Nat, +a: Nat, +b: Nat, +end: Nat) -> Data:
  Sp.And(Sp.Le(Nat.add(n, a), b), Sp.Le(Nat.add(n, b), end))

# Four words
# ----------

# the run after four of all words
def Next(+q: Nat, +all: Nat, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +a: Nat, +b: Nat, +end: Nat) -> Type:
  @+p: Nat -> @+m: List<&2, Nt.Wd> -> {4n+p == all : Nat} -> Fine(p, 4n+a, 4n+b, end) -> {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{4n+a}, Nt.Wd.adr{4n+b}, Nt.Wd.num{p}], Hp.State.of(m, r, g), fs) == Done(p, m, r, g, 4n+a, 4n+b) : Nt.Res}

def Go() -> Nt.Ins:
  Rt.Go(Rt.Rt.copy(), [Rt.Plus(Rt.L(0n), Rt.N(4n)), Rt.Plus(Rt.L(1n), Rt.N(4n)), Rt.Sub(Rt.L(2n), Rt.N(4n))])

# what is left to do after i of four words
def Rest(+j: Nat, +i: Nat, +p: Nat, +q: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +a: Nat, +b: Nat, +n: Nat) -> Data:
  D.Does(Rt.Copy.words(j, i, Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.Ret(Nt.Wd.num{0n}), Go()), q, [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs, Done(p, m, r, g, Nat.add(i, a), Nat.add(i, b)))

def three(-a: Maybe<&2, Nt.Wd>, -b: Maybe<&2, Nt.Wd>, -c: Maybe<&2, Nt.Wd>, -x: Nt.Wd, -y: Nt.Wd, -z: Nt.Wd, e: {a == Some{x} : Maybe<&2, Nt.Wd>}, f: {b == Some{y} : Maybe<&2, Nt.Wd>}, g: {c == Some{z} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Wds.cons(a, Nt.Wds.cons(b, Nt.Wds.cons(c, Some{Nil{}}))) == Some{[x, y, z]} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : {Nt.Wds.cons(_, Nt.Wds.cons(b, Nt.Wds.cons(c, Some{Nil{}}))) == Some{[x, y, z]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, b, Some{y}, f) : {Nt.Wds.cons(Some{x}, Nt.Wds.cons(_, Nt.Wds.cons(c, Some{Nil{}}))) == Some{[x, y, z]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, c, Some{z}, g) : {Nt.Wds.cons(Some{x}, Nt.Wds.cons(Some{y}, Nt.Wds.cons(_, Some{Nil{}}))) == Some{[x, y, z]} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

def less(+n: Nat, +p: Nat, h: {Nt.Nat.fits(p) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{Nat.add(n, p)}, Nt.Wd.num{n}) == Some{Nt.Wd.num{p}} : Maybe<&2, Nt.Wd>}:
  +e = K.sub.add(n, p)
  %e : {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{Nat.add(n, p)}, Nt.Wd.num{n}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  O.sub(Nat.add(n, p), n, K.le.add(n, p), (%Equal.sym(Nat, Nat.sub(Nat.add(n, p), n), p, e) : {Nt.Nat.fits(_) == True{} : Bool}; h : {Nt.Nat.fits(Nat.sub(Nat.add(n, p), n)) == True{} : Bool}))

def copy.jump(+p: Nat, +q: Nat, +all: Nat, +sum: {4n+p == all : Nat}, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +a: Nat, +b: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +fine: Fine(p, 4n+a, 4n+b, end), next: Next(q, all, r, g, fs, a, b, end)) ->
  Rest(0n, 4n, p, q, m, r, g, fs, a, b, 4n+p):
  +le = L.fst(Sp.Le(Nat.add(p, 4n+a), 4n+b), Sp.Le(Nat.add(p, 4n+b), end), fine)
  +hi = L.snd(Sp.Le(Nat.add(p, 4n+a), 4n+b), Sp.Le(Nat.add(p, 4n+b), end), fine)
  +fb = {L.F{L.P{L.V{0n}, L.P{L.C{4n}, L.V{2n}}}, L.V{3n}} : L.F}
  +fa = {L.F{L.P{L.V{0n}, L.P{L.C{4n}, L.V{1n}}}, L.P{L.C{4n}, L.V{2n}}} : L.F}
  ([Nt.Wd.adr{4n+a}, Nt.Wd.adr{4n+b}, Nt.Wd.num{p}],
    (three(Nt.Op.fit(Nt.Nat.fits(4n+a), Nt.Wd.adr{4n+a}), Nt.Op.fit(Nt.Nat.fits(4n+b), Nt.Wd.adr{4n+b}), Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{4n+p}, Nt.Wd.num{4n}), Nt.Wd.adr{4n+a}, Nt.Wd.adr{4n+b}, Nt.Wd.num{p},
        O.fit.yes(Nt.Wd.adr{4n+a}, Nt.Nat.fits(4n+a), Ft.below(4n+a, end, c, L.lin([p, a, b, end], L.P{L.C{4n}, L.V{1n}}, L.V{3n}, [fa, fb], (le, (hi, Unit{})), {==}))),
        O.fit.yes(Nt.Wd.adr{4n+b}, Nt.Nat.fits(4n+b), Ft.below(4n+b, end, c, L.lin([p, a, b, end], L.P{L.C{4n}, L.V{2n}}, L.V{3n}, [fb], (hi, Unit{}), {==}))),
        less(4n, p, Ft.below(p, end, c, L.lin([p, a, b, end], L.V{0n}, L.V{3n}, [fb], (hi, Unit{}), {==})))),
      next(p, m, sum, fine)))

def words.run(j: Nat, +i: Nat, p: Nat, +q: Nat, +all: Nat, +sum: {Nat.add(i, p) == all : Nat}, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +a: Nat, +b: Nat, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
  +c: Ft.Cap(Sp.Pages.most(), end), +fine: Fine(p, Nat.add(i, a), Nat.add(i, b), end), +two: Sp.Le(2n, b), +four: {Nat.add(j, i) == 4n : Nat}, next: Next(q, all, r, g, fs, a, b, end)) -> Rest(j, i, p, q, m, r, g, fs, a, b, Nat.add(i, p)):
  match j p:
    case 0n +p0:
      %Equal.sym(Nat, i, 4n, four) : Rest(0n, _, p0, q, m, r, g, fs, a, b, Nat.add(_, p0))
      copy.jump(p0, q, all, (%four : {Nat.add(_, p0) == all : Nat}; sum : {4n+p0 == all : Nat}), m, r, g, fs, a, b, end, c, (%four : Fine(p0, Nat.add(_, a), Nat.add(_, b), end); fine : Fine(p0, 4n+a, 4n+b, end)), next)
    case 1n+(+j0) 0n:
      %Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : Rest(1n+j0, i, 0n, q, m, r, g, fs, a, b, _)
      Inl{(O.some(Bool, Nat.is_eq(i, i), True{}, K.eq.refl(i)), (Nt.Wd.num{0n}, ({==}, {==})))}
    case 1n+(+j0) 1n+(+p0):
      +a1 = Nat.add(i, a)
      +b1 = Nat.add(i, b)
      +w = Nt.Mem.get(m, a1)
      +le = L.fst(Sp.Le(Nat.add(1n+p0, a1), b1), Sp.Le(Nat.add(1n+p0, b1), end), fine)
      +hi = L.snd(Sp.Le(Nat.add(1n+p0, a1), b1), Sp.Le(Nat.add(1n+p0, b1), end), fine)
      +hi1 = L.lin([p0, a1, b1, end], L.P{L.C{1n}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.V{3n}}], (hi, Unit{}), {==})
      +m2 = Nt.Wds.set(m, b1, w)
      +ls = {[Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{1n+Nat.add(i, p0)}] : List<&2, Nt.Wd>}
      +rest = words.run(j0, 1n+i, p0, q, all, (%K.add.succ(i, p0) : {_ == all : Nat}; sum : {1n+Nat.add(i, p0) == all : Nat}), m2, r, g, fs, a, b, end, e, c,
        (L.lin([p0, a1, b1], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le, Unit{}), {==}),
          L.lin([p0, b1, end], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (hi, Unit{}), {==})), two,
        Equal.trans(Nat, Nat.add(j0, 1n+i), 1n+Nat.add(j0, i), 4n, K.add.succ(j0, i), four), next)
      %Equal.sym(Nat, Nat.add(i, 1n+p0), 1n+Nat.add(i, p0), K.add.succ(i, p0)) : Rest(1n+j0, i, 1n+p0, q, m, r, g, fs, a, b, _)
      Inr{(O.some(Bool, Nat.is_eq(1n+Nat.add(i, p0), i), False{}, M.ne.gt(1n+Nat.add(i, p0), i, K.le.add(i, p0))),
        (b1, (w, (Hp.State.of(m2, r, g), ({==},
          (O.load(m, Hp.Eng.pages(g), end, a, i, e, L.lin([p0, a1, b1, end], L.P{L.C{1n}, L.V{1n}}, L.V{3n},
              [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.V{3n}}], (le, (hi, Unit{})), {==})),
            (O.store(m, r, g, end, b1, w, e, hi1, K.le.trans(2n, b, b1, two, L.le.up(i, b))),
              (%step(p0, m, a1, b1, le) : D.Does(Rt.Copy.words(j0, 1n+i, Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.Ret(Nt.Wd.num{0n}), Go()), q, ls, Hp.State.of(m2, r, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(_, r, g)}); rest
                : D.Does(Rt.Copy.words(j0, 1n+i, Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.Ret(Nt.Wd.num{0n}), Go()), q, ls, Hp.State.of(m2, r, g), fs, Done(1n+p0, m, r, g, a1, b1))))))))))}

# The function
# ------------

def copy.run(k: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>},
  +a: Nat, +b: Nat, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +fine: Fine(n, a, b, end), +two: Sp.Le(2n, b), +h: Sp.Le(1n+n, k)) ->
  {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs) == Done(n, m, r, g, a, b) : Nt.Res}:
  match k:
    case 0n:
      K.ff({Sp.Fn.run(0n, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs) == Done(n, m, r, g, a, b) : Nt.Res}, h)
    case 1n+(+q):
      D.fun.run(Rt.Fun.copy(), q, [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs, Done(n, m, r, g, a, b), found, {==},
        words.run(4n, 0n, n, q, n, {==}, m, r, g, fs, a, b, end, e, c, fine, two, {==},
          +p => +m2 => sum => f2 => copy.run(q, p, m2, r, g, fs, found, 4n+a, 4n+b, end, e, c, f2, K.le.trans(2n, b, 4n+b, two, L.le.up(4n, b)),
            K.le.trans(1n+p, 4n+p, q, L.le.up(3n, 1n+p), (%Equal.sym(Nat, 4n+p, n, sum) : Sp.Le(_, q); h : Sp.Le(4n+p, q))))))
