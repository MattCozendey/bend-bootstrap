# Drive: frames in a template
# ===========================

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as Kt
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_less.bend as L
import ./tab_nat.bend as W
import ./tab_fuel.bend as Fu
import ./tab_abs.bend as A
import ./tab_syms.bend as S

# the words of the lists that the frames fs hold
def cost(fs: List<&2, Dr.Fr>, +kd: List<&2, Cd.Def>, +r: D.Rho()) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{Dr.Fr{_, vs, _}, rest}:
      Nat.add(D.Maybe.words(D.Syms.den(kd, r, vs), True{}), cost(rest, kd, r))

# the frames fs of the template stand for hs, on the frames kf
def FrsOut(a: Dr.AbsFrs, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, -q: Maybe<&2, D.Rho()>, -kf: List<&2, Cd.Frame>, -hs: List<&2, Cd.Frame>, -w: Nat) -> Data:
  match a:
    case Dr.AbsFrs{fs, b}:
      A.Out(b, p => L.FramesAre(D.Frs.den(R.Cx.defs(x), p, fs, kf), hs), x, env, r, hole, q, w)

def cons.mk(-f: Cd.Code, -m: Maybe<&2, Cd.Val>, -n: Maybe<&2, List<&2, Cd.Frame>>, -xs: Cd.Val, -hs: List<&2, Cd.Frame>, a: R.Is(m, xs), b: L.FramesAre(n, hs)) -> L.FramesAre(D.Frame.cons(f, m, n), Con{Cd.Frame{f, xs}, hs}):
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{xs}, a) : L.FramesAre(D.Frame.cons(f, _, n), Con{Cd.Frame{f, xs}, hs})
  %Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, n, Some{hs}, b) : L.FramesAre(D.Frame.cons(f, Some{xs}, _), Con{Cd.Frame{f, xs}, hs})
  {==}

# a list of frames, taken apart
def cons.use(-f: Cd.Code, m: Maybe<&2, Cd.Val>, n: Maybe<&2, List<&2, Cd.Frame>>, -G: List<&2, Cd.Frame> -> Type, -hs: List<&2, Cd.Frame>, h: L.FramesAre(D.Frame.cons(f, m, n), hs),
  g: @+xs: Cd.Val -> @+js: List<&2, Cd.Frame> -> R.Is(m, xs) -> L.FramesAre(n, js) -> G(Con{Cd.Frame{f, xs}, js})) -> G(hs):
  match m n:
    case Some{+xs} Some{+js}:
      %K.some.inj(List<&2, Cd.Frame>, Con{Cd.Frame{f, xs}, js}, hs, h) : G(_)
      g(xs, js, {==}, {==})
    case Some{_} None{}:
      K.none.some(List<&2, Cd.Frame>, G(hs), hs, h)
    case None{} _:
      K.none.some(List<&2, Cd.Frame>, G(hs), hs, h)

# the frame f, whose list is xs, and then more frames
def frs.con(res: Dr.AbsFrs, +b: Dr.Abs, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk: Dr.Mark, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, +q: Maybe<&2, D.Rho()>, -w: Nat, -w2: Nat, +kf: List<&2, Cd.Frame>, -xs: Cd.Val, -hs: List<&2, Cd.Frame>,
  h: A.Out(b, p => R.Is(D.Syms.den(R.Cx.defs(x), p, vs), xs), x, env, r, hole, q, w),
  g: @+q2: Maybe<&2, D.Rho()> -> A.Out(b, p => A.Any(p), x, env, r, hole, q2, w) -> FrsOut(res, x, env, r, hole, q2, kf, hs, w2)) -> FrsOut(Dr.AbsFrs.con(Dr.Fr{f, vs, mk}, res), x, env, r, hole, q, kf, Con{Cd.Frame{f, xs}, hs}, w2):
  match res:
    case Dr.AbsFrs{+fs, +c}:
      A.then(b, c, p => R.Is(D.Syms.den(R.Cx.defs(x), p, vs), xs), p => L.FramesAre(D.Frs.den(R.Cx.defs(x), p, fs, kf), hs), p => L.FramesAre(D.Frs.den(R.Cx.defs(x), p, Con{Dr.Fr{f, vs, mk}, fs}, kf), Con{Cd.Frame{f, xs}, hs}),
        x, env, r, hole, q, w, w2, h, g,
        p => p2 => l => i => j => cons.mk(f, D.Syms.den(R.Cx.defs(x), p2, vs), D.Frs.den(R.Cx.defs(x), p2, fs, kf), xs, hs, L.syms(R.Cx.defs(x), p, p2, l, vs, xs, i), j))

def frs.next(a: Dr.AbsSyms, next: Dr.Abs -> Dr.AbsFrs, +f: Cd.Code, +mk: Dr.Mark, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), -hole: Bool, +q: Maybe<&2, D.Rho()>, -w: Nat, -w2: Nat, +kf: List<&2, Cd.Frame>, -xs: Cd.Val, -hs: List<&2, Cd.Frame>, h: A.SymsOut(a, x, env, r, hole, q, xs, w),
  g: @+b: Dr.Abs -> @+q2: Maybe<&2, D.Rho()> -> A.Out(b, p => A.Any(p), x, env, r, hole, q2, w) -> FrsOut(next(b), x, env, r, hole, q2, kf, hs, w2)) -> FrsOut(Dr.AbsFrs.then(a, f, mk, next), x, env, r, hole, q, kf, Con{Cd.Frame{f, xs}, hs}, w2):
  match a:
    case Dr.AbsSyms{+vs, +b}:
      frs.con(next(b), b, f, vs, mk, x, env, r, hole, q, w, w2, kf, xs, hs, h, q2 => o => g(b, q2, o))

# the words of one more list
def cost.con(+f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk: Dr.Mark, +rest: List<&2, Dr.Fr>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +xs: Cd.Val, +w: Nat, i: R.Is(D.Syms.den(kd, r, vs), xs)) ->
  {Nat.add(cost(rest, kd, r), Nat.add(W.cost(xs), w)) == Nat.add(cost(Con{Dr.Fr{f, vs, mk}, rest}, kd, r), w) : Nat}:
  %Equal.sym(Maybe<&2, Cd.Val>, D.Syms.den(kd, r, vs), Some{xs}, i) : {Nat.add(cost(rest, kd, r), Nat.add(W.cost(xs), w)) == Nat.add(Nat.add(D.Maybe.words(_, True{}), cost(rest, kd, r)), w) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(W.cost(xs), cost(rest, kd, r)), w), Nat.add(W.cost(xs), Nat.add(cost(rest, kd, r), w)), Kt.add.assoc(W.cost(xs), cost(rest, kd, r), w)) : {Nat.add(cost(rest, kd, r), Nat.add(W.cost(xs), w)) == _ : Nat}
  W.add.swap(cost(rest, kd, r), W.cost(xs), w)

# the frames of a template for the frames fs of the state, which stand for hs
def frs.ok(~limits: Cfg.Limits, fs: List<&2, Dr.Fr>, +t: Dr.Tab, +mk: Dr.Mark, +b: Dr.Abs, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +hole: Bool, +tk: R.TabOk(t, x, env, r), +q: Maybe<&2, D.Rho()>, +w: Nat, +kf: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, d: L.FramesAre(D.Frs.den(R.Cx.defs(x), r, fs, kf), hs),
  +h: A.Out(b, p => A.Any(p), x, env, r, hole, q, w)) -> FrsOut(Dr.Abs.frs(~limits, t, fs, mk, b), x, env, r, hole, q, kf, hs, Nat.add(cost(fs, R.Cx.defs(x), r), w)):
  match fs:
    case Nil{}:
      A.weak(b, p => A.Any(p), p => L.FramesAre(Some{kf}, hs), x, env, r, hole, q, w, w, W.le.refl(w), h, p => g => d)
    case Con{Dr.Fr{+f, +vs, +mk0}, +rest}:
      cons.use(f, D.Syms.den(R.Cx.defs(x), r, vs), D.Frs.den(R.Cx.defs(x), r, rest, kf), z => FrsOut(Dr.Abs.frs(~limits, t, Con{Dr.Fr{f, vs, mk0}, rest}, mk, b), x, env, r, hole, q, kf, z, Nat.add(cost(Con{Dr.Fr{f, vs, mk0}, rest}, R.Cx.defs(x), r), w)), hs, d,
        xs => js => +i => j => (%cost.con(f, vs, mk0, rest, R.Cx.defs(x), r, xs, w, i) : FrsOut(Dr.Abs.frs(~limits, t, Con{Dr.Fr{f, vs, mk0}, rest}, mk, b), x, env, r, hole, q, kf, Con{Cd.Frame{f, xs}, js}, _);
          %Equal.sym(Dr.AbsFrs, Dr.Abs.frs(~limits, t, Con{Dr.Fr{f, vs, mk0}, rest}, mk, b), Dr.AbsFrs.then(Dr.Abs.syms(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, False{}, vs, b), f, mk, b2 => Dr.Abs.frs(~limits, t, rest, Dr.Mark.some{}, b2)), Fu.frs.is(~limits, t, f, vs, mk0, rest, mk, b)) : FrsOut(_, x, env, r, hole, q, kf, Con{Cd.Frame{f, xs}, js}, Nat.add(cost(rest, R.Cx.defs(x), r), Nat.add(W.cost(xs), w)));
          frs.next(Dr.Abs.syms(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, False{}, vs, b), b2 => Dr.Abs.frs(~limits, t, rest, Dr.Mark.some{}, b2), f, mk, x, env, r, hole, q, Nat.add(W.cost(xs), w), Nat.add(cost(rest, R.Cx.defs(x), r), Nat.add(W.cost(xs), w)), kf, xs, js,
            S.syms.ok(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, False{}, vs, b, x, env, r, hole, tk, q, w, xs, i, h),
            b2 => q2 => o => frs.ok(~limits, rest, t, Dr.Mark.some{}, b2, x, env, r, hole, tk, q2, Nat.add(W.cost(xs), w), kf, js, j, o))))

# Words of frames
# ---------------

# a frame and the frames after it: more than two words are left
def more.words(+f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk: Dr.Mark, +rest: List<&2, Dr.Fr>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +kf: List<&2, Cd.Frame>, -hs: List<&2, Cd.Frame>, d: L.FramesAre(D.Frs.den(kd, r, Con{Dr.Fr{f, vs, mk}, rest}, kf), hs),
  g: @+js: List<&2, Cd.Frame> -> L.FramesAre(D.Frs.den(kd, r, rest, kf), js) -> W.Le(Nat.add(cost(rest, kd, r), Sp.Frames.words(kf)), Sp.Frames.words(js))) ->
  W.Le(2n+Nat.add(cost(Con{Dr.Fr{f, vs, mk}, rest}, kd, r), Sp.Frames.words(kf)), Sp.Frames.words(hs)):
  cons.use(f, D.Syms.den(kd, r, vs), D.Frs.den(kd, r, rest, kf), z => W.Le(2n+Nat.add(cost(Con{Dr.Fr{f, vs, mk}, rest}, kd, r), Sp.Frames.words(kf)), Sp.Frames.words(z)), hs, d,
    xs => js => i => j => (%Equal.sym(Maybe<&2, Cd.Val>, D.Syms.den(kd, r, vs), Some{xs}, i) : W.Le(2n+Nat.add(Nat.add(D.Maybe.words(_, True{}), cost(rest, kd, r)), Sp.Frames.words(kf)), 2n+Nat.add(W.cost(xs), Sp.Frames.words(js)));
      W.le.from(Nat.add(Nat.add(W.cost(xs), cost(rest, kd, r)), Sp.Frames.words(kf)), Nat.add(W.cost(xs), Nat.add(cost(rest, kd, r), Sp.Frames.words(kf))), Nat.add(W.cost(xs), Sp.Frames.words(js)),
        Kt.add.assoc(W.cost(xs), cost(rest, kd, r), Sp.Frames.words(kf)), W.le.add(W.cost(xs), W.cost(xs), Nat.add(cost(rest, kd, r), Sp.Frames.words(kf)), Sp.Frames.words(js), W.le.refl(W.cost(xs)), g(js, j)))))

# two words for each frame, and those of its list
def frs.words(fs: List<&2, Dr.Fr>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +kf: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, d: L.FramesAre(D.Frs.den(kd, r, fs, kf), hs)) -> W.Le(Nat.add(cost(fs, kd, r), Sp.Frames.words(kf)), Sp.Frames.words(hs)):
  match fs:
    case Nil{}:
      %K.some.inj(List<&2, Cd.Frame>, kf, hs, d) : W.Le(Sp.Frames.words(kf), Sp.Frames.words(_))
      W.le.refl(Sp.Frames.words(kf))
    case Con{Dr.Fr{+f, +vs, +mk}, +rest}:
      W.le.trans(Nat.add(cost(Con{Dr.Fr{f, vs, mk}, rest}, kd, r), Sp.Frames.words(kf)), 2n+Nat.add(cost(Con{Dr.Fr{f, vs, mk}, rest}, kd, r), Sp.Frames.words(kf)), Sp.Frames.words(hs),
        W.le.more(2n, Nat.add(cost(Con{Dr.Fr{f, vs, mk}, rest}, kd, r), Sp.Frames.words(kf))), more.words(f, vs, mk, rest, kd, r, kf, hs, d, i => j => frs.words(rest, kd, r, kf, i, j)))
