# Drive: the frames that a block pushes
# =====================================

import Base
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_fuel.bend as Fu
import ./tab_less.bend as L
import ./tab_nat.bend as W
import ./tab_frs.bend as F
import ./tab_made.bend as M

# a frame of Flow for the block h, on the frames of the pushes ps

# the words of the captured values, when the visit started with none
def frame.of(+n: Nat, +a: Nat, +b: Nat, +c: Nat, h: W.Le(n, Nat.add(a, 0n)), g: W.Le(2n+Nat.add(a, b), c)) -> W.Le(2n+Nat.add(n, b), c):
  W.le.trans(2n+Nat.add(n, b), 2n+Nat.add(a, b), c, W.le.add(n, a, b, b, W.le.to(n, Nat.add(a, 0n), a, h, W.add.zero(a)), W.le.refl(b)), g)

# res: the pushes of the older frames, which are js
def push.made(a: Dr.AbsFrs, res: Dr.Pushes, -sl: Bool, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), -q: Maybe<&2, D.Rho()>, +gs: List<&2, Cd.Frame>, +js: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, +w: Nat, h: F.FrsOut(a, x, env, r, True{}, q, js, hs, Nat.add(w, 0n)),
  l: W.Le(2n+Nat.add(w, Sp.Frames.words(js)), Sp.Frames.words(hs)), g: T.Pushes.make(res, x, env, r, gs, js)) -> T.Pushes.make(Dr.Made.push(Dr.Frs.made(a, Fl.Way.frame{}, sl), u => res), x, env, r, gs, hs):
  match a res:
    case Dr.AbsFrs{+fs, Dr.Abs{_, as, +t, None{}, True{}}} Dr.Pushes.ok{ps}:
      (+us, (+ys, ((e, (c, m)), (+p, (_, (k, (_, d))))))) = h
      {\{Tuple: e1 => e2 => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, List.reverse(&2, Fl.Atom, as)), Some{us}, e1) : L.FramesAre(R.Push.den(_, Dr.Tpl{Fl.Way.frame{}, Dr.Body.frs{fs}, t, sl}, R.Cx.env(x), R.Pushes.den(ps, R.Cx.env(x), env, gs)), hs); %Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, R.Pushes.den(ps, R.Cx.env(x), env, gs), Some{js}, g) : L.FramesAre(R.Push.den(Some{us}, Dr.Tpl{Fl.Way.frame{}, Dr.Body.frs{fs}, t, sl}, R.Cx.env(x), _), hs); %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(R.Cx.env(x), us), Some{ys}, e2) : L.FramesAre(D.Frame.den(Some{Dr.Tpl{Fl.Way.frame{}, Dr.Body.frs{fs}, t, sl}}, D.Env.defs(R.Cx.env(x)), D.Fit.terms{}, us, _, Some{js}), hs); M.frs.den(fs, t, sl, R.Cx.defs(x), us, ys, p, js, hs, c, k, d, frame.of(D.Held.size(ys), w, Sp.Frames.words(js), Sp.Frames.words(hs), m, l))); \{}} : @e3: R.Atoms.are(R.Cx.env(x), env, List.reverse(&2, Fl.Atom, as), us, ys) -> L.FramesAre(R.Pushes.den(Con{Dr.Push{Dr.Tpl{Fl.Way.frame{}, Dr.Body.frs{fs}, t, sl}, List.reverse(&2, Fl.Atom, as)}, ps}, R.Cx.env(x), env, gs), hs)}(e)
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, None{}, True{}}} Dr.Pushes.miss{_}:
      g
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, None{}, True{}}} Dr.Pushes.no{}:
      Unit{}
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, Some{_}, True{}}} _:
      (_, (_, (_, d))) = h
      d
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, None{}, False{}}} _:
      Unit{}
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, Some{_}, False{}}} _:
      Unit{}

# how many frames go with the first one
def More(+vs: List<&2, Dr.Sym>, +rest: List<&2, Dr.Fr>) -> Nat:
  Dr.Frs.count(rest, False{}, Nat.sub(Dr.Frs.room(), Nat.max(1n, Dr.Syms.weight(vs))))

def pushes(n: Nat, fs: List<&2, Dr.Fr>, +t: Dr.Tab, +sl: Bool, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tk: R.TabOk(t, x, env, r), +gs: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, e: L.FramesAre(D.Frs.den(R.Cx.defs(x), r, fs, gs), hs)) ->
  T.Pushes.make(Dr.Frs.pushes(n, t, sl, fs), x, env, r, gs, hs):
  match n fs:
    case 0n Nil{}:
      e
    case 1n+_ Nil{}:
      e
    case 0n Con{_, _}:
      Unit{}
    case 1n+(+m) Con{Dr.Fr{+f, +vs, +mk}, +rest}:
      +k = More(vs, rest)
      %Equal.sym(Dr.Pushes, Dr.Frs.pushes(1n+m, t, sl, fs), Dr.Made.push(Dr.Frs.tpl(t, Fl.Way.frame{}, Con{Dr.Fr{f, vs, mk}, List.take(&2, Dr.Fr, rest, More(vs, rest))}, sl), u => Dr.Frs.pushes(m, t, sl, List.drop(&2, Dr.Fr, rest, More(vs, rest)))), (%{{==} : {List.take(&2, Dr.Fr, Con{Dr.Fr{f, vs, mk}, rest}, 1n+More(vs, rest)) == Con{Dr.Fr{f, vs, mk}, List.take(&2, Dr.Fr, rest, More(vs, rest))} : List<&2, Dr.Fr>}} : {Dr.Frs.pushes(1n+m, t, sl, Con{Dr.Fr{f, vs, mk}, rest}) == Dr.Made.push(Dr.Frs.tpl(t, Fl.Way.frame{}, _, sl), u2 => Dr.Frs.pushes(m, t, sl, List.drop(&2, Dr.Fr, rest, More(vs, rest)))) : Dr.Pushes}; %{{==} : {List.drop(&2, Dr.Fr, Con{Dr.Fr{f, vs, mk}, rest}, 1n+More(vs, rest)) == List.drop(&2, Dr.Fr, rest, More(vs, rest)) : List<&2, Dr.Fr>}} : {Dr.Frs.pushes(1n+m, t, sl, Con{Dr.Fr{f, vs, mk}, rest}) == Dr.Made.push(Dr.Frs.tpl(t, Fl.Way.frame{}, List.take(&2, Dr.Fr, Con{Dr.Fr{f, vs, mk}, rest}, 1n+More(vs, rest)), sl), u2 => Dr.Frs.pushes(m, t, sl, _)) : Dr.Pushes}; %{{==} : {Dr.Frs.count(Con{Dr.Fr{f, vs, mk}, rest}, True{}, Dr.Frs.room()) == 1n+More(vs, rest) : Nat}} : {Dr.Frs.pushes(1n+m, t, sl, Con{Dr.Fr{f, vs, mk}, rest}) == Dr.Made.push(Dr.Frs.tpl(t, Fl.Way.frame{}, List.take(&2, Dr.Fr, Con{Dr.Fr{f, vs, mk}, rest}, _), sl), u2 => Dr.Frs.pushes(m, t, sl, List.drop(&2, Dr.Fr, Con{Dr.Fr{f, vs, mk}, rest}, _))) : Dr.Pushes}; Fu.push.is(m, t, sl, Dr.Fr{f, vs, mk}, rest))) : T.Pushes.make(_, x, env, r, gs, hs)
      {\{Tuple: +js2 => \{Tuple: b2 => c0 => (+c = {c0 : L.FramesAre(D.Frs.den(R.Cx.defs(x), r, Con{Dr.Fr{f, vs, mk}, List.take(&2, Dr.Fr, rest, k)}, js2), hs)}; push.made(Dr.Abs.frs(t, Con{Dr.Fr{f, vs, mk}, List.take(&2, Dr.Fr, rest, k)}, Dr.Mark.one{}, Dr.Abs.hole()), Dr.Frs.pushes(m, t, sl, List.drop(&2, Dr.Fr, rest, k)), sl, x, env, r, Some{Nil{}}, gs, js2, hs, F.cost(Con{Dr.Fr{f, vs, mk}, List.take(&2, Dr.Fr, rest, k)}, R.Cx.defs(x), r), F.frs.ok(Con{Dr.Fr{f, vs, mk}, List.take(&2, Dr.Fr, rest, k)}, t, Dr.Mark.one{}, Dr.Abs.hole(), x, env, r, True{}, tk, Some{Nil{}}, 0n, js2, hs, c, M.start.hole(x, env, r)), F.more.words(f, vs, mk, List.take(&2, Dr.Fr, rest, k), R.Cx.defs(x), r, js2, hs, c, i => j => F.frs.words(List.take(&2, Dr.Fr, rest, k), R.Cx.defs(x), r, js2, i, j)), pushes(m, List.drop(&2, Dr.Fr, rest, k), t, sl, x, env, r, tk, gs, js2, b2))); \{}}; \{}} : @s2: Sigma<&2, &2, List<&2, Cd.Frame>, js3 => R.P2(L.FramesAre(D.Frs.den(R.Cx.defs(x), r, List.drop(&2, Dr.Fr, rest, k), gs), js3), L.FramesAre(D.Frs.den(R.Cx.defs(x), r, Con{Dr.Fr{f, vs, mk}, List.take(&2, Dr.Fr, rest, k)}, js3), hs))> -> T.Pushes.make(Dr.Made.push(Dr.Frs.tpl(t, Fl.Way.frame{}, Con{Dr.Fr{f, vs, mk}, List.take(&2, Dr.Fr, rest, k)}, sl), u3 => Dr.Frs.pushes(m, t, sl, List.drop(&2, Dr.Fr, rest, k))), x, env, r, gs, hs)}(M.frs.split(fs, 1n+k, R.Cx.defs(x), r, gs, hs, e))

def T.pushes.ok(t, x, env, r, h, n, sl, fs, gs, hs, e):
  pushes(n, fs, t, sl, x, env, r, h, gs, hs, e)
