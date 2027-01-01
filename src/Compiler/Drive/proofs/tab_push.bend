# Drive: the frames that a block pushes
# =====================================

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as Kt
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
import ./waits.bend as Wa
import ./tab_kit.bend as Kk

# a frame of Flow for the block h, on the frames of the pushes ps
def push.den(-h: Dr.Tpl, -as: List<&2, Fl.Atom>, -ps: List<&2, Dr.Push>, -E: D.Env, -env: Fl.Val, -us: Fl.Val, -ys: Cd.Val, -gs: List<&2, Cd.Frame>, -js: List<&2, Cd.Frame>, -hs: List<&2, Cd.Frame>, e: R.Atoms.are(E, env, as, us, ys),
  g: L.FramesAre(R.Pushes.den(ps, E, env, gs), js), d: L.FramesAre(D.Frame.den(Some{h}, D.Env.defs(E), D.Fit.terms{}, us, Some{ys}, Some{js}), hs)) -> L.FramesAre(R.Pushes.den(Con{Dr.Push{h, as}, ps}, E, env, gs), hs):
  (e1, e2) = e
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, as), Some{us}, e1) : L.FramesAre(R.Push.den(_, h, E, R.Pushes.den(ps, E, env, gs)), hs)
  %Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, R.Pushes.den(ps, E, env, gs), Some{js}, g) : L.FramesAre(R.Push.den(Some{us}, h, E, _), hs)
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, us), Some{ys}, e2) : L.FramesAre(D.Frame.den(Some{h}, D.Env.defs(E), D.Fit.terms{}, us, _, Some{js}), hs)
  d

# the words of the captured values, when the visit started with none
def frame.of(+n: Nat, +a: Nat, +b: Nat, +c: Nat, h: W.Le(n, Nat.add(a, 0n)), g: W.Le(2n+Nat.add(a, b), c)) -> W.Le(2n+Nat.add(n, b), c):
  W.le.trans(2n+Nat.add(n, b), 2n+Nat.add(a, b), c, W.le.add(n, a, b, b, W.le.to(n, Nat.add(a, 0n), a, h, Kt.add.zero(a)), W.le.refl(b)), g)

# the pushes res of the older frames, which are js: there is none, or no list goes to js
def Olds(res: Dr.Pushes, -js: List<&2, Cd.Frame>) -> Data:
  match res:
    case Dr.Pushes.ok{Nil{}}:
      Unit
    case _:
      R.Plain(js)

def olds.any(res: Dr.Pushes, -js: List<&2, Cd.Frame>, h: R.Plain(js)) -> Olds(res, js):
  match res:
    case Dr.Pushes.ok{Nil{}}:
      Unit{}
    case Dr.Pushes.ok{Con{_, _}}:
      h
    case Dr.Pushes.miss{_}:
      h
    case Dr.Pushes.no{}:
      h

def olds.of(~limits: Cfg.Limits, m: Nat, old: List<&2, Dr.Fr>, +t: Dr.Tab, +sl: Bool, +kd: List<&2, Cd.Def>, +r: D.Rho(), +gs: List<&2, Cd.Frame>, -js: List<&2, Cd.Frame>, h: {D.Frs.den(kd, r, old, gs) == Some{js} : Maybe<&2, List<&2, Cd.Frame>>}, e: R.True(Wa.First.fine(old))) ->
  Olds(Dr.Frs.pushes(~limits, m, t, sl, old), js):
  match m old:
    case 0n Nil{}:
      Unit{}
    case 1n+_ Nil{}:
      Unit{}
    case 0n Con{+f, +rest}:
      Wa.fine.den(Con{f, rest}, kd, r, gs, js, h, e, {==})
    case 1n+(+p) Con{+f, +rest}:
      olds.any(Dr.Frs.pushes(~limits, 1n+p, t, sl, Con{f, rest}), js, Wa.fine.den(Con{f, rest}, kd, r, gs, js, h, e, {==}))

def later.of(ps: List<&2, Dr.Push>, +E: D.Env, +env: Fl.Val, +gs: List<&2, Cd.Frame>, -js: List<&2, Cd.Frame>, d: {R.Pushes.den(ps, E, env, gs) == Some{js} : Maybe<&2, List<&2, Cd.Frame>>}, o: Olds(Dr.Pushes.ok{ps}, js)) -> R.True(R.Later.fine(ps, E, env, gs)):
  match ps:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      %Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, R.Pushes.den(Con{h, rest}, E, env, gs), Some{js}, d) : R.True(Bool.not(D.Tops.waits(_)))
      %Equal.sym(Bool, D.Top.waits(js), False{}, o) : R.True(Bool.not(_))
      {==}

# res: the pushes of the older frames, which are js
def push.made(a: Dr.AbsFrs, res: Dr.Pushes, -sl: Bool, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), -q: Maybe<&2, D.Rho()>, +gs: List<&2, Cd.Frame>, +js: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, +w: Nat, h: F.FrsOut(a, x, env, r, True{}, q, js, hs, Nat.add(w, 0n)),
  l: W.Le(2n+Nat.add(w, Sp.Frames.words(js)), Sp.Frames.words(hs)), g: T.Pushes.make(res, x, env, r, gs, js), o: Olds(res, js)) -> T.Pushes.make(Dr.Made.push(Dr.Frs.made(a, Fl.Way.frame{}, sl), u => res), x, env, r, gs, hs):
  match a res:
    case Dr.AbsFrs{+fs, Dr.Abs{_, as, +t, None{}, True{}}} Dr.Pushes.ok{+ps}:
      (+us, (+ys, ((e, (c, m)), (+p, (_, (k, (_, d))))))) = h
      (+g1, g2) = g
      (push.den(Dr.Tpl{Fl.Way.frame{}, Dr.Body.frs{fs}, t, sl}, List.reverse(&2, Fl.Atom, as), ps, R.Cx.env(x), env, us, ys, gs, js, hs, e, g1,
        M.frs.den(fs, t, sl, R.Cx.defs(x), us, ys, p, js, hs, c, k, d, frame.of(D.Held.size(ys), w, Sp.Frames.words(js), Sp.Frames.words(hs), m, l))),
        Kk.and.i(R.Later.fine(ps, R.Cx.env(x), env, gs), R.Tails(ps, R.Cx.env(x), env, gs), later.of(ps, R.Cx.env(x), env, gs, js, g1, o), g2))
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, None{}, True{}}} Dr.Pushes.miss{_}:
      g
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, None{}, True{}}} Dr.Pushes.no{}:
      Unit{}
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, Some{i}, True{}}} _:
      (_, (_, (_, d))) = h
      d
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, None{}, False{}}} _:
      Unit{}
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, Some{_}, False{}}} _:
      Unit{}

# the frames fs in one block, on the older ones, which are js
def push.any(~limits: Cfg.Limits, +fs: List<&2, Dr.Fr>, res: Dr.Pushes, +t: Dr.Tab, +sl: Bool, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), tk: R.TabOk(t, x, env, r), +gs: List<&2, Cd.Frame>, +js: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, d: L.FramesAre(D.Frs.den(R.Cx.defs(x), r, fs, js), hs),
  l: W.Le(2n+Nat.add(F.cost(fs, R.Cx.defs(x), r), Sp.Frames.words(js)), Sp.Frames.words(hs)), g: T.Pushes.make(res, x, env, r, gs, js), o: Olds(res, js)) -> T.Pushes.make(Dr.Made.push(Dr.Frs.tpl(~limits, t, Fl.Way.frame{}, fs, sl), u => res), x, env, r, gs, hs):
  push.made(Dr.Abs.frs(~limits, t, fs, Dr.Mark.one{}, Dr.Abs.hole()), res, sl, x, env, r, Some{Nil{}}, gs, js, hs, F.cost(fs, R.Cx.defs(x), r),
    F.frs.ok(~limits, fs, t, Dr.Mark.one{}, Dr.Abs.hole(), x, env, r, True{}, tk, Some{Nil{}}, 0n, js, hs, d, M.start.hole(x, env, r)), l, g, o)

def push.two(~limits: Cfg.Limits, +fs: List<&2, Dr.Fr>, res: Dr.Pushes, +t: Dr.Tab, +sl: Bool, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), tk: R.TabOk(t, x, env, r), +gs: List<&2, Cd.Frame>, +js: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, d: L.FramesAre(D.Frs.den(R.Cx.defs(x), r, fs, js), hs),
  l: W.Le(2n+Nat.add(F.cost(fs, R.Cx.defs(x), r), Sp.Frames.words(js)), Sp.Frames.words(hs)), g: R.P2(T.Pushes.make(res, x, env, r, gs, js), Olds(res, js))) -> T.Pushes.make(Dr.Made.push(Dr.Frs.tpl(~limits, t, Fl.Way.frame{}, fs, sl), u => res), x, env, r, gs, hs):
  (g1, o) = g
  push.any(~limits, fs, res, t, sl, x, env, r, tk, gs, js, hs, d, l, g1, o)

# the first frames in one block, and the older ones
def push.step(~limits: Cfg.Limits, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk: Dr.Mark, +top: List<&2, Dr.Fr>, +old: List<&2, Dr.Fr>, res: Dr.Pushes, +t: Dr.Tab, +sl: Bool, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tk: R.TabOk(t, x, env, r), +gs: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>,
  s: Sigma<&2, &2, List<&2, Cd.Frame>, js => R.P2(L.FramesAre(D.Frs.den(R.Cx.defs(x), r, old, gs), js), L.FramesAre(D.Frs.den(R.Cx.defs(x), r, Con{Dr.Fr{f, vs, mk}, top}, js), hs))>,
  g: @+js: List<&2, Cd.Frame> -> L.FramesAre(D.Frs.den(R.Cx.defs(x), r, old, gs), js) -> R.P2(T.Pushes.make(res, x, env, r, gs, js), Olds(res, js))) ->
  T.Pushes.make(Dr.Made.push(Dr.Frs.tpl(~limits, t, Fl.Way.frame{}, Con{Dr.Fr{f, vs, mk}, top}, sl), u => res), x, env, r, gs, hs):
  (+js, (b, c0)) = s
  +c = {c0 : L.FramesAre(D.Frs.den(R.Cx.defs(x), r, Con{Dr.Fr{f, vs, mk}, top}, js), hs)}
  push.two(~limits, Con{Dr.Fr{f, vs, mk}, top}, res, t, sl, x, env, r, tk, gs, js, hs, c, F.more.words(f, vs, mk, top, R.Cx.defs(x), r, js, hs, c, i => j => F.frs.words(top, R.Cx.defs(x), r, js, i, j)), g(js, b))

# how many frames go with the first one
def More(~limits: Cfg.Limits, +vs: List<&2, Dr.Sym>, +rest: List<&2, Dr.Fr>) -> Nat:
  Dr.Frs.count(rest, False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Nat.max(1n, Dr.Syms.weight(vs))))

def count.is(~limits: Cfg.Limits, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk: Dr.Mark, +rest: List<&2, Dr.Fr>) -> {Dr.Frs.count(Con{Dr.Fr{f, vs, mk}, rest}, True{}, Cfg.limit(~Dr.Frs.room(limits))) == 1n+More(~limits, vs, rest) : Nat}:
  {==}

def take.is(+f: Dr.Fr, +rest: List<&2, Dr.Fr>, +k: Nat) -> {List.take(&2, Dr.Fr, Con{f, rest}, 1n+k) == Con{f, List.take(&2, Dr.Fr, rest, k)} : List<&2, Dr.Fr>}:
  {==}

def drop.is(+f: Dr.Fr, +rest: List<&2, Dr.Fr>, +k: Nat) -> {List.drop(&2, Dr.Fr, Con{f, rest}, 1n+k) == List.drop(&2, Dr.Fr, rest, k) : List<&2, Dr.Fr>}:
  {==}

def step.is(~limits: Cfg.Limits, +m: Nat, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk: Dr.Mark, +rest: List<&2, Dr.Fr>, +t: Dr.Tab, +sl: Bool) ->
  {Dr.Frs.pushes(~limits, 1n+m, t, sl, Con{Dr.Fr{f, vs, mk}, rest}) == Dr.Made.push(Dr.Frs.tpl(~limits, t, Fl.Way.frame{}, Con{Dr.Fr{f, vs, mk}, List.take(&2, Dr.Fr, rest, More(~limits, vs, rest))}, sl), u => Dr.Frs.pushes(~limits, m, t, sl, List.drop(&2, Dr.Fr, rest, More(~limits, vs, rest)))) : Dr.Pushes}:
  %take.is(Dr.Fr{f, vs, mk}, rest, More(~limits, vs, rest)) : {Dr.Frs.pushes(~limits, 1n+m, t, sl, Con{Dr.Fr{f, vs, mk}, rest}) == Dr.Made.push(Dr.Frs.tpl(~limits, t, Fl.Way.frame{}, _, sl), u => Dr.Frs.pushes(~limits, m, t, sl, List.drop(&2, Dr.Fr, rest, More(~limits, vs, rest)))) : Dr.Pushes}
  %drop.is(Dr.Fr{f, vs, mk}, rest, More(~limits, vs, rest)) : {Dr.Frs.pushes(~limits, 1n+m, t, sl, Con{Dr.Fr{f, vs, mk}, rest}) == Dr.Made.push(Dr.Frs.tpl(~limits, t, Fl.Way.frame{}, List.take(&2, Dr.Fr, Con{Dr.Fr{f, vs, mk}, rest}, 1n+More(~limits, vs, rest)), sl), u => Dr.Frs.pushes(~limits, m, t, sl, _)) : Dr.Pushes}
  %count.is(~limits, f, vs, mk, rest) : {Dr.Frs.pushes(~limits, 1n+m, t, sl, Con{Dr.Fr{f, vs, mk}, rest}) == Dr.Made.push(Dr.Frs.tpl(~limits, t, Fl.Way.frame{}, List.take(&2, Dr.Fr, Con{Dr.Fr{f, vs, mk}, rest}, _), sl), u => Dr.Frs.pushes(~limits, m, t, sl, List.drop(&2, Dr.Fr, Con{Dr.Fr{f, vs, mk}, rest}, _))) : Dr.Pushes}
  Fu.push.is(~limits, m, t, sl, Dr.Fr{f, vs, mk}, rest)

def pushes(~limits: Cfg.Limits, n: Nat, fs: List<&2, Dr.Fr>, +t: Dr.Tab, +sl: Bool, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tk: R.TabOk(t, x, env, r), +gs: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, e: L.FramesAre(D.Frs.den(R.Cx.defs(x), r, fs, gs), hs)) ->
  T.Pushes.make(Dr.Frs.pushes(~limits, n, t, sl, fs), x, env, r, gs, hs):
  match n fs:
    case 0n Nil{}:
      (e, {==})
    case 1n+_ Nil{}:
      (e, {==})
    case 0n Con{_, _}:
      Unit{}
    case 1n+(+m) Con{Dr.Fr{+f, +vs, +mk}, +rest}:
      +k = More(~limits, vs, rest)
      %Equal.sym(Dr.Pushes, Dr.Frs.pushes(~limits, 1n+m, t, sl, Con{Dr.Fr{f, vs, mk}, rest}), Dr.Made.push(Dr.Frs.tpl(~limits, t, Fl.Way.frame{}, Con{Dr.Fr{f, vs, mk}, List.take(&2, Dr.Fr, rest, More(~limits, vs, rest))}, sl), u => Dr.Frs.pushes(~limits, m, t, sl, List.drop(&2, Dr.Fr, rest, More(~limits, vs, rest)))), step.is(~limits, m, f, vs, mk, rest, t, sl)) : T.Pushes.make(_, x, env, r, gs, hs)
      push.step(~limits, f, vs, mk, List.take(&2, Dr.Fr, rest, k), List.drop(&2, Dr.Fr, rest, k), Dr.Frs.pushes(~limits, m, t, sl, List.drop(&2, Dr.Fr, rest, k)), t, sl, x, env, r, tk, gs, hs,
        M.frs.split(Con{Dr.Fr{f, vs, mk}, rest}, 1n+k, R.Cx.defs(x), r, gs, hs, e), +js => +b => (pushes(~limits, m, List.drop(&2, Dr.Fr, rest, k), t, sl, x, env, r, tk, gs, js, b),
          olds.of(~limits, m, List.drop(&2, Dr.Fr, rest, k), t, sl, R.Cx.defs(x), r, gs, js, b, Wa.drop.fine(rest, False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Nat.max(1n, Dr.Syms.weight(vs)))))))

def T.pushes.ok(limits, t, x, env, r, h, n, sl, fs, gs, hs, e):
  pushes(~limits, n, fs, t, sl, x, env, r, h, gs, hs, e)
