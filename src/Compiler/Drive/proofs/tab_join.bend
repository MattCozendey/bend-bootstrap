# Drive: a jump that gives a value to frames
# ==========================================

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_fuel.bend as Fu
import ./tab_kit.bend as K
import ./tab_less.bend as L
import ./tab_names.bend as N
import ./tab_nat.bend as W
import ./tab_tpl.bend as P
import ./tab_frs.bend as F
import ./tab_made.bend as M
import ./tab_push.bend as Pu
import ./tab_known.bend as Kn
import ./tab_start.bend as St

# the block of the frames f, fs gets the value u, which is v in K, and the values us
def join.go(-a: Fl.Atom, -as: List<&2, Fl.Atom>, +f: Dr.Fr, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +sl: Bool, +x: R.Cx, -env: Fl.Val, +gs: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, +u: Fl.Val, +v: Cd.Val, +us: Fl.Val, +ys: Cd.Val, +p: D.Rho(),
  hu: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, hv: R.Is(D.Val.den(R.Cx.env(x), u), v), ht: R.True(Ks.Val.is_term(v)), e: R.Atoms.are(R.Cx.env(x), env, as, us, ys), c: R.True(Ks.Val.are_terms(ys)), +k: P.TabIs(t, True{}, R.Cx.defs(x), us, ys, p),
  d: L.FramesAre(D.Frs.den(R.Cx.defs(x), p, Con{f, fs}, gs), hs), m: W.Le(2n+Nat.add(D.Held.size(ys), Sp.Frames.words(gs)), Sp.Frames.words(hs))) ->
  T.Jumps(Dr.Tpl{Fl.Way.run{}, Dr.Body.frs{Con{f, fs}}, t, sl}, Con{a, as}, False{}, x, env, gs, Cd.Step.ret(v, hs), R.Hands(v, hs)):
  +n = {P.are.con(a, as, R.Cx.env(x), env, u, us, v, ys, hu, hv, e) : R.Atoms.are(R.Cx.env(x), env, Con{a, as}, Fl.Val.con{u, us}, Cd.Val.con{v, ys})}
  +n1 = {K.fst({Fl.Atom.vals(env, Con{a, as}) == Some{Fl.Val.con{u, us}} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), Fl.Val.con{u, us}), Cd.Val.con{v, ys}), n) : {Fl.Atom.vals(env, Con{a, as}) == Some{Fl.Val.con{u, us}} : Maybe<&2, Fl.Val>}}
  +n2 = {K.snd({Fl.Atom.vals(env, Con{a, as}) == Some{Fl.Val.con{u, us}} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), Fl.Val.con{u, us}), Cd.Val.con{v, ys}), n) : R.Is(D.Val.den(R.Cx.env(x), Fl.Val.con{u, us}), Cd.Val.con{v, ys})}
  +g = {M.tab.fits(t, True{}, R.Cx.defs(x), us, ys, p, k) : R.True(D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, us}))}
  +i = {L.frs(R.Cx.defs(x), D.Tab.eval(R.Cx.defs(x), t, Con{None{}, D.Rho.of(ys)}), D.Tab.eval(R.Cx.defs(x), t, Con{Some{v}, D.Rho.of(ys)}), Kn.known.less(t, R.Cx.defs(x), v, ys), Con{f, fs}, gs, hs,
      (%M.tab.eval(t, True{}, R.Cx.defs(x), us, ys, p, k) : L.FramesAre(D.Frs.den(R.Cx.defs(x), _, Con{f, fs}, gs), hs); d)) : L.FramesAre(D.Frs.den(R.Cx.defs(x), D.Tab.eval(R.Cx.defs(x), t, D.Rho.of(Cd.Val.con{v, ys})), Con{f, fs}, gs), hs)}
  +j = {St.first.is(t, R.Cx.defs(x), us, ys, v, g) : R.Is(D.Rho.at(D.Tab.eval(R.Cx.defs(x), t, D.Rho.of(Cd.Val.con{v, ys})), 0n), v)}
  (Fl.Val.con{u, us}, (n1,
    (Kn.pos.mk(D.Fit.terms{}, Fl.Way.run{}, Dr.Body.frs{Con{f, fs}}, t, sl, R.Cx.env(x), Fl.Val.con{u, us}, Cd.Val.con{v, ys}, gs, Cd.Step.ret(v, hs), n2, St.fit.con(v, ys, c, ht), Kn.fits.fill(t, u, us, g),
        St.ret.at(Con{f, fs}, R.Cx.defs(x), D.Tab.eval(R.Cx.defs(x), t, D.Rho.of(Cd.Val.con{v, ys})), gs, hs, v, i, j)),
      Kn.fits.mk(Fl.Way.run{}, Dr.Body.frs{Con{f, fs}}, t, sl, R.Cx.env(x), Fl.Val.con{u, us}, Cd.Val.con{v, ys}, gs, R.Hands(v, hs), n2,
        St.ret.words(Con{f, fs}, R.Cx.defs(x), D.Tab.eval(R.Cx.defs(x), t, D.Rho.of(Cd.Val.con{v, ys})), gs, hs, v, i, j), St.ret.gives(v, ys, Sp.Frames.words(gs), Sp.Frames.words(hs), m)))))

def join.made(b: Dr.AbsFrs, +a: Fl.Atom, +sl: Bool, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), -q: Maybe<&2, D.Rho()>, +gs: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, +w: Nat, +u: Fl.Val, +v: Cd.Val, hu: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>},
  hv: R.Is(D.Val.den(R.Cx.env(x), u), v), ht: R.True(Ks.Val.is_term(v)), h: F.FrsOut(b, x, env, r, True{}, q, gs, hs, Nat.add(w, 0n)), l: W.Le(2n+Nat.add(w, Sp.Frames.words(gs)), Sp.Frames.words(hs))) ->
  T.Made.jumps(T.Made.first(Dr.Frs.made(b, Fl.Way.run{}, sl), a), False{}, x, env, r, gs, Cd.Step.ret(v, hs), R.Hands(v, hs)):
  match b:
    case Dr.AbsFrs{Con{+f, +fs}, Dr.Abs{_, +as, +t, None{}, True{}}}:
      (+us, (+ys, ((e, (c, m)), (+p, (_, (k, (_, d))))))) = h
      join.go(a, List.reverse(&2, Fl.Atom, as), f, fs, t, sl, x, env, gs, hs, u, v, us, ys, p, hu, hv, ht, e, c, k, d, Pu.frame.of(D.Held.size(ys), w, Sp.Frames.words(gs), Sp.Frames.words(hs), m, l))
    case Dr.AbsFrs{Nil{}, Dr.Abs{_, +as, +t, None{}, True{}}}:
      (_, (_, (_, (_, (_, (_, (_, d))))))) = h
      St.ret.none(w, gs, hs, T.Jumps(Dr.Tpl{Fl.Way.run{}, Dr.Body.frs{Nil{}}, t, sl}, Con{a, List.reverse(&2, Fl.Atom, as)}, False{}, x, env, gs, Cd.Step.ret(v, hs), R.Hands(v, hs)), d, l)
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, Some{_}, True{}}}:
      (_, (_, (_, d))) = h
      d
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, None{}, False{}}}:
      Unit{}
    case Dr.AbsFrs{_, Dr.Abs{_, _, _, Some{_}, False{}}}:
      Unit{}

def join.ok(~limits: Cfg.Limits, f: Dr.Fr, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +sl: Bool, +fs: List<&2, Dr.Fr>, +gs: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, +e: L.FramesAre(D.Frs.den(R.Cx.defs(x), r, Con{f, fs}, gs), hs), +a: Fl.Atom, +v: Cd.Val,
  k: Sigma<&2, &2, Fl.Val, u => R.P2({Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), u), v))>, w: R.True(Ks.Val.is_term(v))) ->
  T.Made.jumps(T.Made.first(Dr.Frs.tpl(~limits, t, Fl.Way.run{}, Con{f, fs}, sl), a), False{}, x, env, r, gs, Cd.Step.ret(v, hs), R.Hands(v, hs)):
  match f:
    case Dr.Fr{+c, +vs, +mk}:
      (+u, (hu, hv)) = k
      %Equal.sym(Dr.Made, Dr.Frs.tpl(~limits, t, Fl.Way.run{}, Con{Dr.Fr{c, vs, mk}, fs}, sl), Dr.Frs.made(Dr.Abs.frs(~limits, t, Con{Dr.Fr{c, vs, mk}, fs}, Dr.Mark.one{}, Dr.Abs.hole()), Fl.Way.run{}, sl), Fu.one.is(~limits, t, Fl.Way.run{}, Con{Dr.Fr{c, vs, mk}, fs}, sl)) :
        T.Made.jumps(T.Made.first(_, a), False{}, x, env, r, gs, Cd.Step.ret(v, hs), R.Hands(v, hs))
      join.made(Dr.Abs.frs(~limits, t, Con{Dr.Fr{c, vs, mk}, fs}, Dr.Mark.one{}, Dr.Abs.hole()), a, sl, x, env, r, Some{Nil{}}, gs, hs, F.cost(Con{Dr.Fr{c, vs, mk}, fs}, R.Cx.defs(x), r), u, v, hu, hv, w,
        F.frs.ok(~limits, Con{Dr.Fr{c, vs, mk}, fs}, t, Dr.Mark.one{}, Dr.Abs.hole(), x, env, r, True{}, h, Some{Nil{}}, 0n, gs, hs, e, M.start.hole(x, env, r)),
        F.more.words(c, vs, mk, fs, R.Cx.defs(x), r, gs, hs, e, i => j => F.frs.words(fs, R.Cx.defs(x), r, gs, i, j)))

def T.join.ok(limits, t, x, env, r, h, sl, f, fs, gs, hs, e, a, v, k, w):
  join.ok(~limits, f, t, x, env, r, h, sl, fs, gs, hs, e, a, v, N.vals.at(Fl.Atom.val(env, a), R.Cx.env(x), v, k), w)
