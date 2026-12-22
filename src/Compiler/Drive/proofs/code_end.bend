# Drive, codes: ret and min
# =========================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_step.bend as Se
import ./code_act.bend as Ac
import ./code_tail.bend as Ta
import ./code_ret.bend as Re

# Values for the frames
# ---------------------

# the frames get the value v of the symbol y, once K has run the code at hand
def ret.next(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n), +gs: List<&2, Cd.Frame>,
  +a: St.Below(fs, x, r, gs), +xs: Cd.Val, k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c, xs, gs}} : Cd.Step}, +y: Dr.Sym, +v: Cd.Val, +b: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v), en: Ru.Ends(R.Cx.defs(x), Cd.State{c, xs, gs}, v, gs)) ->
  R.Act.is(Dr.St.ret(Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode.moved(o)}, y), x, env):
  Ki.sig.use(Nat, j => R.P2({R.Cx.at(x, 1n+Nat.add(n, j)) == Cd.Step.ret(v, gs) : Cd.Step}, R.Held(x, 1n+Nat.add(n, j), 4n, R.Hands(v, gs))), R.Act.is(Dr.St.ret(Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode.moved(o)}, y), x, env),
    Ru.at.ends(x, n, Cd.State{c, xs, gs}, v, gs, k0, en),
    j => q => Ki.p2.use({R.Cx.at(x, 1n+Nat.add(n, j)) == Cd.Step.ret(v, gs) : Cd.Step}, R.Held(x, 1n+Nat.add(n, j), 4n, R.Hands(v, gs)), R.Act.is(Dr.St.ret(Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode.moved(o)}, y), x, env), q,
      k => m => A.ret.ok(x, Dr.Run.code{c, e}, fs, t, Dr.Mode.moved(o), y, env, r, 1n+Nat.add(n, j),
        St.val.at(c, e, fs, t, o, x, env, r, n, h, y, t, r, St.grown.refl(r), St.tab.of(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, h), gs, a, v, b, j, k, m))))

def ret.leaf(+kd: List<&2, Cd.Def>, +a: Cd.Atom, +E: Cd.Val, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +e: R.Is(Cd.Atom.val(kd, E, a), v)) -> Ru.Ends(kd, Cd.State{Cd.Code.ret{a}, E, fs}, v, fs):
  +s = {Cd.State{Cd.Code.ret{a}, E, fs} : Cd.State}
  (s, (Ru.gets.refl(kd, s), ((%Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, E, a), Some{v}, e) : {Cd.Step.with(_, x => Cd.Step.ret(x, fs)) == Cd.Step.ret(v, fs) : Cd.Step}; {==}),
    (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, E, a), Some{v}, e) : {Some{Nat.add(Sp.Maybe.words(_), Sp.Frames.words(fs))} == Some{R.Hands(v, fs)} : Maybe<&2, Nat>}; {==}))))

def code.ret(+x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Se.at(Cd.Code.ret{a}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(Cd.Code.ret{a}, e, fs, t, o, cx, x, env):
  Se.one.use(Cd.Code.ret{a}, a, xs => gs => v => Cd.Step.ret(v, gs), e, fs, t, o, x, env, r, n, A.Code.right(Cd.Code.ret{a}, e, fs, t, o, cx, x, env), h, Se.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => v => p => b => k0 => d => s => k => ret.next(Cd.Code.ret{a}, e, fs, t, o, x, env, r, n, h, gs, p, xs, k0, Dr.Atom.sym(e, a), v, s, ret.leaf(R.Cx.defs(x), a, xs, gs, v, d)))
