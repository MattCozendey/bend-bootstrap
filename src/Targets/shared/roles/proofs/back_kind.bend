# What comes back to a frame is a term
# ====================================
#
# For Kinds.law of steps.bend. The program is right beside a run of K (../../../../Compiler/Drive/proofs/live.bend), and its instruction returns a
# value to the frame g. FACT comes: the value is a term when g waits for no list. For K gives it to this frame too (Rets), or the block of the frame
# starts right with it (Pops). FACT term: so it is for what comes back from the call of a cut (Ask.back of never_live.bend). The frame that a
# block with a cut pushes first waits for no list (offer_waits.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Code/spec.bend as Ks
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Drive/impl.bend as Dr
import ../../../../Compiler/Drive/proofs/den.bend as D
import ../../../../Compiler/Drive/proofs/live.bend as Lv
import ../../../../Compiler/Drive/proofs/live_walk.bend as Lw
import ../../../../Compiler/Drive/proofs/rel.bend as R
import ../../../../Compiler/Drive/proofs/run.bend as N
import ../../../../Compiler/Drive/proofs/run_book.bend as B
import ../../../../Compiler/Drive/proofs/run_long.bend as L
import ../../../../Compiler/Drive/proofs/run_spec.bend as S
import ../../../../Compiler/Drive/proofs/val_kit.bend as Vk
import ../../../Spirv/tuning.bend as Tus
import ../../../Wasm/tuning.bend as Tune
import ./cut_first.bend as Cf
import ./kinds_den.bend as Kd
import ./never_live.bend as Nl
import ./offer_waits.bend as Ow

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Bls(+p: Fs.Prog) -> List<&2, Fl.Block>:
  Fs.Prog.blocks(p)

def MV() -> Data:
  Maybe<&2, Fl.Val>

# K gives the value to the frame
# ------------------------------

def eq.is(a: Bool, b: Bool, h: T(Cd.Bool.is_eq(a, b))) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)

def rets.fit(b: Bool, +v: Fl.Val, +E: D.Env, +u: Cd.Val, d: R.Is(D.Val.den(E, v), u), f: R.True(D.Val.fits(D.Fit.sort(b), u)), w: No(b)) -> T(Fl.Val.is_term(v)):
  match b:
    case True{}:
      K.ft(T(Fl.Val.is_term(v)), w)
    case False{}:
      Kd.term(v, E, u, d, f)

def rets(-x: R.Cx, +E: D.Env, -n: Nat, +v: Fl.Val, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), +eE: {R.Cx.env(x) == E : D.Env}, h: N.Rets(x, n, v, Con{Fl.Frame{g, vs}, fs}), w: No(N.Fn.waits(E, g))) -> T(Fl.Val.is_term(v)):
  (+u, (+kf, (+b, (d, (f, ((_, t), _)))))) = h
  +t1 = {(%eE : R.True(N.Stack.takes(_, Con{Fl.Frame{g, vs}, fs}, b)); t) : R.True(N.Stack.takes(E, Con{Fl.Frame{g, vs}, fs}, b))}
  +q = {eq.is(N.Fn.waits(E, g), b, Vk.and.l(Cd.Bool.is_eq(N.Fn.waits(E, g), b), Bool.and(Cd.Bool.is_eq(D.Tops.waits(D.Stack.den(E, Con{Fl.Frame{g, vs}, fs})), b), N.Stack.takes(E, fs, N.Fn.gives(E, g))), t1)) : {N.Fn.waits(E, g) == b : Bool}}
  rets.fit(b, v, E, u, (%eE : R.Is(D.Val.den(_, v), u); d), f, (%q : No(_); w))

# The block of the frame starts with the value
# --------------------------------------------

def starts.fit(l: D.Fit, w: Fl.Way, +v: Fl.Val, +E: D.Env, +y: Cd.Val, +z: Cd.Val, d: R.Is(D.Val.den(E, v), y), +way: {w == Fl.Way.frame{} : Fl.Way}, f: T(D.Vals.fit(D.Fit.start(l, w), Cd.Val.con{y, z})), +nw: No(D.Fit.waits(l))) -> T(Fl.Val.is_term(v)):
  match l:
    case D.Fit.terms{}:
      Kd.term(v, E, y, d, Vk.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(z), f))
    case D.Fit.of{+w0, +ns}:
      +f1 = {(%way : T(D.Vals.fit(D.Fit.start(D.Fit.of{w0, ns}, _), Cd.Val.con{y, z})); f) : T(D.Vals.fit.of(Con{D.Fit.sort(w0), ns}, Cd.Val.con{y, z}))}
      rets.fit(w0, v, E, y, d, Vk.and.l(D.Val.fits(D.Fit.sort(w0), y), D.Vals.fit.of(ns, z), f1), nw)

def step.when(ok: Bool, -s: Unit -> Maybe<&2, Cd.Step>, -r: Cd.Step, h: {D.Step.when(ok, s) == Some{r} : Maybe<&2, Cd.Step>}) -> T(ok):
  match ok:
    case True{}:
      {==}
    case False{}:
      Vk.none.some(Cd.Step, T(False{}), r, h)

def pos.fit(ys: Maybe<&2, Cd.Val>, +l: D.Fit, +w: Fl.Way, +b: Dr.Body, +t: Dr.Tab, +v: Fl.Val, +vs: Fl.Val, +E: D.Env, +kf: List<&2, Cd.Frame>, -r: Cd.Step, e: {D.Val.den(E, Fl.Val.con{v, vs}) == ys : Maybe<&2, Cd.Val>}, +way: {w == Fl.Way.frame{} : Fl.Way},
  h: {D.Tpl.pos.of(ys, D.Fit.start(l, w), b, t, D.Env.defs(E), Fl.Val.con{v, vs}, kf) == Some{r} : Maybe<&2, Cd.Step>}, +nw: No(D.Fit.waits(l))) -> T(Fl.Val.is_term(v)):
  match ys:
    case None{}:
      Vk.none.some(Cd.Step, T(Fl.Val.is_term(v)), r, h)
    case Some{+xs}:
      Vk.con.use(D.Val.den(E, v), D.Val.den(E, vs), z => T(D.Vals.fit(D.Fit.start(l, w), z)) -> T(Fl.Val.is_term(v)), xs, e,
        +y => +z => p => q => +f => starts.fit(l, w, v, E, y, z, p, way, f, nw))(
          Vk.and.l(D.Vals.fit(D.Fit.start(l, w), xs), D.Tab.fits(False{}, t, Fl.Val.con{v, vs}),
            step.when(Bool.and(D.Vals.fit(D.Fit.start(l, w), xs), D.Tab.fits(False{}, t, Fl.Val.con{v, vs})), u => D.Body.pos(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(xs)), kf), r, h)))

def tpl.fit(t: Dr.Tpl, +l: D.Fit, +v: Fl.Val, +vs: Fl.Val, +E: D.Env, +kf: List<&2, Cd.Frame>, -r: Cd.Step, +way: {R.Tpl.way(t) == Fl.Way.frame{} : Fl.Way}, h: {D.Tpl.pos.if(l, t, E, Fl.Val.con{v, vs}, kf) == Some{r} : Maybe<&2, Cd.Step>}, +nw: No(D.Fit.waits(l))) -> T(Fl.Val.is_term(v)):
  match t:
    case Dr.Tpl{+w, +b, +t2, _}:
      pos.fit(D.Val.den(E, Fl.Val.con{v, vs}), l, w, b, t2, v, vs, E, kf, r, {==}, way, h, nw)

def pops(+x: R.Cx, +E: D.Env, -n: Nat, -q: Nat, +v: Fl.Val, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), +eE: {R.Cx.env(x) == E : D.Env}, h: N.Pops(Con{Fl.Frame{g, vs}, fs}, x, n, q, v), w: No(N.Fn.waits(E, g))) -> T(Fl.Val.is_term(v)):
  (+t, (+m, (+kf, (+way, (_, (_, (_, ((at, _), _)))))))) = h
  tpl.fit(t, D.Fn.gets(E, g), v, vs, E, kf, R.Cx.at(x, m), way, (%eE : {D.Tpl.pos.if(D.Fn.gets(_, g), t, _, Fl.Val.con{v, vs}, kf) == Some{R.Cx.at(x, m)} : Maybe<&2, Cd.Step>}; at), w)

# The state that returns it
# -------------------------

def alt.term(b: Bool, +x: R.Cx, +E: D.Env, -n: Nat, -q: Nat, +v: Fl.Val, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), +eE: {R.Cx.env(x) == E : D.Env}, h: R.Data.if(b, N.Rets(x, n, v, Con{Fl.Frame{g, vs}, fs}), N.Pops(Con{Fl.Frame{g, vs}, fs}, x, n, q, v)), w: No(N.Fn.waits(E, g))) -> T(Fl.Val.is_term(v)):
  match b:
    case True{}:
      rets(x, E, n, v, g, vs, fs, eE, h, w)
    case False{}:
      pops(x, E, n, q, v, g, vs, fs, eE, h, w)

def end.term(+x: R.Cx, +E: D.Env, -n: Nat, -q: Nat, +a: Fl.Atom, +env: Fl.Val, +v: Fl.Val, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), +eE: {R.Cx.env(x) == E : D.Env}, +val: {Fl.Atom.val(env, a) == Some{v} : MV()},
  h: N.End.right(Fl.State{Fl.Code.ret{a}, env, Con{Fl.Frame{g, vs}, fs}}, x, n, q), w: No(N.Fn.waits(E, g))) -> T(Fl.Val.is_term(v)):
  (+v2, (+val2, (+b, z))) = h
  %Vk.some.inj(Fl.Val, v2, v, Equal.trans(MV(), Some{v2}, Fl.Atom.val(env, a), Some{v}, Equal.sym(MV(), Fl.Atom.val(env, a), Some{v2}, val2), val)) : T(Fl.Val.is_term(_))
  alt.term(b, x, E, n, q, v2, g, vs, fs, eE, z, w)

def join.of(g: Nt.Fn, vs: Fl.Val, fs: Lw.Frs()) -> Bool:
  N.Frames.join(Con{Fl.Frame{g, vs}, fs})

# a block that returns to g is at its end
def runs.term(j: Nat, +p: Fs.Prog, +x: R.Cx, +E: D.Env, -n: Nat, -q: Nat, +e: Fl.State, +a: Fl.Atom, +env: Fl.Val, +v: Fl.Val, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), +eE: {R.Cx.env(x) == E : D.Env}, +val: {Fl.Atom.val(env, a) == Some{v} : MV()},
  h: {Fl.State.run(j, Bls(p), Fl.Step.next{Fl.State{Fl.Code.ret{a}, env, Con{Fl.Frame{g, vs}, fs}}}) == Fl.Step.next{e} : Fl.Step}, i: R.True(N.Inner(j, Bls(p), Fl.Step.next{Fl.State{Fl.Code.ret{a}, env, Con{Fl.Frame{g, vs}, fs}}})),
  z: N.End.right(e, x, n, q), nj: No(join.of(g, vs, fs)), w: No(N.Fn.waits(E, g))) -> T(Fl.Val.is_term(v)):
  match j:
    case 0n:
      +s = {Fl.State{Fl.Code.ret{a}, env, Con{Fl.Frame{g, vs}, fs}} : Fl.State}
      end.term(x, E, n, q, a, env, v, g, vs, fs, eE, val, (%Equal.sym(Fl.State, s, e, Lw.next.inj(s, e, h)) : N.End.right(_, x, n, q); z), w)
    case 1n+(+k):
      +s = {Fl.State{Fl.Code.ret{a}, env, Con{Fl.Frame{g, vs}, fs}} : Fl.State}
      K.ff(T(Fl.Val.is_term(v)), Equal.trans(Bool, False{}, join.of(g, vs, fs), True{}, Equal.sym(Bool, join.of(g, vs, fs), False{}, nj), Vk.and.l(join.of(g, vs, fs), N.Inner(k, Bls(p), Fl.State.step(Bls(p), s)), i)))

def is_ret(s: Fl.State) -> Bool:
  match s:
    case Fl.State{Fl.Code.ret{_}, _, _}:
      True{}
    case _:
      False{}

def evals.no(-G: Type, +a: Fl.Atom, +env: Fl.Val, +fs: Lw.Frs(), -x: R.Cx, -n: Nat, h: S.Evals.at(Fl.State{Fl.Code.ret{a}, env, fs}, x, n)) -> G:
  (+v, (+u, (+fs2, (+kf, (+e, _))))) = h
  K.ft(G, Equal.cong(Fl.State, Bool, z => is_ret(z), Fl.State{Fl.Code.ret{a}, env, fs}, Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.con{v, Fl.Val.nil{}}, fs2}, e))

def side.term(b: Bool, +p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +a: Fl.Atom, +env: Fl.Val, +v: Fl.Val, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), +val: {Fl.Atom.val(env, a) == Some{v} : MV()},
  h: R.Data.if(b, N.Runs(p, x, n, q, Fl.State{Fl.Code.ret{a}, env, Con{Fl.Frame{g, vs}, fs}}), S.Evals.at(Fl.State{Fl.Code.ret{a}, env, Con{Fl.Frame{g, vs}, fs}}, x, n)), nj: No(join.of(g, vs, fs)), w: No(N.Fn.waits(R.Cx.env(x), g))) -> T(Fl.Val.is_term(v)):
  match b:
    case True{}:
      (+j, (+e, (r, ((_, i), z)))) = h
      runs.term(j, p, x, R.Cx.env(x), n, q, e, a, env, v, g, vs, fs, {==}, val, r, i, z, nj, w)
    case False{}:
      evals.no(T(Fl.Val.is_term(v)), a, env, Con{Fl.Frame{g, vs}, fs}, x, n, h)

# FACT: what the program returns to a frame that waits for no list is a term
def comes(~limits: Cfg.Limits, +p: Fs.Prog, +x: R.Cx, +a: Fl.Atom, +env: Fl.Val, +v: Fl.Val, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), +val: {Fl.Atom.val(env, a) == Some{v} : MV()},
  h: Lv.Right(~limits, Fl.Step.next{Fl.State{Fl.Code.ret{a}, env, Con{Fl.Frame{g, vs}, fs}}}, p, x), nj: No(join.of(g, vs, fs)), w: No(N.Fn.waits(R.Cx.env(x), g))) -> T(Fl.Val.is_term(v)):
  (_, (_, (_, (+n, (+q, (+b, z)))))) = h
  side.term(b, p, x, n, q, a, env, v, g, vs, fs, val, z, nj, w)

# the same m steps after a right step
def later(~limits: Cfg.Limits, +m: Nat, +r: Fl.Step, +p: Fs.Prog, +x: R.Cx, +a: Fl.Atom, +env: Fl.Val, +v: Fl.Val, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), h: Lv.Right(~limits, r, p, x),
  +e: {Fl.State.run(m, Bls(p), r) == Fl.Step.next{Fl.State{Fl.Code.ret{a}, env, Con{Fl.Frame{g, vs}, fs}}} : Fl.Step}, +val: {Fl.Atom.val(env, a) == Some{v} : MV()}, nj: No(join.of(g, vs, fs)), w: No(N.Fn.waits(R.Cx.env(x), g))) -> T(Fl.Val.is_term(v)):
  comes(~limits, p, x, a, env, v, g, vs, fs, val, (%e : Lv.Right(~limits, _, p, x); Lw.right.run(~limits, m, r, p, x, h)), nj, w)

# What a cut asks
# ---------------

# the frame that a block with a cut pushes first waits for no list, and is not the runtime's own frame of a list
def Firsts(+E: D.Env, +p: Fs.Prog) -> Type:
  @+g: Nt.Fn -> Cf.Offers(Bls(p), g) -> No(N.Fn.waits(E, g)) & (@+vs: Fl.Val -> @+fs: Lw.Frs() -> No(join.of(g, vs, fs)))

def firsts(~limits: Cfg.Limits, +p: Fs.Prog, +E: D.Env, w: L.Whole(~limits, p, E)) -> Firsts(E, p):
  (+n, (+ds, (+hs, (ep, (ee, +ok))))) = w
  %Equal.sym(Fs.Prog, p, Bp.Book.prog(~limits, n, ds, hs), ep) : Firsts(E, _)
  %Equal.sym(D.Env, E, B.Book.env(~limits, n, ds, hs), ee) : Firsts(_, Bp.Book.prog(~limits, n, ds, hs))
  +g => o => Ow.firsts(~limits, n, ds, hs, ok, g, o)

def right.firsts(~limits: Cfg.Limits, +p: Fs.Prog, +x: R.Cx, -r: Fl.Step, h: Lv.Right(~limits, r, p, x)) -> Firsts(R.Cx.env(x), p):
  (w, _) = h
  firsts(~limits, p, R.Cx.env(x), w)

def firsts.term(~limits: Cfg.Limits, +m: Nat, +r: Fl.Step, +p: Fs.Prog, +x: R.Cx, +a: Fl.Atom, +env: Fl.Val, +v: Fl.Val, +g: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), h: Lv.Right(~limits, r, p, x),
  +e: {Fl.State.run(m, Bls(p), r) == Fl.Step.next{Fl.State{Fl.Code.ret{a}, env, Con{Fl.Frame{g, vs}, fs}}} : Fl.Step}, +val: {Fl.Atom.val(env, a) == Some{v} : MV()}, k: No(N.Fn.waits(R.Cx.env(x), g)) & (@+ws: Fl.Val -> @+gs: Lw.Frs() -> No(join.of(g, ws, gs)))) -> T(Fl.Val.is_term(v)):
  (w, j) = k
  later(~limits, m, r, p, x, a, env, v, g, vs, fs, h, e, val, j(vs)(fs), w)

# FACT: a term comes back
def term(~limits: Cfg.Limits, +n: Nat, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +c: Fl.Code, +e: Fl.Val, +vs: Fl.Val, +fs: Lw.Frs(), +m: Nat, +a2: Fl.Atom, +u: Fl.Val, +v: Fl.Val, +r: Fl.Step, +p: Fs.Prog, +x: R.Cx, +h: Lv.Right(~limits, r, p, x),
  q: Nl.Asks(True{}, Bls(p), r, Nl.Ask.back{n, g, as, c, e, vs, fs, m, a2, u, v})) -> T(Fl.Val.is_term(v)):
  (_, ((_, +q2), (of, (+q3, +val)))) = q
  firsts.term(~limits, m, Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{g, vs}, fs}}}, p, x, a2, u, v, g, vs, fs, (%q2 : Lv.Right(~limits, _, p, x); Lw.right.run(~limits, 1n+n, r, p, x, h)), q3, val, right.firsts(~limits, p, x, r, h)(g)(of))

# With the limits of the targets, so that the solver sees them
# ------------------------------------------------------------

def wasm.term(+n: Nat, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +c: Fl.Code, +e: Fl.Val, +vs: Fl.Val, +fs: Lw.Frs(), +m: Nat, +a2: Fl.Atom, +u: Fl.Val, +v: Fl.Val, +r: Fl.Step, +p: Fs.Prog, +x: R.Cx, h: Lv.Right(~Tune.limits(), r, p, x),
  q: Nl.Asks(True{}, Bls(p), r, Nl.Ask.back{n, g, as, c, e, vs, fs, m, a2, u, v})) -> T(Fl.Val.is_term(v)):
  term(~Tune.limits(), n, g, as, c, e, vs, fs, m, a2, u, v, r, p, x, h, q)

def spirv.term(+n: Nat, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +c: Fl.Code, +e: Fl.Val, +vs: Fl.Val, +fs: Lw.Frs(), +m: Nat, +a2: Fl.Atom, +u: Fl.Val, +v: Fl.Val, +r: Fl.Step, +p: Fs.Prog, +x: R.Cx, h: Lv.Right(~Tus.limits(), r, p, x),
  q: Nl.Asks(True{}, Bls(p), r, Nl.Ask.back{n, g, as, c, e, vs, fs, m, a2, u, v})) -> T(Fl.Val.is_term(v)):
  term(~Tus.limits(), n, g, as, c, e, vs, fs, m, a2, u, v, r, p, x, h, q)
