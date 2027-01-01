# Drive, codes: the step of an instruction
# ========================================
#
# K is not wrong after its next step, so each atom of the instruction has a value, and
# the symbol of the atom stands for it.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./act_spec.bend as A
import ./waits.bend as Wa
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_st.bend as St

# What is known of the run
# ------------------------

def fine.next(-x: R.Cx, -n: Nat, h: A.Sane(x, n)) -> R.Fine(x, 1n+n):
  (_, p) = h
  (q, _) = p
  q

def takes.at(-x: R.Cx, -n: Nat, -s: Cd.State, k: {R.Cx.at(x, n) == Cd.Step.next{s} : Cd.Step}, h: A.Sane(x, n)) -> R.True(Ks.State.is_fine(R.Cx.defs(x), s)):
  (_, p) = h
  (_, q) = p
  Wa.fst(R.True(Ks.State.is_fine(R.Cx.defs(x), s)), R.True(Wa.State.takes(s)), (%k : A.Takes(_, R.Cx.defs(x)); q : A.Takes(Cd.Step.next{s}, R.Cx.defs(x))))

# what the frame of s waits for
def waits.at(-x: R.Cx, -n: Nat, -s: Cd.State, k: {R.Cx.at(x, n) == Cd.Step.next{s} : Cd.Step}, h: A.Sane(x, n)) -> R.True(Wa.State.takes(s)):
  (_, p) = h
  (_, q) = p
  Wa.snd(R.True(Ks.State.is_fine(R.Cx.defs(x), s)), R.True(Wa.State.takes(s)), (%k : A.Takes(_, R.Cx.defs(x)); q : A.Takes(Cd.Step.next{s}, R.Cx.defs(x))))

def not.wrong(-G: Type, -s: Cd.Step, e: {s == Cd.Step.wrong{} : Cd.Step}, w: {R.Step.is_wrong(s) == False{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, R.Step.is_wrong(s), False{}, Equal.sym(Bool, R.Step.is_wrong(s), True{}, Equal.cong(Cd.Step, Bool, z => R.Step.is_wrong(z), s, Cd.Step.wrong{}, e)), w))

def with.use(m: Maybe<&2, Cd.Val>, -F: Cd.Val -> Cd.Step, -s: Cd.Step, -G: Type, e: {s == Cd.Step.with(m, F) : Cd.Step}, w: {R.Step.is_wrong(s) == False{} : Bool},
  f: @+v: Cd.Val -> @+a: R.Is(m, v) -> @+k: {s == F(v) : Cd.Step} -> G) -> G:
  match m:
    case Some{+v}:
      f(v, {==}, e)
    case None{}:
      not.wrong(G, s, e, w)

def with2.use(m: Maybe<&2, Cd.Val>, l: Maybe<&2, Cd.Val>, -F: Cd.Val -> Cd.Val -> Cd.Step, -s: Cd.Step, -G: Type, e: {s == Cd.Step.with2(m, l, F) : Cd.Step}, w: {R.Step.is_wrong(s) == False{} : Bool},
  f: @+u: Cd.Val -> @+v: Cd.Val -> @+a: R.Is(m, u) -> @+b: R.Is(l, v) -> @+k: {s == F(u, v) : Cd.Step} -> G) -> G:
  match m l:
    case Some{+u} Some{+v}:
      f(u, v, {==}, {==}, e)
    case Some{_} None{}:
      not.wrong(G, s, e, w)
    case None{} _:
      not.wrong(G, s, e, w)

# The state at hand
# -----------------

# the state of the optimizer, with the code c
def at(c: Cd.Code, +e: List<&2, Dr.Sym>, fs: List<&2, Dr.Fr>, t: Dr.Tab, o: Dr.Mode) -> Dr.St:
  Dr.St{Dr.Run.code{c, e}, fs, t, o}

# K is at the code c, and what it does next
def step.use(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, -G: Type, h: R.StOk(at(c, e, fs, t, o), x, env, r, n),
  f: @+xs: Cd.Val -> @+gs: List<&2, Cd.Frame> -> @+a: St.Below(fs, x, r, gs) -> @+b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs) -> @+k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c, xs, gs}} : Cd.Step} ->
    @+k: {R.Cx.at(x, 1n+n) == Cd.State.step(R.Cx.defs(x), Cd.State{c, xs, gs}) : Cd.Step} -> G) -> G:
  St.ok.use(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, G, h,
    _ => p => _ => _ => _ => _ => St.here.use(c, e, fs, t, o, x, r, n, G, p, xs => gs => a => b => k0 => f(xs, gs, a, b, k0, Ru.at.next(x, n, Cd.State{c, xs, gs}, k0))))

# an instruction with one atom a, which does F
def one.use(+c: Cd.Code, +a: Cd.Atom, -F: Cd.Val -> List<&2, Cd.Frame> -> Cd.Val -> Cd.Step, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, -G: Type,
  h: R.StOk(at(c, e, fs, t, o), x, env, r, n), w: R.Fine(x, 1n+n), eq: @-xs: Cd.Val -> @-gs: List<&2, Cd.Frame> -> {Cd.State.step(R.Cx.defs(x), Cd.State{c, xs, gs}) == Cd.Step.with(Cd.Atom.val(R.Cx.defs(x), xs, a), F(xs, gs)) : Cd.Step},
  f: @+xs: Cd.Val -> @+gs: List<&2, Cd.Frame> -> @+v: Cd.Val -> @+p: St.Below(fs, x, r, gs) -> @+b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs) -> @+k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c, xs, gs}} : Cd.Step} ->
    @+d: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a), v) -> @+s: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), v) -> @+k: {R.Cx.at(x, 1n+n) == F(xs, gs, v) : Cd.Step} -> G) -> G:
  step.use(c, e, fs, t, o, x, env, r, n, G, h,
    xs => gs => p => b => k0 => k => with.use(Cd.Atom.val(R.Cx.defs(x), xs, a), F(xs, gs), R.Cx.at(x, 1n+n), G,
      Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.State.step(R.Cx.defs(x), Cd.State{c, xs, gs}), Cd.Step.with(Cd.Atom.val(R.Cx.defs(x), xs, a), F(xs, gs)), k, eq(xs, gs)), w,
      v => d => k2 => f(xs, gs, v, p, b, k0, d, Sy.atom.sym(a, e, R.Cx.defs(x), r, xs, v, b, d), k2)))

# an instruction with the atoms a1 and a2
def two.use(+c: Cd.Code, +a1: Cd.Atom, +a2: Cd.Atom, -F: Cd.Val -> List<&2, Cd.Frame> -> Cd.Val -> Cd.Val -> Cd.Step, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, -G: Type,
  h: R.StOk(at(c, e, fs, t, o), x, env, r, n), w: R.Fine(x, 1n+n),
  eq: @-xs: Cd.Val -> @-gs: List<&2, Cd.Frame> -> {Cd.State.step(R.Cx.defs(x), Cd.State{c, xs, gs}) == Cd.Step.with2(Cd.Atom.val(R.Cx.defs(x), xs, a1), Cd.Atom.val(R.Cx.defs(x), xs, a2), F(xs, gs)) : Cd.Step},
  f: @+xs: Cd.Val -> @+gs: List<&2, Cd.Frame> -> @+u: Cd.Val -> @+v: Cd.Val -> @+p: St.Below(fs, x, r, gs) -> @+b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs) ->
    @+k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c, xs, gs}} : Cd.Step} -> @+d1: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a1), u) -> @+d2: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a2), v) ->
    @+s1: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a1)), u) -> @+s2: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a2)), v) -> @+k: {R.Cx.at(x, 1n+n) == F(xs, gs, u, v) : Cd.Step} -> G) -> G:
  step.use(c, e, fs, t, o, x, env, r, n, G, h,
    xs => gs => p => b => k0 => k => with2.use(Cd.Atom.val(R.Cx.defs(x), xs, a1), Cd.Atom.val(R.Cx.defs(x), xs, a2), F(xs, gs), R.Cx.at(x, 1n+n), G,
      Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.State.step(R.Cx.defs(x), Cd.State{c, xs, gs}), Cd.Step.with2(Cd.Atom.val(R.Cx.defs(x), xs, a1), Cd.Atom.val(R.Cx.defs(x), xs, a2), F(xs, gs)), k, eq(xs, gs)), w,
      u => v => d1 => d2 => k2 => f(xs, gs, u, v, p, b, k0, d1, d2, Sy.atom.sym(a1, e, R.Cx.defs(x), r, xs, u, b, d1), Sy.atom.sym(a2, e, R.Cx.defs(x), r, xs, v, b, d2), k2)))

# an instruction with the list as of atoms
def many.use(+c: Cd.Code, +as: List<&2, Cd.Atom>, -F: Cd.Val -> List<&2, Cd.Frame> -> Cd.Val -> Cd.Step, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, -G: Type,
  h: R.StOk(at(c, e, fs, t, o), x, env, r, n), w: R.Fine(x, 1n+n),
  eq: @-xs: Cd.Val -> @-gs: List<&2, Cd.Frame> -> {Cd.State.step(R.Cx.defs(x), Cd.State{c, xs, gs}) == Cd.Step.with(Cd.Atom.vals(R.Cx.defs(x), xs, as), F(xs, gs)) : Cd.Step},
  f: @+xs: Cd.Val -> @+gs: List<&2, Cd.Frame> -> @+vs: Cd.Val -> @+p: St.Below(fs, x, r, gs) -> @+b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs) -> @+k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c, xs, gs}} : Cd.Step} ->
    @+d: R.Is(Cd.Atom.vals(R.Cx.defs(x), xs, as), vs) -> @+s: R.Is(D.Syms.den(R.Cx.defs(x), r, Dr.Atom.syms(e, as)), vs) -> @+k: {R.Cx.at(x, 1n+n) == F(xs, gs, vs) : Cd.Step} -> G) -> G:
  step.use(c, e, fs, t, o, x, env, r, n, G, h,
    xs => gs => p => b => k0 => k => with.use(Cd.Atom.vals(R.Cx.defs(x), xs, as), F(xs, gs), R.Cx.at(x, 1n+n), G,
      Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.State.step(R.Cx.defs(x), Cd.State{c, xs, gs}), Cd.Step.with(Cd.Atom.vals(R.Cx.defs(x), xs, as), F(xs, gs)), k, eq(xs, gs)), w,
      vs => d => k2 => f(xs, gs, vs, p, b, k0, d, Sy.atom.syms(as, e, R.Cx.defs(x), r, xs, vs, b, d), k2)))
