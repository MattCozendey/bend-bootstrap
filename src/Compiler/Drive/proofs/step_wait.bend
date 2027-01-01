# Drive: the runtime's own frames
# ===============================
#
# The machine puts them on the others when it evaluates a pair, or calls a function with a list
# of arguments. Each one holds one value, waits for a term and gives one, as the frame of K
# with the same code does.

import Base
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/lin.bend as Li
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_kit.bend as Vk
import ./tab_kit.bend as K
import ./tab_nat.bend as W
import ./run.bend as N
import ./run_takes.bend as Tk2

# the block f is the frame of the code c
def Waits(-E: D.Env, -f: Nt.Fn, -c: Cd.Code) -> Data:
  R.P3({D.Spec.at(E, f) == D.Rt.frame(c) : Maybe<&2, Dr.Tpl>}, {N.Fn.waits(E, f) == False{} : Bool}, {N.Fn.gives(E, f) == False{} : Bool})

def first.waits(E: D.Env, q: Bk.Quan, h: {Cd.Quan.is_dead(q) == False{} : Bool}) -> Waits(E, Fl.Rt.pair_a(q), Cd.Code.pair_a(q)):
  match E q:
    case D.Env{_, _} Bk.Quan.Q1{}:
      ({==}, ({==}, {==}))
    case D.Env{_, _} Bk.Quan.Q2{}:
      ({==}, ({==}, {==}))
    case D.Env{+bk, +ts} Bk.Quan.Q0{}:
      K.ft(Waits(D.Env{bk, ts}, Fl.Rt.pair_a(Bk.Quan.Q0{}), Cd.Code.pair_a(Bk.Quan.Q0{})), h)

def second.waits(E: D.Env, q: Bk.Quan) -> Waits(E, Fl.Rt.pair_b(q), Cd.Code.pair_b(q)):
  match E q:
    case D.Env{_, _} Bk.Quan.Q0{}:
      ({==}, ({==}, {==}))
    case D.Env{_, _} Bk.Quan.Q1{}:
      ({==}, ({==}, {==}))
    case D.Env{_, _} Bk.Quan.Q2{}:
      ({==}, ({==}, {==}))

def apply.waits(E: D.Env, t: Bool) -> Waits(E, Fl.Rt.apply(t), Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}):
  match E t:
    case D.Env{_, _} True{}:
      ({==}, ({==}, {==}))
    case D.Env{_, _} False{}:
      ({==}, ({==}, {==}))

def app.waits(E: D.Env) -> Waits(E, Fl.Rt.app(), Cd.Code.app{False{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}):
  match E:
    case D.Env{_, _}:
      ({==}, ({==}, {==}))

# What they stand for
# -------------------

def held.le(+a: Nat, +k: Nat) -> W.Le(2n+Nat.add(1n+Nat.add(a, 0n), k), 2n+Nat.add(1n+a, k)):
  W.le.add(1n+Nat.add(a, 0n), 1n+a, k, k, Li.eq.le(Nat.add(a, 0n), a, Kt.add.zero(a)), W.le.refl(k))

def when.mk(-ok: Bool, -v: Unit -> Maybe<&2, List<&2, Cd.Frame>>, -y: List<&2, Cd.Frame>, h: R.True(ok), g: {v(Unit{}) == Some{y} : Maybe<&2, List<&2, Cd.Frame>>}) -> {D.Frame.when(ok, v) == Some{y} : Maybe<&2, List<&2, Cd.Frame>>}:
  %Equal.sym(Bool, ok, True{}, h) : {D.Frame.when(_, v) == Some{y} : Maybe<&2, List<&2, Cd.Frame>>}
  g

# o: y is no empty list, so K counts a word for it too
def frame.den(+f: Nt.Fn, +c: Cd.Code, +E: D.Env, +a: Fl.Val, +y: Cd.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, s: {D.Spec.at(E, f) == D.Rt.frame(c) : Maybe<&2, Dr.Tpl>}, da: R.Is(D.Val.den(E, a), y), l: R.True(D.Vals.fit(D.Fn.gets(E, f), Cd.Val.con{y, Cd.Val.nil{}})),
  o: {W.one(y) == 1n+W.own(y) : Nat}, d: {D.Stack.den(E, fs) == Some{kf} : Maybe<&2, List<&2, Cd.Frame>>}) -> {D.Stack.den(E, Con{Fl.Frame{f, Fl.Val.con{a, Fl.Val.nil{}}}, fs}) == Some{Con{Cd.Frame{c, Cd.Val.con{y, Cd.Val.nil{}}}, kf}} : Maybe<&2, List<&2, Cd.Frame>>}:
  +ys = {Cd.Val.con{y, Cd.Val.nil{}} : Cd.Val}
  +vs = {Fl.Val.con{a, Fl.Val.nil{}} : Fl.Val}
  +kd = D.Env.defs(E)
  +b = D.Fn.gets(E, f)
  +r = {Some{Con{Cd.Frame{c, Cd.Val.con{y, Cd.Val.nil{}}}, kf}} : Maybe<&2, List<&2, Cd.Frame>>}
  %Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, f), D.Rt.frame(c), s) : {D.Frame.den(_, kd, b, vs, D.Val.den(E, vs), D.Stack.den(E, fs)) == r : Maybe<&2, List<&2, Cd.Frame>>}
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, vs), Some{ys}, Vk.con.mk(D.Val.den(E, a), Some{Cd.Val.nil{}}, y, Cd.Val.nil{}, da, {==})) : {D.Frame.den(D.Rt.frame(c), kd, b, vs, _, D.Stack.den(E, fs)) == r : Maybe<&2, List<&2, Cd.Frame>>}
  %Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, D.Stack.den(E, fs), Some{kf}, d) : {D.Frame.den(D.Rt.frame(c), kd, b, vs, Some{ys}, _) == r : Maybe<&2, List<&2, Cd.Frame>>}
  when.mk(Bool.and(D.Vals.fit(b, ys), D.Tab.fits(True{}, Dr.Tab.args(2n), Fl.Val.con{Fl.Val.nil{}, vs})),
    u => D.Holds.frames(D.Frame.den.body(Dr.Body.frs{[Dr.Fr{c, [Dr.Sym.nam{1n}], Dr.Mark.one{}}]}, kd, D.Tab.eval(kd, Dr.Tab.args(2n), Con{None{}, D.Rho.of(ys)}), kf), ys, kf), Con{Cd.Frame{c, ys}, kf},
    K.and.i(D.Vals.fit(b, ys), True{}, l, {==}),
    when.mk(Nat.is_le(2n+Nat.add(1n+Nat.add(W.own(y), 0n), Sp.Frames.words(kf)), 2n+Nat.add(W.one(y), Sp.Frames.words(kf))), u => Some{Con{Cd.Frame{c, ys}, kf}}, Con{Cd.Frame{c, ys}, kf},
      (%Equal.sym(Nat, W.one(y), 1n+W.own(y), o) : W.Le(2n+Nat.add(1n+Nat.add(W.own(y), 0n), Sp.Frames.words(kf)), 2n+Nat.add(_, Sp.Frames.words(kf))); held.le(W.own(y), Sp.Frames.words(kf))), {==}))

# the frame f with the value a, on the frames fs
def frame.below(+f: Nt.Fn, +c: Cd.Code, +E: D.Env, +a: Fl.Val, +y: Cd.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, h: Waits(E, f, c), da: R.Is(D.Val.den(E, a), y), l: R.True(D.Vals.fit(D.Fn.gets(E, f), Cd.Val.con{y, Cd.Val.nil{}})),
  o: {W.one(y) == 1n+W.own(y) : Nat}, n: {Dr.List.waits(c, 1n) == False{} : Bool}, b: N.Below(E, False{}, fs, kf)) -> N.Below(E, False{}, Con{Fl.Frame{f, Fl.Val.con{a, Fl.Val.nil{}}}, fs}, Con{Cd.Frame{c, Cd.Val.con{y, Cd.Val.nil{}}}, kf}):
  (s, (w, g)) = h
  (d, t) = b
  +k = {frame.den(f, c, E, a, y, fs, kf, s, da, l, o, d) : {D.Stack.den(E, Con{Fl.Frame{f, Fl.Val.con{a, Fl.Val.nil{}}}, fs}) == Some{Con{Cd.Frame{c, Cd.Val.con{y, Cd.Val.nil{}}}, kf}} : Maybe<&2, List<&2, Cd.Frame>>}}
  (k, Tk2.con(E, f, Fl.Val.con{a, Fl.Val.nil{}}, fs, Con{Cd.Frame{c, Cd.Val.con{y, Cd.Val.nil{}}}, kf}, False{}, w, k, n, (%Equal.sym(Bool, N.Fn.gives(E, f), False{}, g) : R.True(N.Stack.takes(E, fs, _)); t)))
