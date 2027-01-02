# Drive: the runtime's own frames
# ===============================
#
# The machine puts them on the others when it evaluates a pair, or calls a function with a list
# of arguments. Each one holds one value, waits for a term and gives one, as the frame of K
# with the same code does.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_kit.bend as Vk
import ./tab_nat.bend as W
import ./run.bend as N
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/lin.bend as L
import ../../../Shared/shared.bend as Sd
import ./code_sym.bend as Scode_s

# the block f is the frame of the code c
def Waits(-E: D.Env, -f: Nt.Fn, -c: Cd.Code) -> Data:
  K1.P3({D.Spec.at(E, f) == D.Rt.frame(c) : Maybe<&2, Dr.Tpl>}, K1.No(N.Fn.waits(E, f)), K1.No(N.Fn.gives(E, f)))

def first.waits(E: D.Env, q: Bk.Quan, h: K1.No(Cd.Quan.is_dead(q))) -> Waits(E, Fl.Rt.pair_a(q), Cd.Code.pair_a(q)):
  match E q:
    case D.Env{_, _} Bk.Quan.Q1{}:
      ({==}, ({==}, {==}))
    case D.Env{_, _} Bk.Quan.Q2{}:
      ({==}, ({==}, {==}))
    case D.Env{_, _} Bk.Quan.Q0{}:
      K1.ft(Waits(E, Fl.Rt.pair_a(q), Cd.Code.pair_a(q)), h)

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

def when.mk(-ok: Bool, -v: Unit -> Maybe<&2, List<&2, Cd.Frame>>, -y: List<&2, Cd.Frame>, h: K1.Yes(ok), g: {v(Unit{}) == Some{y} : Maybe<&2, List<&2, Cd.Frame>>}) -> {D.Frame.when(ok, v) == Some{y} : Maybe<&2, List<&2, Cd.Frame>>}:
  %Equal.sym(Bool, ok, True{}, h) : {D.Frame.when(_, v) == Some{y} : Maybe<&2, List<&2, Cd.Frame>>}
  g

# the frame f with the value a, on the frames fs
def frame.below(+f: Nt.Fn, +c: Cd.Code, +E: D.Env, +a: Fl.Val, +y: Cd.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, h: Waits(E, f, c), da: R.Is(D.Val.den(E, a), y), l: K1.Yes(D.Vals.fit(D.Fn.gets(E, f), Cd.Val.con{y, Cd.Val.nil{}})),
  o: {W.one(y) == 1n+W.own(y) : Nat}, b: N.Below(E, False{}, fs, kf)) -> N.Below(E, False{}, Con{Fl.Frame{f, Fl.Val.con{a, Fl.Val.nil{}}}, fs}, Con{Cd.Frame{c, Cd.Val.con{y, Cd.Val.nil{}}}, kf}):
  (s, (w, g)) = h
  (d, t) = b
  -t1 = Nat.add(1n+Nat.add(W.own(y), 0n), Sp.Frames.words(kf))
  ((+ys = {Cd.Val.con{y, Cd.Val.nil{}} : Cd.Val}; +vs = {Fl.Val.con{a, Fl.Val.nil{}} : Fl.Val}; +kd = D.Env.defs(E); +b2 = D.Fn.gets(E, f); +r = {Some{Con{Cd.Frame{c, Cd.Val.con{y, Cd.Val.nil{}}}, kf}} : Maybe<&2, List<&2, Cd.Frame>>}; %Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, f), D.Rt.frame(c), s) : {D.Frame.den(_, kd, b2, vs, D.Val.den(E, vs), D.Stack.den(E, fs)) == r : Maybe<&2, List<&2, Cd.Frame>>}; %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, vs), Some{ys}, Scode_s.con.mk(D.Val.den(E, a), Some{Cd.Val.nil{}}, y, Cd.Val.nil{}, da, {==})) : {D.Frame.den(D.Rt.frame(c), kd, b2, vs, _, D.Stack.den(E, fs)) == r : Maybe<&2, List<&2, Cd.Frame>>}; %Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, D.Stack.den(E, fs), Some{kf}, d) : {D.Frame.den(D.Rt.frame(c), kd, b2, vs, Some{ys}, _) == r : Maybe<&2, List<&2, Cd.Frame>>}; when.mk(Bool.and(D.Vals.fit(b2, ys), D.Tab.fits(True{}, Dr.Tab.args(2n), Fl.Val.con{Fl.Val.nil{}, vs})), u => D.Holds.frames(D.Frame.den.body(Dr.Body.frs{[Dr.Fr{c, [Dr.Sym.nam{1n}], Dr.Mark.one{}}]}, kd, D.Tab.eval(kd, Dr.Tab.args(2n), Con{None{}, D.Rho.of(ys)}), kf), ys, kf), Con{Cd.Frame{c, ys}, kf}, K1.and.i(D.Vals.fit(b2, ys), True{}, l, {==}), when.mk(Nat.is_le(2n+t1, 2n+Nat.add(W.one(y), Sp.Frames.words(kf))), u => Some{Con{Cd.Frame{c, ys}, kf}}, Con{Cd.Frame{c, ys}, kf}, (%Equal.sym(Nat, W.one(y), 1n+W.own(y), o) : W.Le(2n+t1, 2n+Nat.add(_, Sp.Frames.words(kf))); L.le.sum(1n+Nat.add(W.own(y), 0n), 1n+W.own(y), Sp.Frames.words(kf), Sp.Frames.words(kf), L.eq.le(Nat.add(W.own(y), 0n), W.own(y), K1.add.zero(W.own(y))), K1.le.refl(Sp.Frames.words(kf)))), {==}))),
    (%Equal.sym(Bool, N.Fn.waits(E, f), False{}, w) : K1.Yes(Bool.and(Sd.Bool.is_eq(_, False{}), N.Stack.takes(E, fs, N.Fn.gives(E, f)))); (%Equal.sym(Bool, N.Fn.gives(E, f), False{}, g) : K1.Yes(N.Stack.takes(E, fs, _)); t)))
