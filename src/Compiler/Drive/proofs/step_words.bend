# Drive: what a program holds where a block ends
# ==============================================
#
# The last instruction hands values on, and the frames stay. Each value of Flow has at most
# the words of its value of K (val_spec.bend: val.words), and K held these.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_spec.bend as V
import ./tab_kit.bend as K
import ./tab_nat.bend as W
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_spec.bend as S
import ./tab_names.bend as N2
import ./tab_call.bend as Ca
import ./step_place.bend as Pl
# the laws of other packages that the proofs use are filled in these files
import ./val_words.bend as Vw

# Words
# -----

# at an atom that stands for u
def atom.words(m: Maybe<&2, Fl.Val>, +E: D.Env, +u: Cd.Val, d: R.Is(D.Vals.den(m, E), u)) -> W.Le(Fs.Maybe.words(m, False{}), Sp.Val.words(u, False{})):
  match m:
    case Some{+v}:
      V.val.words(E, v, u, d)
    case None{}:
      W.le.zero(Sp.Val.words(u, False{}))

def below.den(-E: D.Env, -g: Bool, -fs: List<&2, Fl.Frame>, -kf: List<&2, Cd.Frame>, h: N.Below(E, g, fs, kf)) -> {D.Stack.den(E, fs) == Some{kf} : Maybe<&2, List<&2, Cd.Frame>>}:
  (d, _) = h
  d

# those of the frames fs, which are kf
def stack.words(+E: D.Env, -g: Bool, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, h: N.Below(E, g, fs, kf)) -> W.Le(Fs.Frames.words(fs), Sp.Frames.words(kf)):
  V.stack.words(E, fs, kf, below.den(E, g, fs, kf, h))

# one value and the frames
def hands.words(+E: D.Env, +a: Nat, -g: Bool, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +kf: List<&2, Cd.Frame>, l: W.Le(a, Sp.Val.words(u, False{})), h: N.Below(E, g, fs, kf)) -> W.Le(Nat.add(a, Fs.Frames.words(fs)), R.Hands(u, kf)):
  W.le.add(a, Sp.Val.words(u, False{}), Fs.Frames.words(fs), Sp.Frames.words(kf), l, stack.words(E, g, fs, kf, h))

# K held w words where it hands on the same
def gets.ever(-x: R.Cx, -n: Nat, -p: Cd.Step, +c: Nat, +w: Nat, +v: Nat, k: W.Le(c, 8n), l: W.Le(v, w), h: N.Gets(x, n, p, c, w)) -> R.Ever(x, v):
  (+m, (_, (_, g))) = h
  Rk.held.ever(x, m, c, v, k, Rk.held.le(x, m, c, v, w, l, g))

# Ends
# ----

# two values
def both.ever(+x: R.Cx, +a: Nat, +b: Nat, -g: Bool, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, -n: Nat, -p: Cd.Step, l: W.Le(a, Sp.Val.words(u, False{})), k: W.Le(b, Sp.Val.words(v, False{})), h: N.Below(R.Cx.env(x), g, fs, kf),
  r: N.Gets(x, n, p, 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)))) -> R.Ever(x, Nat.add(Nat.add(a, b), Fs.Frames.words(fs))):
  gets.ever(x, n, p, 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), Nat.add(Nat.add(a, b), Fs.Frames.words(fs)), {==},
    W.le.from(Nat.add(Nat.add(a, b), Fs.Frames.words(fs)), Nat.add(a, Nat.add(b, Fs.Frames.words(fs))), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), W.add.assoc(a, b, Fs.Frames.words(fs)),
      W.le.add(a, Sp.Val.words(u, False{}), Nat.add(b, Fs.Frames.words(fs)), R.Hands(v, kf), l, hands.words(R.Cx.env(x), b, g, fs, v, kf, k, h))), r)

def rets.ever(+x: R.Cx, -n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, h: N.Rets(x, n, v, fs)) -> R.Ever(x, Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(fs))):
  (+u, (+kf, (+g, (d, (_, (b, r)))))) = h
  gets.ever(x, n, Cd.Step.ret(u, kf), 4n, R.Hands(u, kf), Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(fs)), {==},
    hands.words(R.Cx.env(x), Fs.Val.words(v, False{}), g, fs, u, kf, V.val.words(R.Cx.env(x), v, u, d), b), r)

# K held w words before a jump, or before a frame that goes on
def place.ever(+x: R.Cx, +m: Nat, +w: Nat, +v: Nat, l: W.Le(v, 3n+w), h: R.Held(x, m, 5n, w)) -> R.Ever(x, v):
  (first, (+u, (a, b))) = h
  (m, (first, (u, (a, W.le.trans(v, 3n+w, Nat.add(8n, u), l, b)))))

# The values of a frame
# ---------------------
#
# K counts no word for an empty list. No block gets one (den.bend: Fit).

def is_empty(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.nil{}:
      True{}
    case _:
      False{}

# no value of the list ys is an empty list
def are_some(ys: Cd.Val) -> Bool:
  match ys:
    case Cd.Val.nil{}:
      True{}
    case Cd.Val.con{a, b}:
      Bool.and(Bool.not(is_empty(a)), are_some(b))
    case _:
      False{}

def term.some(v: Cd.Val, h: R.True(Ks.Val.is_term(v))) -> R.True(Bool.not(is_empty(v))):
  match v:
    case Cd.Val.nil{}:
      h
    case Cd.Val.con{_, _}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}

def long.some(-n: Nat, v: Cd.Val, h: R.True(D.Val.is_long(1n+n, v))) -> R.True(Bool.not(is_empty(v))):
  match v:
    case Cd.Val.nil{}:
      h
    case Cd.Val.con{_, _}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}

def fits.some(n: Nat, +v: Cd.Val, h: R.True(D.Val.fits(n, v))) -> R.True(Bool.not(is_empty(v))):
  match n:
    case 0n:
      term.some(v, h)
    case 1n+p:
      long.some(p, v, h)

def of.some(ns: List<&2, Nat>, ys: Cd.Val, +h: R.True(D.Vals.fit.of(ns, ys))) -> R.True(are_some(ys)):
  match ns ys:
    case Nil{} Cd.Val.nil{}:
      {==}
    case Con{+n, +rest} Cd.Val.con{+a, +b}:
      K.and.i(Bool.not(is_empty(a)), are_some(b), fits.some(n, a, K.and.l(D.Val.fits(n, a), D.Vals.fit.of(rest, b), h)), of.some(rest, b, K.and.r(D.Val.fits(n, a), D.Vals.fit.of(rest, b), h)))
    case Nil{} Cd.Val.con{+a, +b}:
      K.ff(R.True(are_some(Cd.Val.con{a, b})), h)
    case Con{_, _} Cd.Val.nil{}:
      {==}
    case Nil{} Cd.Val.lab{_}:
      h
    case Con{_, _} Cd.Val.lab{_}:
      h
    case Nil{} Cd.Val.rfl{}:
      h
    case Con{_, _} Cd.Val.rfl{}:
      h
    case Nil{} Cd.Val.opq{}:
      h
    case Con{_, _} Cd.Val.opq{}:
      h
    case Nil{} Cd.Val.tup{_, _, _}:
      h
    case Con{_, _} Cd.Val.tup{_, _, _}:
      h
    case Nil{} Cd.Val.fun{_, _, _}:
      h
    case Con{_, _} Cd.Val.fun{_, _, _}:
      h
    case Nil{} Cd.Val.pap{_, _, _}:
      h
    case Con{_, _} Cd.Val.pap{_, _, _}:
      h
    case Nil{} Cd.Val.exp{_, _}:
      h
    case Con{_, _} Cd.Val.exp{_, _}:
      h

def terms.some(ys: Cd.Val, +h: R.True(Ks.Val.are_terms(ys))) -> R.True(are_some(ys)):
  match ys:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{+a, +b}:
      K.and.i(Bool.not(is_empty(a)), are_some(b), term.some(a, K.and.l(Ks.Val.is_term(a), Ks.Val.are_terms(b), h)), terms.some(b, K.and.r(Ks.Val.is_term(a), Ks.Val.are_terms(b), h)))
    case Cd.Val.lab{_}:
      h
    case Cd.Val.rfl{}:
      h
    case Cd.Val.opq{}:
      h
    case Cd.Val.tup{_, _, _}:
      h
    case Cd.Val.fun{_, _, _}:
      h
    case Cd.Val.pap{_, _, _}:
      h
    case Cd.Val.exp{_, _}:
      h

def fit.some(l: D.Fit, +ys: Cd.Val, h: R.True(D.Vals.fit(l, ys))) -> R.True(are_some(ys)):
  match l:
    case D.Fit.terms{}:
      terms.some(ys, h)
    case D.Fit.of{_, ns}:
      of.some(ns, ys, h)

# K counts one word for such a value too
def one.some(v: Cd.Val, h: R.True(Bool.not(is_empty(v)))) -> {W.one(v) == 1n+W.own(v) : Nat}:
  match v:
    case Cd.Val.nil{}:
      K.ff({W.one(Cd.Val.nil{}) == 1n+W.own(Cd.Val.nil{}) : Nat}, h)
    case Cd.Val.con{+a, +b}:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(W.own(Cd.Val.con{a, b}), 0n), W.own(Cd.Val.con{a, b}), W.add.zero(W.own(Cd.Val.con{a, b})))
    case Cd.Val.lab{+i}:
      W.one.term(Cd.Val.lab{i}, {==})
    case Cd.Val.rfl{}:
      W.one.term(Cd.Val.rfl{}, {==})
    case Cd.Val.opq{}:
      W.one.term(Cd.Val.opq{}, {==})
    case Cd.Val.tup{+i, +j, +k}:
      W.one.term(Cd.Val.tup{i, j, k}, {==})
    case Cd.Val.fun{+i, +j, +k}:
      W.one.term(Cd.Val.fun{i, j, k}, {==})
    case Cd.Val.pap{+i, +j, +k}:
      W.one.term(Cd.Val.pap{i, j, k}, {==})
    case Cd.Val.exp{+i, +j}:
      W.one.term(Cd.Val.exp{i, j}, {==})

def cost.some(+y: Cd.Val, +zs: Cd.Val, h: R.True(Bool.not(is_empty(y)))) -> {W.cost(Cd.Val.con{y, zs}) == 1n+Nat.add(W.own(y), W.cost(zs)) : Nat}:
  Equal.trans(Nat, W.cost(Cd.Val.con{y, zs}), Nat.add(W.one(y), W.cost(zs)), 1n+Nat.add(W.own(y), W.cost(zs)), W.entry.add(y, W.own(y), W.cost(zs)),
    Equal.cong(Nat, Nat, n => Nat.add(n, W.cost(zs)), W.one(y), 1n+W.own(y), one.some(y, h)))

def some.words(vs: Fl.Val, +E: D.Env, +ys: Cd.Val, +d: R.Is(D.Val.den(E, vs), ys), +t: R.True(are_some(ys))) -> W.Le(Nat.add(Fl.Val.length(vs), Fs.Val.words(vs, True{})), W.cost(ys)):
  match vs:
    case Fl.Val.con{+a, +b}:
      {N2.cons.use(D.Val.den(E, a), D.Val.den(E, b), z => R.True(are_some(z)) -> W.Le(1n+Nat.add(Fl.Val.length(b), Nat.add(Fs.Val.words(a, False{}), Fs.Val.words(b, True{}))), W.cost(z)), ys, d,
        y => zs => i => j => +k => W.le.to(1n+Nat.add(Fl.Val.length(b), Nat.add(Fs.Val.words(a, False{}), Fs.Val.words(b, True{}))), 1n+Nat.add(W.own(y), W.cost(zs)), W.cost(Cd.Val.con{y, zs}),
          W.le.from(Nat.add(Fl.Val.length(b), Nat.add(Fs.Val.words(a, False{}), Fs.Val.words(b, True{}))), Nat.add(Fs.Val.words(a, False{}), Nat.add(Fl.Val.length(b), Fs.Val.words(b, True{}))), Nat.add(W.own(y), W.cost(zs)),
            W.add.swap(Fl.Val.length(b), Fs.Val.words(a, False{}), Fs.Val.words(b, True{})),
            W.le.add(Fs.Val.words(a, False{}), W.own(y), Nat.add(Fl.Val.length(b), Fs.Val.words(b, True{})), W.cost(zs), V.val.words(E, a, y, i), some.words(b, E, zs, j, K.and.r(Bool.not(is_empty(y)), are_some(zs), k)))),
          Equal.sym(Nat, W.cost(Cd.Val.con{y, zs}), 1n+Nat.add(W.own(y), W.cost(zs)), cost.some(y, zs, K.and.l(Bool.not(is_empty(y)), are_some(zs), k)))))
        : R.True(are_some(ys)) -> W.Le(1n+Nat.add(Fl.Val.length(b), Nat.add(Fs.Val.words(a, False{}), Fs.Val.words(b, True{}))), W.cost(ys))}(t)
    case Fl.Val.lab{+k}:
      V.vals.words(E, Fl.Val.lab{k}, ys, d)
    case Fl.Val.rfl{}:
      V.vals.words(E, Fl.Val.rfl{}, ys, d)
    case Fl.Val.opq{}:
      V.vals.words(E, Fl.Val.opq{}, ys, d)
    case Fl.Val.tup{+q, +a, +b}:
      V.vals.words(E, Fl.Val.tup{q, a, b}, ys, d)
    case Fl.Val.ctor{+k, +us}:
      V.vals.words(E, Fl.Val.ctor{k, us}, ys, d)
    case Fl.Val.nat{+n}:
      V.vals.words(E, Fl.Val.nat{n}, ys, d)
    case Fl.Val.u32{+z}:
      V.vals.words(E, Fl.Val.u32{z}, ys, d)
    case Fl.Val.word{+n, +w}:
      V.vals.words(E, Fl.Val.word{n, w}, ys, d)
    case Fl.Val.odd{+k}:
      V.vals.words(E, Fl.Val.odd{k}, ys, d)
    case Fl.Val.fun{+f, +us}:
      V.vals.words(E, Fl.Val.fun{f, us}, ys, d)
    case Fl.Val.exp{+f, +us}:
      V.vals.words(E, Fl.Val.exp{f, us}, ys, d)
    case Fl.Val.nil{}:
      V.vals.words(E, Fl.Val.nil{}, ys, d)

# the frame g with the values vs, and the value v that it gets: a, b and c are the words of v,
# of vs and of the older frames
def frame.sum(+a: Nat, +n: Nat, +b: Nat, +c: Nat, +y: Nat, +z: Nat, +k: Nat, l: W.Le(a, y), i: W.Le(Nat.add(n, b), z), j: W.Le(c, k)) -> W.Le(Nat.add(a, 2n+Nat.add(Nat.add(n, b), c)), 3n+Nat.add(1n+Nat.add(y, z), k)):
  W.le.from(Nat.add(a, 2n+Nat.add(Nat.add(n, b), c)), 2n+Nat.add(a, Nat.add(Nat.add(n, b), c)), 4n+Nat.add(Nat.add(y, z), k), Equal.sym(Nat, 2n+Nat.add(a, Nat.add(Nat.add(n, b), c)), Nat.add(a, 2n+Nat.add(Nat.add(n, b), c)), Ca.two.in(a, Nat.add(Nat.add(n, b), c))),
    W.le.trans(Nat.add(a, Nat.add(Nat.add(n, b), c)), Nat.add(Nat.add(y, z), k), 2n+Nat.add(Nat.add(y, z), k),
      W.le.to(Nat.add(a, Nat.add(Nat.add(n, b), c)), Nat.add(y, Nat.add(z, k)), Nat.add(Nat.add(y, z), k), W.le.add(a, y, Nat.add(Nat.add(n, b), c), Nat.add(z, k), l, W.le.add(Nat.add(n, b), z, c, k, i, j)),
        Equal.sym(Nat, Nat.add(Nat.add(y, z), k), Nat.add(y, Nat.add(z, k)), W.add.assoc(y, z, k))),
      W.le.more(2n, Nat.add(Nat.add(y, z), k))))

def frame.words(+E: D.Env, -g: Nt.Fn, +v: Fl.Val, +vs: Fl.Val, +rest: List<&2, Fl.Frame>, +ys: Cd.Val, +kf: List<&2, Cd.Frame>, d: R.Is(D.Val.den(E, Fl.Val.con{v, vs}), ys), t: R.True(are_some(ys)), j: W.Le(Fs.Frames.words(rest), Sp.Frames.words(kf))) ->
  W.Le(Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(Con{Fl.Frame{g, vs}, rest})), 3n+R.Gives(ys, kf)):
  {N2.cons.use(D.Val.den(E, v), D.Val.den(E, vs), z => R.True(are_some(z)) -> W.Le(Fs.Frames.words(rest), Sp.Frames.words(kf)) -> W.Le(Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(Con{Fl.Frame{g, vs}, rest})), 3n+R.Gives(z, kf)), ys, d,
    y => zs => a => b => +k => i => (%Equal.sym(Nat, W.cost(Cd.Val.con{y, zs}), 1n+Nat.add(W.own(y), W.cost(zs)), cost.some(y, zs, K.and.l(Bool.not(is_empty(y)), are_some(zs), k))) :
        W.Le(Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(Con{Fl.Frame{g, vs}, rest})), 3n+Nat.add(_, Sp.Frames.words(kf)));
      frame.sum(Fs.Val.words(v, False{}), Fl.Val.length(vs), Fs.Val.words(vs, True{}), Fs.Frames.words(rest), W.own(y), W.cost(zs), Sp.Frames.words(kf), V.val.words(E, v, y, a), some.words(vs, E, zs, b, K.and.r(Bool.not(is_empty(y)), are_some(zs), k)), i)))
    : R.True(are_some(ys)) -> W.Le(Fs.Frames.words(rest), Sp.Frames.words(kf)) -> W.Le(Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(Con{Fl.Frame{g, vs}, rest})), 3n+R.Gives(ys, kf))}(t, j)

# the block of the first frame starts
def frame.ever(+x: R.Cx, +g: Nt.Fn, -n: Nat, -q: Nat, +v: Fl.Val, +vs: Fl.Val, +rest: List<&2, Fl.Frame>, h: N.Enters(g, Fl.Way.frame{}, x, n, q, Fl.Val.con{v, vs}, rest)) ->
  R.Ever(x, Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(Con{Fl.Frame{g, vs}, rest}))):
  (+t, (+m, (+kf, (_, (_, (_, (b, ((p, (_, (+ys, (d0, a)))), _)))))))) = h
  +d = {d0 : R.Is(D.Val.den(R.Cx.env(x), Fl.Val.con{v, vs}), ys)}
  +l = D.Fit.start(D.Fn.gets(R.Cx.env(x), g), R.Tpl.way(t))
  place.ever(x, m, R.Gives(ys, kf), Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(Con{Fl.Frame{g, vs}, rest})),
    frame.words(R.Cx.env(x), g, v, vs, rest, ys, kf, d,
      fit.some(l, ys, K.fst(R.True(D.Vals.fit(l, ys)), {Fl.Val.length(Fl.Val.con{v, vs}) == Dr.Tpl.count(t) : Nat}, Pl.fits(t, D.Fn.gets(R.Cx.env(x), g), R.Cx.env(x), Fl.Val.con{v, vs}, kf, ys, R.Cx.at(x, m), d, p))),
      stack.words(R.Cx.env(x), N.Fn.gives(R.Cx.env(x), g), rest, kf, b)), a)

# The law
# -------

def alt.if(b: Bool, -A: Data, -B: Data, -G: Type, h: R.Data.if(b, A, B), f: A -> G, g: B -> G) -> G:
  match b:
    case True{}:
      f(h)
    case False{}:
      g(h)

def alt.use(-A: Data, -B: Data, -G: Type, h: N.Alt(A, B), f: A -> G, g: B -> G) -> G:
  (b, a) = h
  alt.if(b, A, B, G, a, f, g)

# the values as at a jump, which are ys in K
def jump.ever(+x: R.Cx, -g: Nt.Fn, -w: Fl.Way, -n: Nat, -q: Nat, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, h: N.Enters(g, w, x, n, q, vs, fs)) -> R.Ever(x, Nat.add(Fs.Val.words(vs, True{}), Fs.Frames.words(fs))):
  (t, (+m, (+kf, (_, (_, (_, (b, ((_, (_, (+ys, (d, a)))), _)))))))) = h
  place.ever(x, m, R.Gives(ys, kf), Nat.add(Fs.Val.words(vs, True{}), Fs.Frames.words(fs)),
    W.le.trans(Nat.add(Fs.Val.words(vs, True{}), Fs.Frames.words(fs)), R.Gives(ys, kf), 3n+R.Gives(ys, kf),
      W.le.add(Fs.Val.words(vs, True{}), Sp.Val.words(ys, True{}), Fs.Frames.words(fs), Sp.Frames.words(kf), V.vals.words(R.Cx.env(x), vs, ys, d), stack.words(R.Cx.env(x), N.Fn.gives(R.Cx.env(x), g), fs, kf, b)),
      W.le.more(3n, R.Gives(ys, kf))), a)

# an instruction that binds a number is no end
def is_stuck(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.stuck{}:
      True{}
    case _:
      False{}

def op.step(m: Maybe<&2, Fl.Val>, -c: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> {is_stuck(Fl.Step.with(m, v => Fl.Step.next{Fl.State{c, Fl.Val.snoc(env, v), fs}})) == False{} : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def op.if(fine: Bool, -bs: List<&2, Fl.Block>, +o: Fl.Op, -c: Fl.Code, +env: Fl.Val, -fs: List<&2, Fl.Frame>) -> {is_stuck(Fl.State.step.if(fine, bs, Fl.State{Fl.Code.op{o, c}, env, fs})) == False{} : Bool}:
  match fine:
    case True{}:
      op.step(Fl.Op.run(o, env), c, env, fs)
    case False{}:
      {==}

def op.no(-G: Type, +o: Fl.Op, +c: Fl.Code, +env: Fl.Val, +fs: List<&2, Fl.Frame>, e: {Fl.State.step(Nil{}, Fl.State{Fl.Code.op{o, c}, env, fs}) == Fl.Step.stuck{} : Fl.Step}) -> G:
  K.ft(G, (%e : {is_stuck(_) == False{} : Bool}; op.if(Fl.State.is_fine(Fl.State{Fl.Code.op{o, c}, env, fs}), Nil{}, o, c, env, fs)))

def pops.ever(fs: List<&2, Fl.Frame>, +x: R.Cx, -n: Nat, -q: Nat, +v: Fl.Val, h: N.Pops(fs, x, n, q, v)) -> R.Ever(x, Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(fs))):
  match fs:
    case Con{Fl.Frame{+g, +vs}, +rest}:
      frame.ever(x, g, n, q, v, vs, rest, h)
    case Nil{}:
      Empty.absurd(R.Ever(x, Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(Nil{}))), h)

def ends(e: Fl.State, +x: R.Cx, -n: Nat, -q: Nat, r: N.End.right(e, x, n, q)) -> R.Ever(x, Fs.State.words(e)):
  match e:
    case Fl.State{c, +env, +fs}:
      match c:
        case Fl.Code.ret{+a}:
          (+v, (ea, g)) = r
          %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{v}, ea) : R.Ever(x, Nat.add(Fs.Maybe.words(_, False{}), Fs.Frames.words(fs)))
          alt.use(N.Rets(x, n, v, fs), N.Pops(fs, x, n, q, v), R.Ever(x, Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(fs))), g, h => rets.ever(x, n, v, fs, h), h => pops.ever(fs, x, n, q, v, h))
        case Fl.Code.eval{+a}:
          (+u, (+kf, ((d, _), (b, g)))) = r
          gets.ever(x, n, Cd.Step.eval(u, kf), 0n, R.Hands(u, kf), Nat.add(Fs.Atom.words(env, a), Fs.Frames.words(fs)), {==},
            hands.words(R.Cx.env(x), Fs.Atom.words(env, a), False{}, fs, u, kf, atom.words(Fl.Atom.val(env, a), R.Cx.env(x), u, d), b), g)
        case Fl.Code.app{+d, +f, +a}:
          (+u, (+v, (+kf, ((du, _), ((dv, _), (b, g)))))) = r
          both.ever(x, Fs.Atom.words(env, f), Fs.Atom.words(env, a), False{}, fs, u, v, kf, n, Cd.Step.app(R.Cx.defs(x), d, u, v, kf), atom.words(Fl.Atom.val(env, f), R.Cx.env(x), u, du), atom.words(Fl.Atom.val(env, a), R.Cx.env(x), v, dv), b, g)
        case Fl.Code.apply{+t, +f, +a}:
          (+u, (+v, (+kf, ((du, _), (dv, (_, (b, g))))))) = r
          both.ever(x, Fs.Atom.words(env, f), Fs.Atom.words(env, a), False{}, fs, u, v, kf, n, Cd.Step.apply(R.Cx.defs(x), t, u, v, kf), atom.words(Fl.Atom.val(env, f), R.Cx.env(x), u, du), atom.words(Fl.Atom.val(env, a), R.Cx.env(x), v, dv), b, g)
        case Fl.Code.min{+a, +c0}:
          (+u, (+v, (+kf, ((du, _), ((dv, _), (b, g)))))) = r
          both.ever(x, Fs.Atom.words(env, a), Fs.Atom.words(env, c0), False{}, fs, u, v, kf, n, Cd.Step.min(u, v, kf), atom.words(Fl.Atom.val(env, a), R.Cx.env(x), u, du), atom.words(Fl.Atom.val(env, c0), R.Cx.env(x), v, dv), b, g)
        case Fl.Code.jump{+g, +as}:
          (+vs, (ea, h)) = r
          %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, as), Some{vs}, ea) : R.Ever(x, Nat.add(Fs.Maybe.words(_, True{}), Fs.Frames.words(fs)))
          jump.ever(x, g, Fl.Way.run{}, n, q, vs, fs, h)
        case Fl.Code.op{Fl.Op.prim{+p, +a, +b}, +d}:
          (s, _) = r
          op.no(R.Ever(x, Fs.State.words(Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, env, fs})), Fl.Op.prim{p, a, b}, d, env, fs, s)
        case Fl.Code.op{Fl.Op.tup{_, _, _}, _}:
          Rk.ever.zero(x)
        case Fl.Code.op{Fl.Op.con{_, _}, _}:
          Rk.ever.zero(x)
        case Fl.Code.op{Fl.Op.ctor{_, _}, _}:
          Rk.ever.zero(x)
        case Fl.Code.op{Fl.Op.fun{_, _}, _}:
          Rk.ever.zero(x)
        case Fl.Code.op{Fl.Op.exp{_, _}, _}:
          Rk.ever.zero(x)
        case Fl.Code.op{Fl.Op.pick{_, _, _, _, _}, _}:
          Rk.ever.zero(x)
        case Fl.Code.op{Fl.Op.whole{_}, _}:
          Rk.ever.zero(x)
        case Fl.Code.push{_, _, _}:
          Rk.ever.zero(x)
        case Fl.Code.open{_, _}:
          Rk.ever.zero(x)
        case Fl.Code.split{_, _, _}:
          Rk.ever.zero(x)
        case Fl.Code.unpair{_, _}:
          Rk.ever.zero(x)
        case Fl.Code.pair{_, _, _}:
          Rk.ever.zero(x)
        case Fl.Code.data{_, _}:
          Rk.ever.zero(x)
        case Fl.Code.rfl{_, _}:
          Rk.ever.zero(x)
        case Fl.Code.mat{_, _, _, _}:
          Rk.ever.zero(x)
        case Fl.Code.norm{_, _}:
          Rk.ever.zero(x)
        case Fl.Code.arm{_, _, _, _, _, _}:
          Rk.ever.zero(x)
        case Fl.Code.more{_, _, _}:
          Rk.ever.zero(x)
        case Fl.Code.num{_, _, _, _}:
          Rk.ever.zero(x)
        case Fl.Code.test{_, _, _, _, _}:
          Rk.ever.zero(x)
        case Fl.Code.len{_, _, _}:
          Rk.ever.zero(x)
        case Fl.Code.at{_, _, _, _, _}:
          Rk.ever.zero(x)
        case Fl.Code.put{_, _, _, _, _, _}:
          Rk.ever.zero(x)
        case Fl.Code.stuck{}:
          Rk.ever.zero(x)

def S.end.words(x, e, n, q, r):
  ends(e, x, n, q, r)
