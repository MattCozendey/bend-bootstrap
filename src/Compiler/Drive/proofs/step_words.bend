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
import ./tab_nat.bend as W
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_spec.bend as S
import ./tab_names.bend as N2
import ./step_place.bend as Pl
# the laws of other packages that the proofs use are filled in these files
import ./val_words.bend as Vw
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/lin.bend as L
import ../../../Shared/proofs/arith.bend as A1
import ../../Select/proofs/terms.bend as Te

# Words
# -----

# at an atom that stands for u
def atom.words(m: Maybe<&2, Fl.Val>, +E: D.Env, +u: Cd.Val, d: R.Is(D.Vals.den(m, E), u)) -> W.Le(Fs.Maybe.words(m, False{}), Sp.Val.words(u, False{})):
  match m:
    case Some{+v}:
      V.val.words(E, v, u, d)
    case None{}:
      K1.le.of_zero(Sp.Val.words(u, False{}))

# those of the frames fs, which are kf
def stack.words(+E: D.Env, -g: Bool, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, h: N.Below(E, g, fs, kf)) -> W.Le(Fs.Frames.words(fs), Sp.Frames.words(kf)):
  V.stack.words(E, fs, kf, {\{Tuple: d => _ => d; \{}} : @h2: N.Below(E, g, fs, kf) -> {D.Stack.den(E, fs) == Some{kf} : Maybe<&2, List<&2, Cd.Frame>>}}(h))

# one value and the frames
def hands.words(+E: D.Env, +a: Nat, -g: Bool, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +kf: List<&2, Cd.Frame>, l: W.Le(a, Sp.Val.words(u, False{})), h: N.Below(E, g, fs, kf)) -> W.Le(Nat.add(a, Fs.Frames.words(fs)), R.Hands(u, kf)):
  L.le.sum(a, Sp.Val.words(u, False{}), Fs.Frames.words(fs), Sp.Frames.words(kf), l, stack.words(E, g, fs, kf, h))

# K held w words where it hands on the same
def gets.ever(-x: R.Cx, -n: Nat, -p: Cd.Step, +c: Nat, +w: Nat, +v: Nat, k: W.Le(c, 8n), l: W.Le(v, w), h: N.Gets(x, n, p, c, w)) -> R.Ever(x, v):
  (+m, (_, (_, g))) = h
  Rk.held.ever(x, m, c, v, k, Rk.held.le(x, m, c, v, w, l, g))

# Ends
# ----

# two values
def both.ever(+x: R.Cx, +a: Nat, +b: Nat, -g: Bool, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, -n: Nat, -p: Cd.Step, l: W.Le(a, Sp.Val.words(u, False{})), k: W.Le(b, Sp.Val.words(v, False{})), h: N.Below(R.Cx.env(x), g, fs, kf),
  r: N.Gets(x, n, p, 0n, R.add.Hands(u, v, kf))) -> R.Ever(x, Nat.add(Nat.add(a, b), Fs.Frames.words(fs))):
  gets.ever(x, n, p, 0n, R.add.Hands(u, v, kf), Nat.add(Nat.add(a, b), Fs.Frames.words(fs)), {==},
    W.le.from(Nat.add(Nat.add(a, b), Fs.Frames.words(fs)), Nat.add(a, Nat.add(b, Fs.Frames.words(fs))), R.add.Hands(u, v, kf), K1.add.assoc(a, b, Fs.Frames.words(fs)),
      L.le.sum(a, Sp.Val.words(u, False{}), Nat.add(b, Fs.Frames.words(fs)), R.Hands(v, kf), l, hands.words(R.Cx.env(x), b, g, fs, v, kf, k, h))), r)

def rets.ever(+x: R.Cx, -n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, h: N.Rets(x, n, v, fs)) -> R.Ever(x, Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(fs))):
  (+u, (+kf, (+g, (d, (_, (b, r)))))) = h
  gets.ever(x, n, Cd.Step.ret(u, kf), 4n, R.Hands(u, kf), Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(fs)), {==},
    hands.words(R.Cx.env(x), Fs.Val.words(v, False{}), g, fs, u, kf, V.val.words(R.Cx.env(x), v, u, d), b), r)

# K held w words before a jump, or before a frame that goes on
def place.ever(+x: R.Cx, +m: Nat, +w: Nat, +v: Nat, l: W.Le(v, 3n+w), h: R.Held(x, m, 5n, w)) -> R.Ever(x, v):
  (first, (+u, (a, b))) = h
  (m, (first, (u, (a, K1.le.trans(v, 3n+w, Nat.add(8n, u), l, b)))))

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

def term.some(v: Cd.Val, h: K1.Yes(Ks.Val.is_term(v))) -> K1.Yes(Bool.not(is_empty(v))):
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

def of.some(ns: List<&2, Nat>, ys: Cd.Val, +h: K1.Yes(D.Vals.fit.of(ns, ys))) -> K1.Yes(are_some(ys)):
  match ns ys:
    case _ Cd.Val.nil{}:
      {==}
    case Con{+n, +rest} Cd.Val.con{+a, +b}:
      K1.and.i(Bool.not(is_empty(a)), are_some(b), By.nat(n, n2 => @h2: K1.Yes(D.Val.fits(n2, a)) -> K1.Yes(Bool.not(is_empty(a))), h2 => term.some(a, h2), p => h2 => {\{Cd.Val.nil: h3 => h3; \{Cd.Val.con: _ => _ => h3 => {==}; \{Cd.Val.lab: _ => h3 => {==}; \{Cd.Val.rfl: h3 => {==}; \{Cd.Val.opq: h3 => {==}; \{Cd.Val.tup: _ => _ => _ => h3 => {==}; \{Cd.Val.fun: _ => _ => _ => h3 => {==}; \{Cd.Val.pap: _ => _ => _ => h3 => {==}; \{Cd.Val.exp: _ => _ => h3 => {==}; \{}}}}}}}}}} : @v2: Cd.Val -> @h3: K1.Yes(D.Val.is_long(1n+p, v2)) -> K1.Yes(Bool.not(is_empty(v2)))}(a, h2))(K1.and.l(D.Val.fits(n, a), D.Vals.fit.of(rest, b), h)), of.some(rest, b, K1.and.r(D.Val.fits(n, a), D.Vals.fit.of(rest, b), h)))
    case Nil{} Cd.Val.con{_, _}:
      K1.ff(K1.Yes(are_some(ys)), h)
    case _ Cd.Val.lab{_}:
      h
    case _ Cd.Val.rfl{}:
      h
    case _ Cd.Val.opq{}:
      h
    case _ Cd.Val.tup{_, _, _}:
      h
    case _ Cd.Val.fun{_, _, _}:
      h
    case _ Cd.Val.pap{_, _, _}:
      h
    case _ Cd.Val.exp{_, _}:
      h
def terms.some(ys: Cd.Val, +h: K1.Yes(Ks.Val.are_terms(ys))) -> K1.Yes(are_some(ys)):
  match ys:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{+a, +b}:
      K1.and.i(Bool.not(is_empty(a)), are_some(b), term.some(a, K1.and.l(Ks.Val.is_term(a), Ks.Val.are_terms(b), h)), terms.some(b, K1.and.r(Ks.Val.is_term(a), Ks.Val.are_terms(b), h)))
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

# K counts one word for such a value too
def one.some(v: Cd.Val, h: K1.Yes(Bool.not(is_empty(v)))) -> {W.one(v) == 1n+W.own(v) : Nat}:
  match v:
    case Cd.Val.nil{}:
      K1.ff({W.one(v) == 1n+W.own(v) : Nat}, h)
    case Cd.Val.con{+a, +b}:
      %K1.add.zero(W.own(v)) : {1n+Nat.add(W.own(v), 0n) == 1n+_ : Nat}
      {==}
    case Cd.Val.lab{+i}:
      W.one.term(v, {==})
    case Cd.Val.rfl{}:
      W.one.term(v, {==})
    case Cd.Val.opq{}:
      W.one.term(v, {==})
    case Cd.Val.tup{+i, +j, +k}:
      W.one.term(v, {==})
    case Cd.Val.fun{+i, +j, +k}:
      W.one.term(v, {==})
    case Cd.Val.pap{+i, +j, +k}:
      W.one.term(v, {==})
    case Cd.Val.exp{+i, +j}:
      W.one.term(v, {==})

def cost.some(+y: Cd.Val, +zs: Cd.Val, h: K1.Yes(Bool.not(is_empty(y)))) -> {W.cost(Cd.Val.con{y, zs}) == 1n+Nat.add(W.own(y), W.cost(zs)) : Nat}:
  %one.some(y, h) : {W.cost(Cd.Val.con{y, zs}) == Nat.add(_, W.cost(zs)) : Nat}
  W.entry.add(y, W.own(y), W.cost(zs))

def some.words(vs: Fl.Val, +E: D.Env, +ys: Cd.Val, +d: R.Is(D.Val.den(E, vs), ys), +t: K1.Yes(are_some(ys))) -> W.Le(Nat.add(Fl.Val.length(vs), Fs.Val.words(vs, True{})), W.cost(ys)):
  match vs:
    case Fl.Val.con{+a, +b}:
      -t1 = Nat.add(Fl.Val.length(b), Nat.add(Fs.Val.words(a, False{}), Fs.Val.words(b, True{})))
      {N2.cons.use(D.Val.den(E, a), D.Val.den(E, b), z => K1.Yes(are_some(z)) -> W.Le(1n+t1, W.cost(z)), ys, d,
        y => zs => i => j => +k => (-t2 = Nat.add(W.own(y), W.cost(zs)); A1.le.to(1n+t1, 1n+t2, W.cost(Cd.Val.con{y, zs}), W.le.from(t1, Nat.add(Fs.Val.words(a, False{}), Nat.add(Fl.Val.length(b), Fs.Val.words(b, True{}))), t2,
            K1.add.swap(Fs.Val.words(a, False{}), Fl.Val.length(b), Fs.Val.words(b, True{})),
            L.le.sum(Fs.Val.words(a, False{}), W.own(y), Nat.add(Fl.Val.length(b), Fs.Val.words(b, True{})), W.cost(zs), V.val.words(E, a, y, i), some.words(b, E, zs, j, K1.and.r(Bool.not(is_empty(y)), are_some(zs), k)))), Equal.sym(Nat, W.cost(Cd.Val.con{y, zs}), 1n+t2, cost.some(y, zs, K1.and.l(Bool.not(is_empty(y)), are_some(zs), k))))))
        : K1.Yes(are_some(ys)) -> W.Le(1n+t1, W.cost(ys))}(t)
    case Fl.Val.lab{+k}:
      V.vals.words(E, Fl.Val.lab{k}, ys, d)
    case Fl.Val.rfl{}:
      V.vals.words(E, vs, ys, d)
    case Fl.Val.opq{}:
      V.vals.words(E, vs, ys, d)
    case Fl.Val.tup{+q, +a, +b}:
      V.vals.words(E, vs, ys, d)
    case Fl.Val.ctor{+k, +us}:
      V.vals.words(E, Fl.Val.ctor{k, us}, ys, d)
    case Fl.Val.nat{+n}:
      V.vals.words(E, vs, ys, d)
    case Fl.Val.u32{+z}:
      V.vals.words(E, Fl.Val.u32{z}, ys, d)
    case Fl.Val.word{+n, +w}:
      V.vals.words(E, vs, ys, d)
    case Fl.Val.odd{+k}:
      V.vals.words(E, Fl.Val.odd{k}, ys, d)
    case Fl.Val.fun{+f, +us}:
      V.vals.words(E, vs, ys, d)
    case Fl.Val.exp{+f, +us}:
      V.vals.words(E, vs, ys, d)
    case Fl.Val.nil{}:
      V.vals.words(E, vs, ys, d)

# the frame g with the values vs, and the value v that it gets: a, b and c are the words of v,
# of vs and of the older frames
def frame.sum(+a: Nat, +n: Nat, +b: Nat, +c: Nat, +y: Nat, +z: Nat, +k: Nat, l: W.Le(a, y), i: W.Le(Nat.add(n, b), z), j: W.Le(c, k)) -> W.Le(Nat.add(a, 2n+Nat.add(Nat.add(n, b), c)), 3n+Nat.add(1n+Nat.add(y, z), k)):
  -t1 = Nat.add(a, 2n+Nat.add(Nat.add(n, b), c))
  W.le.from(t1, 2n+Nat.add(a, Nat.add(Nat.add(n, b), c)), 4n+Nat.add(Nat.add(y, z), k), Equal.sym(Nat, 2n+Nat.add(a, Nat.add(Nat.add(n, b), c)), t1, Equal.sym(Nat, t1, 2n+Nat.add(a, Nat.add(Nat.add(n, b), c)), K1.add.swap(2n, a, Nat.add(Nat.add(n, b), c)))),
    K1.le.trans(Nat.add(a, Nat.add(Nat.add(n, b), c)), Nat.add(Nat.add(y, z), k), 2n+Nat.add(Nat.add(y, z), k), A1.le.to(Nat.add(a, Nat.add(Nat.add(n, b), c)), Nat.add(y, Nat.add(z, k)), Nat.add(Nat.add(y, z), k), L.le.sum(a, y, Nat.add(Nat.add(n, b), c), Nat.add(z, k), l, L.le.sum(Nat.add(n, b), z, c, k, i, j)), Equal.sym(Nat, Nat.add(Nat.add(y, z), k), Nat.add(y, Nat.add(z, k)), K1.add.assoc(y, z, k))), L.le.up(2n, Nat.add(Nat.add(y, z), k))))

def alt.use(-A: Data, -B: Data, -G: Type, h: K1.Alt(A, B), f: A -> G, g: B -> G) -> G:
  (b, a) = h
  By.bool(b, b2 => @h2: K1.Data.if(b2, A, B) -> G, h2 => f(h2), h2 => g(h2))(a)

# an instruction that binds a number is no end
def is_stuck(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.stuck{}:
      True{}
    case _:
      False{}

def pops.ever(fs: List<&2, Fl.Frame>, +x: R.Cx, -n: Nat, -q: Nat, +v: Fl.Val, h: N.Pops(fs, x, n, q, v)) -> R.Ever(x, Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(fs))):
  match fs:
    case Con{Fl.Frame{+g, +vs}, +rest}:
      (+t, (+m, (+kf, (_, (_, (_, (b, ((p, (_, (+ys, (d0, a)))), _)))))))) = h
      -t1 = W.Le(Fs.Frames.words(rest), Sp.Frames.words(kf))
      +d = {d0 : R.Is(D.Val.den(R.Cx.env(x), Fl.Val.con{v, vs}), ys)}
      +l = D.Fit.start(D.Fn.gets(R.Cx.env(x), g), R.Tpl.way(t))
      place.ever(x, m, R.Gives(ys, kf), Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(Con{Fl.Frame{g, vs}, rest})), {N2.cons.use(D.Val.den(R.Cx.env(x), v), D.Val.den(R.Cx.env(x), vs), z => K1.Yes(are_some(z)) -> t1 -> W.Le(Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(Con{Fl.Frame{g, vs}, rest})), 3n+R.Gives(z, kf)), ys, d, y => zs => a2 => b2 => +k => i => (%Equal.sym(Nat, W.cost(Cd.Val.con{y, zs}), 1n+Nat.add(W.own(y), W.cost(zs)), cost.some(y, zs, K1.and.l(Bool.not(is_empty(y)), are_some(zs), k))) : W.Le(Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(Con{Fl.Frame{g, vs}, rest})), 3n+Nat.add(_, Sp.Frames.words(kf))); frame.sum(Fs.Val.words(v, False{}), Fl.Val.length(vs), Fs.Val.words(vs, True{}), Fs.Frames.words(rest), W.own(y), W.cost(zs), Sp.Frames.words(kf), V.val.words(R.Cx.env(x), v, y, a2), some.words(vs, R.Cx.env(x), zs, b2, K1.and.r(Bool.not(is_empty(y)), are_some(zs), k)), i))) : K1.Yes(are_some(ys)) -> t1 -> W.Le(Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(Con{Fl.Frame{g, vs}, rest})), 3n+R.Gives(ys, kf))}({\{D.Fit.terms: h2 => terms.some(ys, h2); \{D.Fit.of: _ => ns => h2 => of.some(ns, ys, h2); \{}}} : @l2: D.Fit -> @h2: K1.Yes(D.Vals.fit(l2, ys)) -> K1.Yes(are_some(ys))}(l, K1.p2.fst(K1.Yes(D.Vals.fit(l, ys)), {Fl.Val.length(Fl.Val.con{v, vs}) == Dr.Tpl.count(t) : Nat}, Pl.fits(t, D.Fn.gets(R.Cx.env(x), g), R.Cx.env(x), Fl.Val.con{v, vs}, kf, ys, R.Cx.at(x, m), d, p))), stack.words(R.Cx.env(x), N.Fn.gives(R.Cx.env(x), g), rest, kf, b)), a)
    case Nil{}:
      Empty.absurd(R.Ever(x, Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(fs))), h)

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
          both.ever(x, Fs.Atom.words(env, f), Fs.Atom.words(env, a), False{}, fs, u, v, kf, n, R.app.defs(x, d, u, v, kf), atom.words(Fl.Atom.val(env, f), R.Cx.env(x), u, du), atom.words(Fl.Atom.val(env, a), R.Cx.env(x), v, dv), b, g)
        case Fl.Code.apply{+t, +f, +a}:
          (+u, (+v, (+kf, ((du, _), (dv, (_, (b, g))))))) = r
          both.ever(x, Fs.Atom.words(env, f), Fs.Atom.words(env, a), False{}, fs, u, v, kf, n, Cd.Step.apply(R.Cx.defs(x), t, u, v, kf), atom.words(Fl.Atom.val(env, f), R.Cx.env(x), u, du), atom.words(Fl.Atom.val(env, a), R.Cx.env(x), v, dv), b, g)
        case Fl.Code.min{+a, +c0}:
          (+u, (+v, (+kf, ((du, _), ((dv, _), (b, g)))))) = r
          both.ever(x, Fs.Atom.words(env, a), Fs.Atom.words(env, c0), False{}, fs, u, v, kf, n, Cd.Step.min(u, v, kf), atom.words(Fl.Atom.val(env, a), R.Cx.env(x), u, du), atom.words(Fl.Atom.val(env, c0), R.Cx.env(x), v, dv), b, g)
        case Fl.Code.jump{+g, +as}:
          (+vs, (ea, h)) = r
          %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, as), Some{vs}, ea) : R.Ever(x, Nat.add(Fs.Maybe.words(_, True{}), Fs.Frames.words(fs)))
          {\{Tuple: t2 => \{Tuple: m => \{Tuple: +kf2 => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: b2 => \{Tuple: \{Tuple: _ => \{Tuple: _ => \{Tuple: +ys => \{Tuple: d2 => a2 => _ => place.ever(x, m, R.Gives(ys, kf2), Nat.add(Fs.Val.words(vs, True{}), Fs.Frames.words(fs)), K1.le.trans(Nat.add(Fs.Val.words(vs, True{}), Fs.Frames.words(fs)), R.Gives(ys, kf2), 3n+R.Gives(ys, kf2), L.le.sum(Fs.Val.words(vs, True{}), Sp.Val.words(ys, True{}), Fs.Frames.words(fs), Sp.Frames.words(kf2), V.vals.words(R.Cx.env(x), vs, ys, d2), stack.words(R.Cx.env(x), N.Fn.gives(R.Cx.env(x), g), fs, kf2, b2)), L.le.up(3n, R.Gives(ys, kf2))), a2); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h2: N.Enters(g, Fl.Way.run{}, x, n, q, vs, fs) -> R.Ever(x, Nat.add(Fs.Val.words(vs, True{}), Fs.Frames.words(fs)))}(h)
        case Fl.Code.op{Fl.Op.prim{+p, +a, +b}, +d}:
          (s, _) = r
          K1.ft(R.Ever(x, Fs.State.words(e)), (%s : K1.No(is_stuck(_)); By.bool(Fl.State.is_fine(Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, env, fs}), fine => K1.No(is_stuck(Fl.State.step.if(fine, Nil{}, Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, env, fs}))), By.maybe(Fl.Val, Fl.Op.run(Fl.Op.prim{p, a, b}, env), m2 => {is_stuck(Fl.Step.with(m2, v2 => Te.next.State(d, env, v2, fs))) == False{} : Bool}, {==}, _ => {==}), {==})))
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
