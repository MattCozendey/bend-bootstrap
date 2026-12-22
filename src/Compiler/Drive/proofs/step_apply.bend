# Drive: a function gets a list of arguments
# ==========================================
#
# The machine gives it the first one, and a frame of the runtime keeps the others. With t, a
# live argument runs first. The list has a label before each argument; K never gets to a list
# of another shape (run_spec.bend: run.sane).

import Base
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./den.bend as D
import ./rel.bend as R
import ./act_spec.bend as A
import ./tab_kit.bend as K
import ./tab_nat.bend as W
import ./tab_names.bend as Tn
import ./tab_call.bend as Ca
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_spec.bend as S
import ./prog_vals.bend as Pv
import ./prog_within.bend as Pw
import ./step_kind.bend as Kd
import ./step_ret.bend as Re
import ./step_app.bend as Ap
import ./step_wait.bend as Wa
import ./step_eval.bend as Ev
# the laws of other packages that the proofs use are filled in these files
import ./run_sane.bend as Rs

# Lists of another shape
# ----------------------

def is_lab(k: Kd.Form) -> Bool:
  match k:
    case Kd.Form.lab{}:
      True{}
    case _:
      False{}

def is_con(k: Kd.Form) -> Bool:
  match k:
    case Kd.Form.con{}:
      True{}
    case _:
      False{}

def is_list(k: Kd.Form) -> Bool:
  match k:
    case Kd.Form.con{}:
      True{}
    case Kd.Form.nil{}:
      True{}
    case _:
      False{}

def Wrong(-p: Cd.Step) -> Data:
  {p == Cd.Step.wrong{} : Cd.Step}

def never(-G: Type, -x: R.Cx, +m: Nat, -p: Cd.Step, at: {R.Cx.at(x, m) == p : Cd.Step}, e: Wrong(p), h: A.Sane(x, m)) -> G:
  (f, _) = h
  K.ft(G, (%Equal.trans(Cd.Step, R.Cx.at(x, m), p, Cd.Step.wrong{}, at, e) : {R.Step.is_wrong(_) == False{} : Bool}; f))

# K does not get to a place that is wrong
def no.wrong(-G: Type, +x: R.Cx, real: N.Real(x), -n: Nat, -p: Cd.Step, -c: Nat, -w: Nat, g: N.Gets(x, n, p, c, w), e: Wrong(p)) -> G:
  (+m, (_, (at, _))) = g
  never(G, x, m, p, at, e, S.run.sane(x, real, m))

def no.list(vs: Cd.Val, -k: Kd.Form, -kd: List<&2, Cd.Def>, -t: Bool, -u: Cd.Val, -kf: List<&2, Cd.Frame>, h: Kd.Of(vs, k), e: {is_list(k) == False{} : Bool}) -> Wrong(Cd.Step.apply(kd, t, u, vs, kf)):
  match vs:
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
    case Cd.Val.nil{}:
      K.ft(Wrong(Cd.Step.apply(kd, t, u, Cd.Val.nil{}, kf)), (%Equal.sym(Kd.Form, Kd.Form.nil{}, k, h) : {is_list(_) == False{} : Bool}; e))
    case Cd.Val.con{+c1, +c2}:
      K.ft(Wrong(Cd.Step.apply(kd, t, u, Cd.Val.con{c1, c2}, kf)), (%Equal.sym(Kd.Form, Kd.Form.con{}, k, h) : {is_list(_) == False{} : Bool}; e))

def no.head(y: Cd.Val, -k: Kd.Form, -kd: List<&2, Cd.Def>, -t: Bool, -u: Cd.Val, -kf: List<&2, Cd.Frame>, -z: Cd.Val, h: Kd.Of(y, k), e: {is_lab(k) == False{} : Bool}) -> Wrong(Cd.Step.apply(kd, t, u, Cd.Val.con{y, z}, kf)):
  match y:
    case Cd.Val.lab{+j}:
      K.ft(Wrong(Cd.Step.apply(kd, t, u, Cd.Val.con{Cd.Val.lab{j}, z}, kf)), (%Equal.sym(Kd.Form, Kd.Form.lab{}, k, h) : {is_lab(_) == False{} : Bool}; e))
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
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def no.tail(z: Cd.Val, -k: Kd.Form, -kd: List<&2, Cd.Def>, -t: Bool, -u: Cd.Val, -kf: List<&2, Cd.Frame>, -j: List<&2, Word(8n)>, h: Kd.Of(z, k), e: {is_con(k) == False{} : Bool}) -> Wrong(Cd.Step.apply(kd, t, u, Cd.Val.con{Cd.Val.lab{j}, z}, kf)):
  match z:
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
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{+c1, +c2}:
      K.ft(Wrong(Cd.Step.apply(kd, t, u, Cd.Val.con{Cd.Val.lab{j}, Cd.Val.con{c1, c2}}, kf)), (%Equal.sym(Kd.Form, Kd.Form.con{}, k, h) : {is_con(_) == False{} : Bool}; e))

# The other arguments
# -------------------

def list.one(+y: Cd.Val, +z: Cd.Val) -> {W.one(Cd.Val.con{y, z}) == 1n+W.own(Cd.Val.con{y, z}) : Nat}:
  Equal.cong(Nat, Nat, i => 1n+i, Nat.add(W.own(Cd.Val.con{y, z}), 0n), W.own(Cd.Val.con{y, z}), W.add.zero(W.own(Cd.Val.con{y, z})))

def list.fits(E: D.Env, t: Bool, +y: Cd.Val, +z: Cd.Val, h: R.True(Ks.Val.are_terms(Cd.Val.con{y, z}))) -> R.True(D.Vals.fit(D.Fn.gets(E, Fl.Rt.apply(t)), Cd.Val.con{Cd.Val.con{y, z}, Cd.Val.nil{}})):
  match E t:
    case D.Env{_, _} True{}:
      K.and.i(Bool.and(Ks.Val.is_term(y), Ks.Val.are_terms(z)), True{}, h, {==})
    case D.Env{_, _} False{}:
      K.and.i(Bool.and(Ks.Val.is_term(y), Ks.Val.are_terms(z)), True{}, h, {==})

# a list of no more arguments
def no.rest(zs: Cd.Val, -k: Kd.Form, -t: Bool, -kf: List<&2, Cd.Frame>, h: Kd.Of(zs, k), e: {is_con(k) == False{} : Bool}) -> {Cd.Step.apply.rest(t, zs, kf) == kf : List<&2, Cd.Frame>}:
  match zs:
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
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{+c1, +c2}:
      K.ft({Cd.Step.apply.rest(t, Cd.Val.con{c1, c2}, kf) == kf : List<&2, Cd.Frame>}, (%Equal.sym(Kd.Form, Kd.Form.con{}, k, h) : {is_con(_) == False{} : Bool}; e))

# a list of terms is a list
def no.terms(-g: Type, zs: Cd.Val, -k: Kd.Form, h: Kd.Of(zs, k), e: {is_list(k) == False{} : Bool}, r: R.True(Ks.Val.are_terms(zs))) -> g:
  match zs:
    case Cd.Val.lab{_}:
      K.ff(g, r)
    case Cd.Val.rfl{}:
      K.ff(g, r)
    case Cd.Val.opq{}:
      K.ff(g, r)
    case Cd.Val.tup{_, _, _}:
      K.ff(g, r)
    case Cd.Val.fun{_, _, _}:
      K.ff(g, r)
    case Cd.Val.pap{_, _, _}:
      K.ff(g, r)
    case Cd.Val.exp{_, _}:
      K.ff(g, r)
    case Cd.Val.nil{}:
      K.ft(g, (%Equal.sym(Kd.Form, Kd.Form.nil{}, k, h) : {is_list(_) == False{} : Bool}; e))
    case Cd.Val.con{_, _}:
      K.ft(g, (%Equal.sym(Kd.Form, Kd.Form.con{}, k, h) : {is_list(_) == False{} : Bool}; e))

# the frame with the arguments rest, which are zs in K
def rest.below(rest: Fl.Val, +t: Bool, +E: D.Env, +fs: List<&2, Fl.Frame>, +zs: Cd.Val, +kf: List<&2, Cd.Frame>, +d: R.Is(D.Val.den(E, rest), zs), r: R.True(Ks.Val.are_terms(zs)), b: N.Below(E, False{}, fs, kf)) -> N.Below(E, False{}, Fl.Step.apply.rest(t, rest, fs), Cd.Step.apply.rest(t, zs, kf)):
  match rest:
    case Fl.Val.con{+c1, +c2}:
      {Tn.cons.use(D.Val.den(E, c1), D.Val.den(E, c2), z => R.Is(D.Val.den(E, Fl.Val.con{c1, c2}), z) -> R.True(Ks.Val.are_terms(z)) -> N.Below(E, False{}, fs, kf) -> N.Below(E, False{}, Fl.Step.apply.rest(t, Fl.Val.con{c1, c2}, fs), Cd.Step.apply.rest(t, z, kf)), zs, d,
        y1 => y2 => i => j => e => k => a => Wa.frame.below(Fl.Rt.apply(t), Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, E, Fl.Val.con{c1, c2}, Cd.Val.con{y1, y2}, fs, kf, Wa.apply.waits(E, t), e, list.fits(E, t, y1, y2, k), list.one(y1, y2), a))
        : R.Is(D.Val.den(E, Fl.Val.con{c1, c2}), zs) -> R.True(Ks.Val.are_terms(zs)) -> N.Below(E, False{}, fs, kf) -> N.Below(E, False{}, Fl.Step.apply.rest(t, Fl.Val.con{c1, c2}, fs), Cd.Step.apply.rest(t, zs, kf))}(d, r, b)
    case Fl.Val.lab{+j}:
      no.terms(N.Below(E, False{}, Fl.Step.apply.rest(t, Fl.Val.lab{j}, fs), Cd.Step.apply.rest(t, zs, kf)), zs, Kd.flow.form(Fl.Val.lab{j}), Kd.kind(Fl.Val.lab{j}, E, zs, d), {==}, r)
    case Fl.Val.rfl{}:
      no.terms(N.Below(E, False{}, Fl.Step.apply.rest(t, Fl.Val.rfl{}, fs), Cd.Step.apply.rest(t, zs, kf)), zs, Kd.flow.form(Fl.Val.rfl{}), Kd.kind(Fl.Val.rfl{}, E, zs, d), {==}, r)
    case Fl.Val.opq{}:
      no.terms(N.Below(E, False{}, Fl.Step.apply.rest(t, Fl.Val.opq{}, fs), Cd.Step.apply.rest(t, zs, kf)), zs, Kd.flow.form(Fl.Val.opq{}), Kd.kind(Fl.Val.opq{}, E, zs, d), {==}, r)
    case Fl.Val.tup{+q1, +c1, +c2}:
      no.terms(N.Below(E, False{}, Fl.Step.apply.rest(t, Fl.Val.tup{q1, c1, c2}, fs), Cd.Step.apply.rest(t, zs, kf)), zs, Kd.flow.form(Fl.Val.tup{q1, c1, c2}), Kd.kind(Fl.Val.tup{q1, c1, c2}, E, zs, d), {==}, r)
    case Fl.Val.ctor{+j, +us}:
      no.terms(N.Below(E, False{}, Fl.Step.apply.rest(t, Fl.Val.ctor{j, us}, fs), Cd.Step.apply.rest(t, zs, kf)), zs, Kd.flow.form(Fl.Val.ctor{j, us}), Kd.kind(Fl.Val.ctor{j, us}, E, zs, d), {==}, r)
    case Fl.Val.nat{+i}:
      no.terms(N.Below(E, False{}, Fl.Step.apply.rest(t, Fl.Val.nat{i}, fs), Cd.Step.apply.rest(t, zs, kf)), zs, Kd.flow.form(Fl.Val.nat{i}), Kd.kind(Fl.Val.nat{i}, E, zs, d), {==}, r)
    case Fl.Val.u32{+z}:
      no.terms(N.Below(E, False{}, Fl.Step.apply.rest(t, Fl.Val.u32{z}, fs), Cd.Step.apply.rest(t, zs, kf)), zs, Kd.flow.form(Fl.Val.u32{z}), Kd.kind(Fl.Val.u32{z}, E, zs, d), {==}, r)
    case Fl.Val.word{+i, +w}:
      no.terms(N.Below(E, False{}, Fl.Step.apply.rest(t, Fl.Val.word{i, w}, fs), Cd.Step.apply.rest(t, zs, kf)), zs, Kd.flow.form(Fl.Val.word{i, w}), Kd.kind(Fl.Val.word{i, w}, E, zs, d), {==}, r)
    case Fl.Val.odd{+j}:
      no.terms(N.Below(E, False{}, Fl.Step.apply.rest(t, Fl.Val.odd{j}, fs), Cd.Step.apply.rest(t, zs, kf)), zs, Kd.flow.form(Fl.Val.odd{j}), Kd.kind(Fl.Val.odd{j}, E, zs, d), {==}, r)
    case Fl.Val.fun{+j, +us}:
      no.terms(N.Below(E, False{}, Fl.Step.apply.rest(t, Fl.Val.fun{j, us}, fs), Cd.Step.apply.rest(t, zs, kf)), zs, Kd.flow.form(Fl.Val.fun{j, us}), Kd.kind(Fl.Val.fun{j, us}, E, zs, d), {==}, r)
    case Fl.Val.exp{+j, +us}:
      no.terms(N.Below(E, False{}, Fl.Step.apply.rest(t, Fl.Val.exp{j, us}, fs), Cd.Step.apply.rest(t, zs, kf)), zs, Kd.flow.form(Fl.Val.exp{j, us}), Kd.kind(Fl.Val.exp{j, us}, E, zs, d), {==}, r)
    case Fl.Val.nil{}:
      %Equal.sym(List<&2, Cd.Frame>, Cd.Step.apply.rest(t, zs, kf), kf, no.rest(zs, Kd.flow.form(Fl.Val.nil{}), t, kf, Kd.kind(Fl.Val.nil{}, E, zs, d), {==})) : N.Below(E, False{}, fs, _)
      b

# Words
# -----

def three.in(+a: Nat, +b: Nat) -> {Nat.add(a, 3n+b) == 3n+Nat.add(a, b) : Nat}:
  Equal.trans(Nat, Nat.add(a, 3n+b), 1n+Nat.add(a, 2n+b), 3n+Nat.add(a, b), W.add.succ(a, 2n+b), Equal.cong(Nat, Nat, i => 1n+i, Nat.add(a, 2n+b), 2n+Nat.add(a, b), Equal.sym(Nat, 2n+Nat.add(a, b), Nat.add(a, 2n+b), Ca.two.in(a, b))))

# o: the words of the list of the other arguments, which gets a frame; f: those of the frames
def some.words(+y: Nat, +o: Nat, +f: Nat) -> W.Le(Nat.add(y, 2n+Nat.add(1n+Nat.add(o, 0n), f)), Nat.add(2n+(2n+Nat.add(y, o)), f)):
  W.le.from(Nat.add(y, 3n+Nat.add(Nat.add(o, 0n), f)), 3n+Nat.add(y, Nat.add(Nat.add(o, 0n), f)), 4n+Nat.add(Nat.add(y, o), f), three.in(y, Nat.add(Nat.add(o, 0n), f)),
    W.le.trans(Nat.add(y, Nat.add(Nat.add(o, 0n), f)), Nat.add(Nat.add(y, o), f), 1n+Nat.add(Nat.add(y, o), f),
      W.le.to(Nat.add(y, Nat.add(Nat.add(o, 0n), f)), Nat.add(y, Nat.add(o, f)), Nat.add(Nat.add(y, o), f),
        W.le.add(y, y, Nat.add(Nat.add(o, 0n), f), Nat.add(o, f), W.le.refl(y), W.le.add(Nat.add(o, 0n), o, f, f, W.le.eq(Nat.add(o, 0n), o, W.add.zero(o)), W.le.refl(f))), Equal.sym(Nat, Nat.add(Nat.add(y, o), f), Nat.add(y, Nat.add(o, f)), W.add.assoc(y, o, f))),
      W.le.s(Nat.add(Nat.add(y, o), f), Nat.add(Nat.add(y, o), f), W.le.refl(Nat.add(Nat.add(y, o), f)))))

def none.words(+y: Nat, +o: Nat, +f: Nat) -> W.Le(Nat.add(y, f), Nat.add(2n+(2n+Nat.add(y, o)), f)):
  W.le.trans(Nat.add(y, f), Nat.add(Nat.add(y, o), f), 4n+Nat.add(Nat.add(y, o), f), W.le.add(y, Nat.add(y, o), f, f, W.le.to(y, Nat.add(o, y), Nat.add(y, o), W.le.more(o, y), W.add.comm(o, y)), W.le.refl(f)), W.le.more(4n, Nat.add(Nat.add(y, o), f)))

# the first argument y, and the frame with the others, have no more words than the whole list
def rest.words(zs: Cd.Val, -j: List<&2, Word(8n)>, -t: Bool, +y: Cd.Val, +kf: List<&2, Cd.Frame>) -> W.Le(R.Hands(y, Cd.Step.apply.rest(t, zs, kf)), R.Hands(Cd.Val.con{Cd.Val.lab{j}, Cd.Val.con{y, zs}}, kf)):
  match zs:
    case Cd.Val.nil{}:
      W.le.more(2n, Nat.add(W.own(y), Sp.Frames.words(kf)))
    case Cd.Val.con{+c1, +c2}:
      some.words(W.own(y), W.own(Cd.Val.con{c1, c2}), Sp.Frames.words(kf))
    case Cd.Val.lab{+i0}:
      none.words(W.own(y), W.own(Cd.Val.lab{i0}), Sp.Frames.words(kf))
    case Cd.Val.rfl{}:
      none.words(W.own(y), W.own(Cd.Val.rfl{}), Sp.Frames.words(kf))
    case Cd.Val.opq{}:
      none.words(W.own(y), W.own(Cd.Val.opq{}), Sp.Frames.words(kf))
    case Cd.Val.tup{+r, +c1, +c2}:
      none.words(W.own(y), W.own(Cd.Val.tup{r, c1, c2}), Sp.Frames.words(kf))
    case Cd.Val.fun{+d, +f, +us}:
      none.words(W.own(y), W.own(Cd.Val.fun{d, f, us}), Sp.Frames.words(kf))
    case Cd.Val.pap{+i0, +d, +us}:
      none.words(W.own(y), W.own(Cd.Val.pap{i0, d, us}), Sp.Frames.words(kf))
    case Cd.Val.exp{+f, +us}:
      none.words(W.own(y), W.own(Cd.Val.exp{f, us}), Sp.Frames.words(kf))

# Calls
# -----

def fewer.gets(-x: R.Cx, -n: Nat, -p: Cd.Step, +w: Nat, +v: Nat, l: W.Le(v, w), g: N.Gets(x, n, p, 0n, w)) -> N.Gets(x, n, p, 0n, v):
  (+m, (a, (at, h))) = g
  (m, (a, (at, Rk.held.le(x, m, 0n, v, w, l, h))))

# the frame with the function holds a term
def app.gets(E: D.Env) -> {D.Fn.gets(E, Fl.Rt.app()) == D.Fit.terms{} : D.Fit}:
  match E:
    case D.Env{_, _}:
      {==}

# the function g gets a, which is y in K. dead: a is dead
def first.if(dead: Bool, t: Bool, +p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +g: Fl.Val, +a: Fl.Val, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +y: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hg: Pv.Ok(g, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), +dg: R.Is(D.Val.den(R.Cx.env(x), g), u), +da: R.Is(D.Val.den(R.Cx.env(x), a), y),
  +tu: R.True(Ks.Val.is_term(u)), +ty: R.True(Ks.Val.is_term(y)), +b: N.Below(R.Cx.env(x), False{}, fs, kf), k: N.Gets(x, n, Cd.Step.apply.if(R.Cx.defs(x), dead, t, u, y, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(y, kf)))) ->
  S.Step.right(Fl.Step.apply.if(dead, t, Fs.Prog.blocks(p), g, a, fs), p, x, n, q):
  match dead t:
    case True{} _:
      Ap.app.right(p, x, has, g, a, True{}, fs, u, y, kf, n, q, hg, dg, da, ty, b, k)
    case False{} False{}:
      Ap.app.right(p, x, has, g, a, False{}, fs, u, y, kf, n, q, hg, dg, da, ty, b, k)
    case False{} True{}:
      Ev.wait.right(p, x, Fl.Rt.app(), Cd.Code.app{False{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, a, y, g, u, fs, kf, n, q, Nat.add(Sp.Val.words(u, False{}), R.Hands(y, kf)), Wa.app.waits(R.Cx.env(x)), app.gets(R.Cx.env(x)), da, dg, ty, tu, b, k)

# Shapes
# ------

# a list that starts with a label, and what follows it
def Args(-E: D.Env, -j: List<&2, Word(8n)>, -a: Fl.Val, -rest: Fl.Val, -vs: Cd.Val) -> Data:
  Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, zs => R.P3({vs == Cd.Val.con{Cd.Val.lab{j}, Cd.Val.con{y, zs}} : Cd.Val}, R.Is(D.Val.den(E, a), y), R.Is(D.Val.den(E, rest), zs))>>

def Two(-m: Maybe<&2, Cd.Val>, -n: Maybe<&2, Cd.Val>, -v: Cd.Val) -> Data:
  Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z => R.P3({v == Cd.Val.con{y, z} : Cd.Val}, R.Is(m, y), R.Is(n, z))>>

def args.tail(-E: D.Env, -j: List<&2, Word(8n)>, -a: Fl.Val, -rest: Fl.Val, -vs: Cd.Val, -y0: Cd.Val, -z0: Cd.Val, e: {vs == Cd.Val.con{y0, z0} : Cd.Val}, d: R.Is(Some{Cd.Val.lab{j}}, y0), h: Two(D.Val.den(E, a), D.Val.den(E, rest), z0)) -> Args(E, j, a, rest, vs):
  (y, (zs, (f, g))) = h
  (y, (zs, ((%f : {vs == Cd.Val.con{Cd.Val.lab{j}, _} : Cd.Val}; (%Equal.sym(Cd.Val, Cd.Val.lab{j}, y0, K.some.inj(Cd.Val, Cd.Val.lab{j}, y0, d)) : {vs == Cd.Val.con{_, z0} : Cd.Val}; e)), g)))

def args.head(+E: D.Env, -j: List<&2, Word(8n)>, +a: Fl.Val, +rest: Fl.Val, -vs: Cd.Val, h: Two(Some{Cd.Val.lab{j}}, D.Val.den(E, Fl.Val.con{a, rest}), vs)) -> Args(E, j, a, rest, vs):
  (y0, (z0, (e, (d, g)))) = h
  args.tail(E, j, a, rest, vs, y0, z0, e, d, Tn.con.look(D.Val.den(E, a), D.Val.den(E, rest), z0, g))

def args.of(+E: D.Env, +j: List<&2, Word(8n)>, +a: Fl.Val, +rest: Fl.Val, -vs: Cd.Val, d: R.Is(D.Val.den(E, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{a, rest}}), vs)) -> Args(E, j, a, rest, vs):
  args.head(E, j, a, rest, vs, Tn.con.look(Some{Cd.Val.lab{j}}, D.Val.den(E, Fl.Val.con{a, rest}), vs, d))

# where K gets a list of the arguments vs
def Applies(-x: R.Cx, -n: Nat, -t: Bool, -u: Cd.Val, -vs: Cd.Val, -kf: List<&2, Cd.Frame>) -> Data:
  N.Gets(x, n, Cd.Step.apply(R.Cx.defs(x), t, u, vs, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(vs, kf)))

def applies.no(+x: R.Cx, real: N.Real(x), -n: Nat, -t: Bool, -u: Cd.Val, -vs: Cd.Val, -kf: List<&2, Cd.Frame>, k: Applies(x, n, t, u, vs, kf), e: Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, vs, kf))) -> Empty:
  no.wrong(Empty, x, real, n, Cd.Step.apply(R.Cx.defs(x), t, u, vs, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(vs, kf)), k, e)

# no list at all
def other.no(+xs: Fl.Val, +x: R.Cx, real: N.Real(x), -n: Nat, -t: Bool, -u: Cd.Val, +vs: Cd.Val, -kf: List<&2, Cd.Frame>, d: R.Is(D.Val.den(R.Cx.env(x), xs), vs), k: Applies(x, n, t, u, vs, kf), e: {is_list(Kd.flow.form(xs)) == False{} : Bool}) -> Empty:
  applies.no(x, real, n, t, u, vs, kf, k, no.list(vs, Kd.flow.form(xs), R.Cx.defs(x), t, u, kf, Kd.kind(xs, R.Cx.env(x), vs, d), e))

# the first value is no label
def head.no.of(+a: Fl.Val, -c: Maybe<&2, Cd.Val>, +x: R.Cx, real: N.Real(x), -n: Nat, -t: Bool, -u: Cd.Val, -vs: Cd.Val, -kf: List<&2, Cd.Frame>, k: Applies(x, n, t, u, vs, kf), e: {is_lab(Kd.flow.form(a)) == False{} : Bool}, h: Two(D.Val.den(R.Cx.env(x), a), c, vs)) -> Empty:
  (+y, (z, (f, (d, _)))) = h
  applies.no(x, real, n, t, u, vs, kf, k, (%Equal.sym(Cd.Val, vs, Cd.Val.con{y, z}, f) : Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, _, kf)); no.head(y, Kd.flow.form(a), R.Cx.defs(x), t, u, kf, z, Kd.kind(a, R.Cx.env(x), y, d), e)))

def head.no(+a: Fl.Val, +c: Fl.Val, +x: R.Cx, real: N.Real(x), -n: Nat, -t: Bool, -u: Cd.Val, -vs: Cd.Val, -kf: List<&2, Cd.Frame>, d: R.Is(D.Val.den(R.Cx.env(x), Fl.Val.con{a, c}), vs), k: Applies(x, n, t, u, vs, kf), e: {is_lab(Kd.flow.form(a)) == False{} : Bool}) -> Empty:
  head.no.of(a, D.Val.den(R.Cx.env(x), c), x, real, n, t, u, vs, kf, k, e, Tn.con.look(D.Val.den(R.Cx.env(x), a), D.Val.den(R.Cx.env(x), c), vs, d))

# nothing follows the label
def tail.no.of(+j: List<&2, Word(8n)>, +c: Fl.Val, +x: R.Cx, real: N.Real(x), -n: Nat, -t: Bool, -u: Cd.Val, -vs: Cd.Val, -kf: List<&2, Cd.Frame>, k: Applies(x, n, t, u, vs, kf), e: {is_con(Kd.flow.form(c)) == False{} : Bool}, h: Two(Some{Cd.Val.lab{j}}, D.Val.den(R.Cx.env(x), c), vs)) -> Empty:
  (y, (+z, (f, (d, g)))) = h
  applies.no(x, real, n, t, u, vs, kf, k, (%Equal.sym(Cd.Val, vs, Cd.Val.con{y, z}, f) : Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, _, kf)); (%K.some.inj(Cd.Val, Cd.Val.lab{j}, y, d) : Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, Cd.Val.con{_, z}, kf));
    no.tail(z, Kd.flow.form(c), R.Cx.defs(x), t, u, kf, j, Kd.kind(c, R.Cx.env(x), z, g), e))))

def tail.no(+j: List<&2, Word(8n)>, +c: Fl.Val, +x: R.Cx, real: N.Real(x), -n: Nat, -t: Bool, -u: Cd.Val, -vs: Cd.Val, -kf: List<&2, Cd.Frame>, d: R.Is(D.Val.den(R.Cx.env(x), Fl.Val.con{Fl.Val.lab{j}, c}), vs), k: Applies(x, n, t, u, vs, kf), e: {is_con(Kd.flow.form(c)) == False{} : Bool}) -> Empty:
  tail.no.of(j, c, x, real, n, t, u, vs, kf, k, e, Tn.con.look(Some{Cd.Val.lab{j}}, D.Val.den(R.Cx.env(x), c), vs, d))

# The machine
# -----------

def args.right(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +t: Bool, +g: Fl.Val, +j: List<&2, Word(8n)>, +a: Fl.Val, +rest: Fl.Val, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +vs: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hg: Pv.Ok(g, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), +dg: R.Is(D.Val.den(R.Cx.env(x), g), u),
  +tu: R.True(Ks.Val.is_term(u)), ts: R.True(Ks.Val.are_terms(vs)), b: N.Below(R.Cx.env(x), False{}, fs, kf), k: Applies(x, n, t, u, vs, kf), h: Args(R.Cx.env(x), j, a, rest, vs)) ->
  S.Step.right(Fl.Step.apply(Fs.Prog.blocks(p), t, g, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{a, rest}}, fs), p, x, n, q):
  (+y, (+zs, (e0, (da, dr)))) = h
  +e = {e0 : {vs == Cd.Val.con{Cd.Val.lab{j}, Cd.Val.con{y, zs}} : Cd.Val}}
  +w = Sp.Val.words(u, False{})
  +r = {(%e : R.True(Ks.Val.are_terms(_)); ts) : R.True(Bool.and(Ks.Val.is_term(y), Ks.Val.are_terms(zs)))}
  first.if(Sd.Name.is_eq(j, Cd.Name.quan(True{})), t, p, x, has, g, a, Fl.Step.apply.rest(t, rest, fs), u, y, Cd.Step.apply.rest(t, zs, kf), n, q, hg, dg, da, tu,
    K.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(zs), r), rest.below(rest, t, R.Cx.env(x), fs, zs, kf, dr, K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), r), b),
    fewer.gets(x, n, Cd.Step.apply(R.Cx.defs(x), t, u, Cd.Val.con{Cd.Val.lab{j}, Cd.Val.con{y, zs}}, kf), Nat.add(w, R.Hands(Cd.Val.con{Cd.Val.lab{j}, Cd.Val.con{y, zs}}, kf)), Nat.add(w, R.Hands(y, Cd.Step.apply.rest(t, zs, kf))),
      W.le.add(w, w, R.Hands(y, Cd.Step.apply.rest(t, zs, kf)), R.Hands(Cd.Val.con{Cd.Val.lab{j}, Cd.Val.con{y, zs}}, kf), W.le.refl(w), rest.words(zs, j, t, y, kf)),
      (%e : Applies(x, n, t, u, _, kf); k)))

# no argument is left
def none.right(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +t: Bool, +g: Fl.Val, +fs: List<&2, Fl.Frame>, +u: Cd.Val, -vs: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hf: Pw.FsIn(fs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), +dg: R.Is(D.Val.den(R.Cx.env(x), g), u), +tu: R.True(Ks.Val.is_term(u)),
  b: N.Below(R.Cx.env(x), False{}, fs, kf), k: Applies(x, n, t, u, vs, kf), e: {Cd.Val.nil{} == vs : Cd.Val}) -> S.Step.right(Fl.Step.ret(Fs.Prog.blocks(p), g, fs), p, x, n, q):
  Re.ret.right(p, x, has, g, fs, u, kf, n, q, hf, dg, False{}, tu, b,
    Ev.same.gets(x, n, Cd.Step.ret(u, kf), Cd.Step.ret(u, kf), R.Hands(u, kf), {==}, (%Equal.sym(Cd.Val, Cd.Val.nil{}, vs, e) : Applies(x, n, t, u, _, kf); k)))

# call the function g with the list xs, which are u and vs in K
def apply.right(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), real: N.Real(x), +t: Bool, +g: Fl.Val, xs: Fl.Val, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +vs: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hg: Pv.Ok(g, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), hf: Pw.FsIn(fs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)),
  +dg: R.Is(D.Val.den(R.Cx.env(x), g), u), dx: R.Is(D.Val.den(R.Cx.env(x), xs), vs), +tu: R.True(Ks.Val.is_term(u)), ts: R.True(Ks.Val.are_terms(vs)), b: N.Below(R.Cx.env(x), False{}, fs, kf), k: Applies(x, n, t, u, vs, kf)) ->
  S.Step.right(Fl.Step.apply(Fs.Prog.blocks(p), t, g, xs, fs), p, x, n, q):
  match xs:
    case Fl.Val.nil{}:
      none.right(p, x, has, t, g, fs, u, vs, kf, n, q, hf, dg, tu, b, k, K.some.inj(Cd.Val, Cd.Val.nil{}, vs, dx))
    case Fl.Val.con{Fl.Val.lab{+j}, Fl.Val.con{+a, +rest}}:
      args.right(p, x, has, t, g, j, a, rest, fs, u, vs, kf, n, q, hg, dg, tu, ts, b, k, args.of(R.Cx.env(x), j, a, rest, vs, dx))
    case Fl.Val.con{Fl.Val.lab{+j}, Fl.Val.lab{+i0}}:
      tail.no(j, Fl.Val.lab{i0}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.lab{+j}, Fl.Val.rfl{}}:
      tail.no(j, Fl.Val.rfl{}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.lab{+j}, Fl.Val.opq{}}:
      tail.no(j, Fl.Val.opq{}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.lab{+j}, Fl.Val.tup{+r, +c1, +c2}}:
      tail.no(j, Fl.Val.tup{r, c1, c2}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.lab{+j}, Fl.Val.ctor{+i0, +us}}:
      tail.no(j, Fl.Val.ctor{i0, us}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.lab{+j}, Fl.Val.nat{+i}}:
      tail.no(j, Fl.Val.nat{i}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.lab{+j}, Fl.Val.u32{+z}}:
      tail.no(j, Fl.Val.u32{z}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.lab{+j}, Fl.Val.word{+i, +w}}:
      tail.no(j, Fl.Val.word{i, w}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.lab{+j}, Fl.Val.odd{+i0}}:
      tail.no(j, Fl.Val.odd{i0}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.lab{+j}, Fl.Val.fun{+i0, +us}}:
      tail.no(j, Fl.Val.fun{i0, us}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.lab{+j}, Fl.Val.exp{+i0, +us}}:
      tail.no(j, Fl.Val.exp{i0, us}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.lab{+j}, Fl.Val.nil{}}:
      tail.no(j, Fl.Val.nil{}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.rfl{}, +c0}:
      head.no(Fl.Val.rfl{}, c0, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.opq{}, +c0}:
      head.no(Fl.Val.opq{}, c0, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.tup{+r, +c1, +c2}, +c0}:
      head.no(Fl.Val.tup{r, c1, c2}, c0, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.ctor{+j, +us}, +c0}:
      head.no(Fl.Val.ctor{j, us}, c0, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.nat{+i}, +c0}:
      head.no(Fl.Val.nat{i}, c0, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.u32{+z}, +c0}:
      head.no(Fl.Val.u32{z}, c0, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.word{+i, +w}, +c0}:
      head.no(Fl.Val.word{i, w}, c0, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.odd{+j}, +c0}:
      head.no(Fl.Val.odd{j}, c0, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.fun{+j, +us}, +c0}:
      head.no(Fl.Val.fun{j, us}, c0, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.exp{+j, +us}, +c0}:
      head.no(Fl.Val.exp{j, us}, c0, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.nil{}, +c0}:
      head.no(Fl.Val.nil{}, c0, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.con{Fl.Val.con{+c1, +c2}, +c0}:
      head.no(Fl.Val.con{c1, c2}, c0, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.lab{+j}:
      other.no(Fl.Val.lab{j}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.rfl{}:
      other.no(Fl.Val.rfl{}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.opq{}:
      other.no(Fl.Val.opq{}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.tup{+r, +c1, +c2}:
      other.no(Fl.Val.tup{r, c1, c2}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.ctor{+j, +us}:
      other.no(Fl.Val.ctor{j, us}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.nat{+i}:
      other.no(Fl.Val.nat{i}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.u32{+z}:
      other.no(Fl.Val.u32{z}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.word{+i, +w}:
      other.no(Fl.Val.word{i, w}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.odd{+j}:
      other.no(Fl.Val.odd{j}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.fun{+j, +us}:
      other.no(Fl.Val.fun{j, us}, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.exp{+j, +us}:
      other.no(Fl.Val.exp{j, us}, x, real, n, t, u, vs, kf, dx, k, {==})
