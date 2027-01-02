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
      {Tn.cons.use(D.Val.den(E, c1), D.Val.den(E, c2), z => R.Is(D.Val.den(E, rest), z) -> R.True(Ks.Val.are_terms(z)) -> N.Below(E, False{}, fs, kf) -> N.Below(E, False{}, Fl.Step.apply.rest(t, rest, fs), Cd.Step.apply.rest(t, z, kf)), zs, d,
        +y1 => +y2 => i => j => e => k => a => Wa.frame.below(Fl.Rt.apply(t), Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, E, rest, Cd.Val.con{y1, y2}, fs, kf, Wa.apply.waits(E, t), e, {\{D.Env: _ => _ => \{True: K.and.i(Bool.and(Ks.Val.is_term(y1), Ks.Val.are_terms(y2)), True{}, k, {==}); \{False: K.and.i(Bool.and(Ks.Val.is_term(y1), Ks.Val.are_terms(y2)), True{}, k, {==}); \{}}}; \{}} : @E2: D.Env -> @t2: Bool -> R.True(D.Vals.fit(D.Fn.gets(E2, Fl.Rt.apply(t2)), Cd.Val.con{Cd.Val.con{y1, y2}, Cd.Val.nil{}}))}(E, t), Equal.cong(Nat, Nat, i2 => 1n+i2, Nat.add(W.own(Cd.Val.con{y1, y2}), 0n), W.own(Cd.Val.con{y1, y2}), W.add.zero(W.own(Cd.Val.con{y1, y2}))), a))
        : R.Is(D.Val.den(E, rest), zs) -> R.True(Ks.Val.are_terms(zs)) -> N.Below(E, False{}, fs, kf) -> N.Below(E, False{}, Fl.Step.apply.rest(t, rest, fs), Cd.Step.apply.rest(t, zs, kf))}(d, r, b)
    case Fl.Val.lab{+j}:
      no.terms(N.Below(E, False{}, Fl.Step.apply.rest(t, Fl.Val.lab{j}, fs), Cd.Step.apply.rest(t, zs, kf)), zs, Kd.flow.form(Fl.Val.lab{j}), Kd.kind(Fl.Val.lab{j}, E, zs, d), {==}, r)
    case Fl.Val.rfl{}:
      no.terms(N.Below(E, False{}, Fl.Step.apply.rest(t, rest, fs), Cd.Step.apply.rest(t, zs, kf)), zs, Kd.flow.form(rest), Kd.kind(rest, E, zs, d), {==}, r)
    case Fl.Val.opq{}:
      no.terms(N.Below(E, False{}, Fl.Step.apply.rest(t, rest, fs), Cd.Step.apply.rest(t, zs, kf)), zs, Kd.flow.form(rest), Kd.kind(rest, E, zs, d), {==}, r)
    case Fl.Val.tup{+q1, +c1, +c2}:
      no.terms(N.Below(E, False{}, Fl.Step.apply.rest(t, rest, fs), Cd.Step.apply.rest(t, zs, kf)), zs, Kd.flow.form(rest), Kd.kind(rest, E, zs, d), {==}, r)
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
      %Equal.sym(List<&2, Cd.Frame>, Cd.Step.apply.rest(t, zs, kf), kf, {\{Cd.Val.lab: _ => h2 => {==}; \{Cd.Val.rfl: h2 => {==}; \{Cd.Val.opq: h2 => {==}; \{Cd.Val.tup: _ => _ => _ => h2 => {==}; \{Cd.Val.fun: _ => _ => _ => h2 => {==}; \{Cd.Val.pap: _ => _ => _ => h2 => {==}; \{Cd.Val.exp: _ => _ => h2 => {==}; \{Cd.Val.nil: h2 => {==}; \{Cd.Val.con: +w429 => +w430 => h2 => K.ft({Cd.Step.apply.rest(t, Cd.Val.con{w429, w430}, kf) == kf : List<&2, Cd.Frame>}, (%Equal.sym(Kd.Form, Kd.Form.con{}, Kd.flow.form(rest), h2) : {is_con(_) == False{} : Bool}; {==})); \{}}}}}}}}}} : @zs2: Cd.Val -> @h2: Kd.Of(zs2, Kd.flow.form(rest)) -> {Cd.Step.apply.rest(t, zs2, kf) == kf : List<&2, Cd.Frame>}}(zs, Kd.kind(rest, E, zs, d))) : N.Below(E, False{}, fs, _)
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

# Calls
# -----

def fewer.gets(-x: R.Cx, -n: Nat, -p: Cd.Step, +w: Nat, +v: Nat, l: W.Le(v, w), g: N.Gets(x, n, p, 0n, w)) -> N.Gets(x, n, p, 0n, v):
  (+m, (a, (at, h))) = g
  (m, (a, (at, Rk.held.le(x, m, 0n, v, w, l, h))))

# Shapes
# ------

# a list that starts with a label, and what follows it
def Args(-E: D.Env, -j: List<&2, Word(8n)>, -a: Fl.Val, -rest: Fl.Val, -vs: Cd.Val) -> Data:
  Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, zs => R.P3({vs == Cd.Val.con{Cd.Val.lab{j}, Cd.Val.con{y, zs}} : Cd.Val}, R.Is(D.Val.den(E, a), y), R.Is(D.Val.den(E, rest), zs))>>

def Two(-m: Maybe<&2, Cd.Val>, -n: Maybe<&2, Cd.Val>, -v: Cd.Val) -> Data:
  Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z => R.P3({v == Cd.Val.con{y, z} : Cd.Val}, R.Is(m, y), R.Is(n, z))>>

# where K gets a list of the arguments vs
def Applies(-x: R.Cx, -n: Nat, -t: Bool, -u: Cd.Val, -vs: Cd.Val, -kf: List<&2, Cd.Frame>) -> Data:
  N.Gets(x, n, Cd.Step.apply(R.Cx.defs(x), t, u, vs, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(vs, kf)))

def applies.no(+x: R.Cx, real: N.Real(x), -n: Nat, -t: Bool, -u: Cd.Val, -vs: Cd.Val, -kf: List<&2, Cd.Frame>, k: Applies(x, n, t, u, vs, kf), e: Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, vs, kf))) -> Empty:
  (+m, (_, (at, _))) = k
  {\{Tuple: f => _ => K.ft(Empty, (%Equal.trans(Cd.Step, R.Cx.at(x, m), Cd.Step.apply(R.Cx.defs(x), t, u, vs, kf), Cd.Step.wrong{}, at, e) : {R.Step.is_wrong(_) == False{} : Bool}; f)); \{}} : @h2: A.Sane(x, m) -> Empty}(S.run.sane(x, real, m))

# no list at all
def other.no(+xs: Fl.Val, +x: R.Cx, real: N.Real(x), -n: Nat, -t: Bool, -u: Cd.Val, +vs: Cd.Val, -kf: List<&2, Cd.Frame>, d: R.Is(D.Val.den(R.Cx.env(x), xs), vs), k: Applies(x, n, t, u, vs, kf), e: {is_list(Kd.flow.form(xs)) == False{} : Bool}) -> Empty:
  applies.no(x, real, n, t, u, vs, kf, k, {\{Cd.Val.lab: _ => h2 => {==}; \{Cd.Val.rfl: h2 => {==}; \{Cd.Val.opq: h2 => {==}; \{Cd.Val.tup: _ => _ => _ => h2 => {==}; \{Cd.Val.fun: _ => _ => _ => h2 => {==}; \{Cd.Val.pap: _ => _ => _ => h2 => {==}; \{Cd.Val.exp: _ => _ => h2 => {==}; \{Cd.Val.nil: h2 => K.ft(Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, Cd.Val.nil{}, kf)), (%Equal.sym(Kd.Form, Kd.Form.nil{}, Kd.flow.form(xs), h2) : {is_list(_) == False{} : Bool}; e)); \{Cd.Val.con: +w424 => +w425 => h2 => K.ft(Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, Cd.Val.con{w424, w425}, kf)), (%Equal.sym(Kd.Form, Kd.Form.con{}, Kd.flow.form(xs), h2) : {is_list(_) == False{} : Bool}; e)); \{}}}}}}}}}} : @vs2: Cd.Val -> @h2: Kd.Of(vs2, Kd.flow.form(xs)) -> Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, vs2, kf))}(vs, Kd.kind(xs, R.Cx.env(x), vs, d)))

def head.no(+a: Fl.Val, +c: Fl.Val, +x: R.Cx, real: N.Real(x), -n: Nat, -t: Bool, -u: Cd.Val, -vs: Cd.Val, -kf: List<&2, Cd.Frame>, d: R.Is(D.Val.den(R.Cx.env(x), Fl.Val.con{a, c}), vs), k: Applies(x, n, t, u, vs, kf), e: {is_lab(Kd.flow.form(a)) == False{} : Bool}) -> Empty:
  {\{Tuple: +y => \{Tuple: z => \{Tuple: f => \{Tuple: d2 => _ => applies.no(x, real, n, t, u, vs, kf, k, (%Equal.sym(Cd.Val, vs, Cd.Val.con{y, z}, f) : Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, _, kf)); {\{Cd.Val.lab: +w426 => h2 => K.ft(Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, Cd.Val.con{Cd.Val.lab{w426}, z}, kf)), (%Equal.sym(Kd.Form, Kd.Form.lab{}, Kd.flow.form(a), h2) : {is_lab(_) == False{} : Bool}; e)); \{Cd.Val.rfl: h2 => {==}; \{Cd.Val.opq: h2 => {==}; \{Cd.Val.tup: _ => _ => _ => h2 => {==}; \{Cd.Val.fun: _ => _ => _ => h2 => {==}; \{Cd.Val.pap: _ => _ => _ => h2 => {==}; \{Cd.Val.exp: _ => _ => h2 => {==}; \{Cd.Val.nil: h2 => {==}; \{Cd.Val.con: _ => _ => h2 => {==}; \{}}}}}}}}}} : @y2: Cd.Val -> @h2: Kd.Of(y2, Kd.flow.form(a)) -> Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, Cd.Val.con{y2, z}, kf))}(y, Kd.kind(a, R.Cx.env(x), y, d2)))); \{}}; \{}}; \{}}; \{}} : @h3: Two(D.Val.den(R.Cx.env(x), a), D.Val.den(R.Cx.env(x), c), vs) -> Empty}(Tn.con.look(D.Val.den(R.Cx.env(x), a), D.Val.den(R.Cx.env(x), c), vs, d))

def tail.no(+j: List<&2, Word(8n)>, +c: Fl.Val, +x: R.Cx, real: N.Real(x), -n: Nat, -t: Bool, -u: Cd.Val, -vs: Cd.Val, -kf: List<&2, Cd.Frame>, d: R.Is(D.Val.den(R.Cx.env(x), Fl.Val.con{Fl.Val.lab{j}, c}), vs), k: Applies(x, n, t, u, vs, kf), e: {is_con(Kd.flow.form(c)) == False{} : Bool}) -> Empty:
  {\{Tuple: y => \{Tuple: +z => \{Tuple: f => \{Tuple: d2 => g => applies.no(x, real, n, t, u, vs, kf, k, (%Equal.sym(Cd.Val, vs, Cd.Val.con{y, z}, f) : Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, _, kf)); (%K.some.inj(Cd.Val, Cd.Val.lab{j}, y, d2) : Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, Cd.Val.con{_, z}, kf)); {\{Cd.Val.lab: _ => h2 => {==}; \{Cd.Val.rfl: h2 => {==}; \{Cd.Val.opq: h2 => {==}; \{Cd.Val.tup: _ => _ => _ => h2 => {==}; \{Cd.Val.fun: _ => _ => _ => h2 => {==}; \{Cd.Val.pap: _ => _ => _ => h2 => {==}; \{Cd.Val.exp: _ => _ => h2 => {==}; \{Cd.Val.nil: h2 => {==}; \{Cd.Val.con: +w427 => +w428 => h2 => K.ft(Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, Cd.Val.con{Cd.Val.lab{j}, Cd.Val.con{w427, w428}}, kf)), (%Equal.sym(Kd.Form, Kd.Form.con{}, Kd.flow.form(c), h2) : {is_con(_) == False{} : Bool}; e)); \{}}}}}}}}}} : @z2: Cd.Val -> @h2: Kd.Of(z2, Kd.flow.form(c)) -> Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, Cd.Val.con{Cd.Val.lab{j}, z2}, kf))}(z, Kd.kind(c, R.Cx.env(x), z, g))))); \{}}; \{}}; \{}}; \{}} : @h3: Two(Some{Cd.Val.lab{j}}, D.Val.den(R.Cx.env(x), c), vs) -> Empty}(Tn.con.look(Some{Cd.Val.lab{j}}, D.Val.den(R.Cx.env(x), c), vs, d))

# call the function g with the list xs, which are u and vs in K
def apply.right(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), real: N.Real(x), +t: Bool, +g: Fl.Val, xs: Fl.Val, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +vs: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hg: Pv.Ok(g, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), hf: Pw.FsIn(fs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)),
  +dg: R.Is(D.Val.den(R.Cx.env(x), g), u), dx: R.Is(D.Val.den(R.Cx.env(x), xs), vs), +tu: R.True(Ks.Val.is_term(u)), ts: R.True(Ks.Val.are_terms(vs)), +b: N.Below(R.Cx.env(x), False{}, fs, kf), k: Applies(x, n, t, u, vs, kf)) ->
  S.Step.right(Fl.Step.apply(Fs.Prog.blocks(p), t, g, xs, fs), p, x, n, q):
  match xs:
    case Fl.Val.nil{}:
      Re.ret.right(p, x, has, g, fs, u, kf, n, q, hf, dg, False{}, tu, b, Ev.same.gets(x, n, Cd.Step.ret(u, kf), Cd.Step.ret(u, kf), R.Hands(u, kf), {==}, (%Equal.sym(Cd.Val, Cd.Val.nil{}, vs, K.some.inj(Cd.Val, Cd.Val.nil{}, vs, dx)) : Applies(x, n, t, u, _, kf); k)))
    case Fl.Val.con{Fl.Val.lab{+j}, Fl.Val.con{+a, +rest}}:
      {\{Tuple: +y2 => \{Tuple: +zs3 => \{Tuple: e0 => \{Tuple: +da => +dr => (+e2 = {e0 : {vs == Cd.Val.con{Cd.Val.lab{j}, Cd.Val.con{y2, zs3}} : Cd.Val}}; +w2 = Sp.Val.words(u, False{}); +r3 = {(%e2 : R.True(Ks.Val.are_terms(_)); ts) : R.True(Bool.and(Ks.Val.is_term(y2), Ks.Val.are_terms(zs3)))}; {\{True: _ => k2 => Ap.app.right(p, x, has, g, a, True{}, Fl.Step.apply.rest(t, rest, fs), u, y2, Cd.Step.apply.rest(t, zs3, kf), n, q, hg, dg, da, K.and.l(Ks.Val.is_term(y2), Ks.Val.are_terms(zs3), r3), rest.below(rest, t, R.Cx.env(x), fs, zs3, kf, dr, K.and.r(Ks.Val.is_term(y2), Ks.Val.are_terms(zs3), r3), b), k2); \{False: \{False: k2 => Ap.app.right(p, x, has, g, a, False{}, Fl.Step.apply.rest(t, rest, fs), u, y2, Cd.Step.apply.rest(t, zs3, kf), n, q, hg, dg, da, K.and.l(Ks.Val.is_term(y2), Ks.Val.are_terms(zs3), r3), rest.below(rest, t, R.Cx.env(x), fs, zs3, kf, dr, K.and.r(Ks.Val.is_term(y2), Ks.Val.are_terms(zs3), r3), b), k2); \{True: k2 => Ev.wait.right(p, x, Fl.Rt.app(), Cd.Code.app{False{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, a, y2, g, u, Fl.Step.apply.rest(t, rest, fs), Cd.Step.apply.rest(t, zs3, kf), n, q, Nat.add(Sp.Val.words(u, False{}), R.Hands(y2, Cd.Step.apply.rest(t, zs3, kf))), Wa.app.waits(R.Cx.env(x)), {\{D.Env: _ => _ => {==}; \{}} : @E2: D.Env -> {D.Fn.gets(E2, Fl.Rt.app()) == D.Fit.terms{} : D.Fit}}(R.Cx.env(x)), da, dg, K.and.l(Ks.Val.is_term(y2), Ks.Val.are_terms(zs3), r3), tu, rest.below(rest, t, R.Cx.env(x), fs, zs3, kf, dr, K.and.r(Ks.Val.is_term(y2), Ks.Val.are_terms(zs3), r3), b), k2); \{}}}; \{}}} : @dead2: Bool -> @t2: Bool -> @k2: N.Gets(x, n, Cd.Step.apply.if(R.Cx.defs(x), dead2, t2, u, y2, Cd.Step.apply.rest(t, zs3, kf)), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(y2, Cd.Step.apply.rest(t, zs3, kf)))) -> S.Step.right(Fl.Step.apply.if(dead2, t2, Fs.Prog.blocks(p), g, a, Fl.Step.apply.rest(t, rest, fs)), p, x, n, q)}(Sd.Name.is_eq(j, Cd.Name.quan(True{})), t, fewer.gets(x, n, Cd.Step.apply(R.Cx.defs(x), t, u, Cd.Val.con{Cd.Val.lab{j}, Cd.Val.con{y2, zs3}}, kf), Nat.add(w2, R.Hands(Cd.Val.con{Cd.Val.lab{j}, Cd.Val.con{y2, zs3}}, kf)), Nat.add(w2, R.Hands(y2, Cd.Step.apply.rest(t, zs3, kf))), W.le.add(w2, w2, R.Hands(y2, Cd.Step.apply.rest(t, zs3, kf)), R.Hands(Cd.Val.con{Cd.Val.lab{j}, Cd.Val.con{y2, zs3}}, kf), W.le.refl(w2), {\{Cd.Val.nil: W.le.more(2n, Nat.add(W.own(y2), Sp.Frames.words(kf))); \{Cd.Val.con: +c12 => +c22 => some.words(W.own(y2), W.own(Cd.Val.con{c12, c22}), Sp.Frames.words(kf)); \{Cd.Val.lab: +i02 => none.words(W.own(y2), W.own(Cd.Val.lab{i02}), Sp.Frames.words(kf)); \{Cd.Val.rfl: none.words(W.own(y2), W.own(Cd.Val.rfl{}), Sp.Frames.words(kf)); \{Cd.Val.opq: none.words(W.own(y2), W.own(Cd.Val.opq{}), Sp.Frames.words(kf)); \{Cd.Val.tup: +r2 => +c12 => +c22 => none.words(W.own(y2), W.own(Cd.Val.tup{r2, c12, c22}), Sp.Frames.words(kf)); \{Cd.Val.fun: +d => +f2 => +us2 => none.words(W.own(y2), W.own(Cd.Val.fun{d, f2, us2}), Sp.Frames.words(kf)); \{Cd.Val.pap: +i02 => +d => +us2 => none.words(W.own(y2), W.own(Cd.Val.pap{i02, d, us2}), Sp.Frames.words(kf)); \{Cd.Val.exp: +f2 => +us2 => none.words(W.own(y2), W.own(Cd.Val.exp{f2, us2}), Sp.Frames.words(kf)); \{}}}}}}}}}} : @zs2: Cd.Val -> W.Le(R.Hands(y2, Cd.Step.apply.rest(t, zs2, kf)), R.Hands(Cd.Val.con{Cd.Val.lab{j}, Cd.Val.con{y2, zs2}}, kf))}(zs3)), (%e2 : Applies(x, n, t, u, _, kf); k)))); \{}}; \{}}; \{}}; \{}} : @h4: Args(R.Cx.env(x), j, a, rest, vs) -> S.Step.right(Fl.Step.apply(Fs.Prog.blocks(p), t, g, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{a, rest}}, fs), p, x, n, q)}({\{Tuple: y0 => \{Tuple: z0 => \{Tuple: e => \{Tuple: d2 => g3 => {\{Tuple: y => \{Tuple: zs => \{Tuple: f => g2 => (y, (zs, ((%f : {vs == Cd.Val.con{Cd.Val.lab{j}, _} : Cd.Val}; (%Equal.sym(Cd.Val, Cd.Val.lab{j}, y0, K.some.inj(Cd.Val, Cd.Val.lab{j}, y0, d2)) : {vs == Cd.Val.con{_, z0} : Cd.Val}; e)), g2))); \{}}; \{}}; \{}} : @h2: Two(D.Val.den(R.Cx.env(x), a), D.Val.den(R.Cx.env(x), rest), z0) -> Args(R.Cx.env(x), j, a, rest, vs)}(Tn.con.look(D.Val.den(R.Cx.env(x), a), D.Val.den(R.Cx.env(x), rest), z0, g3)); \{}}; \{}}; \{}}; \{}} : @h3: Two(Some{Cd.Val.lab{j}}, D.Val.den(R.Cx.env(x), Fl.Val.con{a, rest}), vs) -> Args(R.Cx.env(x), j, a, rest, vs)}(Tn.con.look(Some{Cd.Val.lab{j}}, D.Val.den(R.Cx.env(x), Fl.Val.con{a, rest}), vs, dx)))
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
      other.no(xs, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.rfl{}:
      other.no(xs, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.opq{}:
      other.no(xs, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.tup{+r, +c1, +c2}:
      other.no(xs, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.ctor{+j, +us}:
      other.no(xs, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.nat{+i}:
      other.no(xs, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.u32{+z}:
      other.no(xs, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.word{+i, +w}:
      other.no(xs, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.odd{+j}:
      other.no(xs, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.fun{+j, +us}:
      other.no(xs, x, real, n, t, u, vs, kf, dx, k, {==})
    case Fl.Val.exp{+j, +us}:
      other.no(xs, x, real, n, t, u, vs, kf, dx, k, {==})
