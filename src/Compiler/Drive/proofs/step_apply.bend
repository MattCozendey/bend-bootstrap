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
import ./tab_nat.bend as W
import ./tab_names.bend as Tn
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
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/arith.bend as A1
import ../../../Shared/proofs/lin.bend as L
import ../../Select/proofs/terms.bend as Te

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
def no.terms(-g: Type, zs: Cd.Val, -k: Kd.Form, h: Kd.Of(zs, k), e: K1.No(is_list(k)), r: K1.Yes(Ks.Val.are_terms(zs))) -> g:
  match zs:
    case Cd.Val.lab{_}:
      K1.ff(g, r)
    case Cd.Val.rfl{}:
      K1.ff(g, r)
    case Cd.Val.opq{}:
      K1.ff(g, r)
    case Cd.Val.tup{_, _, _}:
      K1.ff(g, r)
    case Cd.Val.fun{_, _, _}:
      K1.ff(g, r)
    case Cd.Val.pap{_, _, _}:
      K1.ff(g, r)
    case Cd.Val.exp{_, _}:
      K1.ff(g, r)
    case Cd.Val.nil{}:
      K1.ft(g, (%Equal.sym(Kd.Form, Kd.Form.nil{}, k, h) : K1.No(is_list(_)); e))
    case Cd.Val.con{_, _}:
      K1.ft(g, (%Equal.sym(Kd.Form, Kd.Form.con{}, k, h) : K1.No(is_list(_)); e))

# the frame with the arguments rest, which are zs in K
def rest.below(rest: Fl.Val, +t: Bool, +E: D.Env, +fs: List<&2, Fl.Frame>, +zs: Cd.Val, +kf: List<&2, Cd.Frame>, +d: R.Is(D.Val.den(E, rest), zs), r: K1.Yes(Ks.Val.are_terms(zs)), b: N.Below(E, False{}, fs, kf)) -> N.Below(E, False{}, Fl.Step.apply.rest(t, rest, fs), Cd.Step.apply.rest(t, zs, kf)):
  match rest:
    case Fl.Val.con{+c1, +c2}:
      {Tn.cons.use(D.Val.den(E, c1), D.Val.den(E, c2), z => R.Is(D.Val.den(E, rest), z) -> K1.Yes(Ks.Val.are_terms(z)) -> N.Below(E, False{}, fs, kf) -> N.Below(E, False{}, Fl.Step.apply.rest(t, rest, fs), Cd.Step.apply.rest(t, z, kf)), zs, d,
        +y1 => +y2 => i => j => e => k => a => (-t1 = Bool.and(Ks.Val.is_term(y1), Ks.Val.are_terms(y2)); Wa.frame.below(Fl.Rt.apply(t), Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, E, rest, Cd.Val.con{y1, y2}, fs, kf, Wa.apply.waits(E, t), e, {\{D.Env: _ => _ => \{True: K1.and.i(t1, True{}, k, {==}); \{False: K1.and.i(t1, True{}, k, {==}); \{}}}; \{}} : @E2: D.Env -> @t2: Bool -> K1.Yes(D.Vals.fit(D.Fn.gets(E2, Fl.Rt.apply(t2)), Cd.Val.con{Cd.Val.con{y1, y2}, Cd.Val.nil{}}))}(E, t), (%K1.add.zero(W.own(Cd.Val.con{y1, y2})) : {1n+Nat.add(W.own(Cd.Val.con{y1, y2}), 0n) == 1n+_ : Nat}; {==}), a)))
        : R.Is(D.Val.den(E, rest), zs) -> K1.Yes(Ks.Val.are_terms(zs)) -> N.Below(E, False{}, fs, kf) -> N.Below(E, False{}, Fl.Step.apply.rest(t, rest, fs), Cd.Step.apply.rest(t, zs, kf))}(d, r, b)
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
      %Equal.sym(List<&2, Cd.Frame>, Cd.Step.apply.rest(t, zs, kf), kf, {\{Cd.Val.lab: _ => h2 => {==}; \{Cd.Val.rfl: h2 => {==}; \{Cd.Val.opq: h2 => {==}; \{Cd.Val.tup: _ => _ => _ => h2 => {==}; \{Cd.Val.fun: _ => _ => _ => h2 => {==}; \{Cd.Val.pap: _ => _ => _ => h2 => {==}; \{Cd.Val.exp: _ => _ => h2 => {==}; \{Cd.Val.nil: h2 => {==}; \{Cd.Val.con: w429 => w430 => h2 => K1.ft({Cd.Step.apply.rest(t, Cd.Val.con{w429, w430}, kf) == kf : List<&2, Cd.Frame>}, (%Equal.sym(Kd.Form, Kd.Form.con{}, Kd.flow.form(rest), h2) : K1.No(is_con(_)); {==})); \{}}}}}}}}}} : @zs2: Cd.Val -> @h2: Kd.Of(zs2, Kd.flow.form(rest)) -> {Cd.Step.apply.rest(t, zs2, kf) == kf : List<&2, Cd.Frame>}}(zs, Kd.kind(rest, E, zs, d))) : N.Below(E, False{}, fs, _)
      b

# Words
# -----

# o: the words of the list of the other arguments, which gets a frame; f: those of the frames
def some.words(+y: Nat, +o: Nat, +f: Nat) -> W.Le(Nat.add(y, 2n+Nat.add(1n+Nat.add(o, 0n), f)), Nat.add(2n+(2n+Nat.add(y, o)), f)):
  W.le.from(Nat.add(y, 3n+Nat.add(Nat.add(o, 0n), f)), 3n+Nat.add(y, Nat.add(Nat.add(o, 0n), f)), 4n+Nat.add(Nat.add(y, o), f), K1.add.swap(3n, y, Nat.add(Nat.add(o, 0n), f)),
    K1.le.trans(Nat.add(y, Nat.add(Nat.add(o, 0n), f)), Nat.add(Nat.add(y, o), f), 1n+Nat.add(Nat.add(y, o), f), A1.le.to(Nat.add(y, Nat.add(Nat.add(o, 0n), f)), Nat.add(y, Nat.add(o, f)), Nat.add(Nat.add(y, o), f), L.le.sum(y, y, Nat.add(Nat.add(o, 0n), f), Nat.add(o, f), K1.le.refl(y), L.le.sum(Nat.add(o, 0n), o, f, f, L.le.zero(o), K1.le.refl(f))), Equal.sym(Nat, Nat.add(Nat.add(y, o), f), Nat.add(y, Nat.add(o, f)), K1.add.assoc(y, o, f))), K1.le.succ(Nat.add(Nat.add(y, o), f), Nat.add(Nat.add(y, o), f), K1.le.refl(Nat.add(Nat.add(y, o), f)))))

def none.words(+y: Nat, +o: Nat, +f: Nat) -> W.Le(Nat.add(y, f), Nat.add(2n+(2n+Nat.add(y, o)), f)):
  K1.le.trans(Nat.add(y, f), Nat.add(Nat.add(y, o), f), 4n+Nat.add(Nat.add(y, o), f), L.le.sum(y, Nat.add(y, o), f, f, A1.le.to(y, Nat.add(o, y), Nat.add(y, o), L.le.up(o, y), K1.add.comm(o, y)), K1.le.refl(f)), L.le.up(4n, Nat.add(Nat.add(y, o), f)))

# Calls
# -----

def fewer.gets(-x: R.Cx, -n: Nat, -p: Cd.Step, +w: Nat, +v: Nat, l: W.Le(v, w), g: N.Gets(x, n, p, 0n, w)) -> N.Gets(x, n, p, 0n, v):
  (+m, (a, (at, h))) = g
  (m, (a, (at, Rk.held.le(x, m, 0n, v, w, l, h))))

# Shapes
# ------

# a list that starts with a label, and what follows it
def Args(-E: D.Env, -j: List<&2, Word(8n)>, -a: Fl.Val, -rest: Fl.Val, -vs: Cd.Val) -> Data:
  Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, zs => K1.P3({vs == Cd.Val.con{Cd.Val.lab{j}, Cd.Val.con{y, zs}} : Cd.Val}, R.Is(D.Val.den(E, a), y), R.Is(D.Val.den(E, rest), zs))>>

def Two(-m: Maybe<&2, Cd.Val>, -n: Maybe<&2, Cd.Val>, -v: Cd.Val) -> Data:
  Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z => K1.P3({v == Cd.Val.con{y, z} : Cd.Val}, R.Is(m, y), R.Is(n, z))>>

# where K gets a list of the arguments vs
def Applies(-x: R.Cx, -n: Nat, -t: Bool, -u: Cd.Val, -vs: Cd.Val, -kf: List<&2, Cd.Frame>) -> Data:
  N.Gets(x, n, Cd.Step.apply(R.Cx.defs(x), t, u, vs, kf), 0n, R.add.Hands(u, vs, kf))

def applies.no(+x: R.Cx, real: N.Real(x), -n: Nat, -t: Bool, -u: Cd.Val, -vs: Cd.Val, -kf: List<&2, Cd.Frame>, k: Applies(x, n, t, u, vs, kf), e: Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, vs, kf))) -> Empty:
  (+m, (_, (at, _))) = k
  {\{Tuple: f => _ => K1.ft(Empty, (%e : K1.No(R.Step.is_wrong(_)); %at : K1.No(R.Step.is_wrong(_)); f)); \{}} : @h2: A.Sane(x, m) -> Empty}(S.run.sane(x, real, m))

# no list at all
def other.no(+xs: Fl.Val, +x: R.Cx, real: N.Real(x), -n: Nat, -t: Bool, -u: Cd.Val, +vs: Cd.Val, -kf: List<&2, Cd.Frame>, d: R.is.den(x, xs, vs), k: Applies(x, n, t, u, vs, kf), e: K1.No(is_list(Kd.flow.form(xs)))) -> Empty:
  applies.no(x, real, n, t, u, vs, kf, k, {\{Cd.Val.lab: _ => h2 => {==}; \{Cd.Val.rfl: h2 => {==}; \{Cd.Val.opq: h2 => {==}; \{Cd.Val.tup: _ => _ => _ => h2 => {==}; \{Cd.Val.fun: _ => _ => _ => h2 => {==}; \{Cd.Val.pap: _ => _ => _ => h2 => {==}; \{Cd.Val.exp: _ => _ => h2 => {==}; \{Cd.Val.nil: h2 => K1.ft(Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, Cd.Val.nil{}, kf)), (%Equal.sym(Kd.Form, Kd.Form.nil{}, Kd.flow.form(xs), h2) : K1.No(is_list(_)); e)); \{Cd.Val.con: w424 => w425 => h2 => K1.ft(Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, Cd.Val.con{w424, w425}, kf)), (%Equal.sym(Kd.Form, Kd.Form.con{}, Kd.flow.form(xs), h2) : K1.No(is_list(_)); e)); \{}}}}}}}}}} : @vs2: Cd.Val -> @h2: Kd.Of(vs2, Kd.flow.form(xs)) -> Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, vs2, kf))}(vs, Kd.kind(xs, R.Cx.env(x), vs, d)))

def head.no(+a: Fl.Val, +c: Fl.Val, +x: R.Cx, real: N.Real(x), -n: Nat, -t: Bool, -u: Cd.Val, -vs: Cd.Val, -kf: List<&2, Cd.Frame>, d: R.Is(D.Val.den(R.Cx.env(x), Fl.Val.con{a, c}), vs), k: Applies(x, n, t, u, vs, kf), e: K1.No(is_lab(Kd.flow.form(a)))) -> Empty:
  {\{Tuple: +y => \{Tuple: z => \{Tuple: f => \{Tuple: d2 => _ => applies.no(x, real, n, t, u, vs, kf, k, (%Equal.sym(Cd.Val, vs, Cd.Val.con{y, z}, f) : Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, _, kf)); {\{Cd.Val.lab: w426 => h2 => K1.ft(Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, Cd.Val.con{Cd.Val.lab{w426}, z}, kf)), (%Equal.sym(Kd.Form, Kd.Form.lab{}, Kd.flow.form(a), h2) : K1.No(is_lab(_)); e)); \{Cd.Val.rfl: h2 => {==}; \{Cd.Val.opq: h2 => {==}; \{Cd.Val.tup: _ => _ => _ => h2 => {==}; \{Cd.Val.fun: _ => _ => _ => h2 => {==}; \{Cd.Val.pap: _ => _ => _ => h2 => {==}; \{Cd.Val.exp: _ => _ => h2 => {==}; \{Cd.Val.nil: h2 => {==}; \{Cd.Val.con: _ => _ => h2 => {==}; \{}}}}}}}}}} : @y2: Cd.Val -> @h2: Kd.Of(y2, Kd.flow.form(a)) -> Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, Cd.Val.con{y2, z}, kf))}(y, Kd.kind(a, R.Cx.env(x), y, d2)))); \{}}; \{}}; \{}}; \{}} : @h3: Two(D.Val.den(R.Cx.env(x), a), D.Val.den(R.Cx.env(x), c), vs) -> Empty}(Tn.con.look(D.Val.den(R.Cx.env(x), a), D.Val.den(R.Cx.env(x), c), vs, d))

def tail.no(+j: List<&2, Word(8n)>, +c: Fl.Val, +x: R.Cx, real: N.Real(x), -n: Nat, -t: Bool, -u: Cd.Val, -vs: Cd.Val, -kf: List<&2, Cd.Frame>, d: R.Is(D.Val.den(R.Cx.env(x), Fl.Val.con{Fl.Val.lab{j}, c}), vs), k: Applies(x, n, t, u, vs, kf), e: K1.No(is_con(Kd.flow.form(c)))) -> Empty:
  {\{Tuple: y => \{Tuple: +z => \{Tuple: f => \{Tuple: d2 => g => applies.no(x, real, n, t, u, vs, kf, k, (%Equal.sym(Cd.Val, vs, Cd.Val.con{y, z}, f) : Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, _, kf)); (%K1.some.inj(Cd.Val, Cd.Val.lab{j}, y, d2) : Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, Cd.Val.con{_, z}, kf)); {\{Cd.Val.lab: _ => h2 => {==}; \{Cd.Val.rfl: h2 => {==}; \{Cd.Val.opq: h2 => {==}; \{Cd.Val.tup: _ => _ => _ => h2 => {==}; \{Cd.Val.fun: _ => _ => _ => h2 => {==}; \{Cd.Val.pap: _ => _ => _ => h2 => {==}; \{Cd.Val.exp: _ => _ => h2 => {==}; \{Cd.Val.nil: h2 => {==}; \{Cd.Val.con: w427 => w428 => h2 => K1.ft(Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, Cd.Val.con{Cd.Val.lab{j}, Cd.Val.con{w427, w428}}, kf)), (%Equal.sym(Kd.Form, Kd.Form.con{}, Kd.flow.form(c), h2) : K1.No(is_con(_)); e)); \{}}}}}}}}}} : @z2: Cd.Val -> @h2: Kd.Of(z2, Kd.flow.form(c)) -> Wrong(Cd.Step.apply(R.Cx.defs(x), t, u, Cd.Val.con{Cd.Val.lab{j}, z2}, kf))}(z, Kd.kind(c, R.Cx.env(x), z, g))))); \{}}; \{}}; \{}}; \{}} : @h3: Two(Some{Cd.Val.lab{j}}, D.Val.den(R.Cx.env(x), c), vs) -> Empty}(Tn.con.look(Some{Cd.Val.lab{j}}, D.Val.den(R.Cx.env(x), c), vs, d))

# call the function g with the list xs, which are u and vs in K
def apply.right(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), real: N.Real(x), +t: Bool, +g: Fl.Val, xs: Fl.Val, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +vs: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hg: Pv.Ok(g, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), hf: Pw.FsIn(fs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)),
  +dg: R.is.den(x, g, u), dx: R.is.den(x, xs, vs), +tu: K1.Yes(Ks.Val.is_term(u)), ts: K1.Yes(Ks.Val.are_terms(vs)), +b: N.Below.env(x, fs, kf), k: Applies(x, n, t, u, vs, kf)) ->
  S.Step.right(Fl.Step.apply(Fs.Prog.blocks(p), t, g, xs, fs), p, x, n, q):
  match xs:
    case Fl.Val.nil{}:
      Re.ret.right(p, x, has, g, fs, u, kf, n, q, hf, dg, False{}, tu, b, Ev.same.gets(x, n, Cd.Step.ret(u, kf), Cd.Step.ret(u, kf), R.Hands(u, kf), {==}, (%Equal.sym(Cd.Val, Cd.Val.nil{}, vs, K1.some.inj(Cd.Val, Cd.Val.nil{}, vs, dx)) : Applies(x, n, t, u, _, kf); k)))
    case Fl.Val.con{Fl.Val.lab{+j}, Fl.Val.con{+a, +rest}}:
      +t8 = D.Val.den(R.Cx.env(x), rest)
      -t7 = Args(R.Cx.env(x), j, a, rest, vs)
      +t6 = Fl.Step.apply.rest(t, rest, fs)
      {\{Tuple: +y2 => \{Tuple: +zs3 => (-t10 = Ks.Val.are_terms(zs3); (+t4: Cd.Val = Cd.Val.con{Cd.Val.lab{j}, Cd.Val.con{y2, zs3}}; (+t3 = Cd.Step.apply.rest(t, zs3, kf); -t9 = Nat.add(Sp.Val.words(u, False{}), R.Hands(y2, t3)); \{Tuple: e0 => \{Tuple: +da => dr_c => (+dr = {dr_c : {t8 == Some{zs3} : Maybe<&2, Cd.Val>}}; (+e2 = {e0 : {vs == t4 : Cd.Val}}; +w2 = Sp.Val.words(u, False{}); +r3 = {(%e2 : K1.Yes(Ks.Val.are_terms(_)); ts) : K1.Yes(Bool.and(Ks.Val.is_term(y2), t10))}; +t5 = K1.and.l(Ks.Val.is_term(y2), t10, r3); +t1 = rest.below(rest, t, R.Cx.env(x), fs, zs3, kf, dr, K1.and.r(Ks.Val.is_term(y2), t10, r3), b); {\{True: _ => k2 => Ap.app.right(p, x, has, g, a, True{}, t6, u, y2, t3, n, q, hg, dg, da, t5, t1, k2); \{False: \{False: k2 => Ap.app.right(p, x, has, g, a, False{}, t6, u, y2, t3, n, q, hg, dg, da, t5, t1, k2); \{True: k2 => Ev.wait.right(p, x, Fl.Rt.app(), Cd.Code.app{False{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, a, y2, g, u, t6, t3, n, q, t9, Wa.app.waits(R.Cx.env(x)), {\{D.Env: _ => _ => {==}; \{}} : @E2: D.Env -> {D.Fn.gets(E2, Fl.Rt.app()) == D.Fit.terms{} : D.Fit}}(R.Cx.env(x)), da, dg, t5, tu, t1, k2); \{}}}; \{}}} : @dead2: Bool -> @t2: Bool -> @k2: N.Gets(x, n, Cd.Step.apply.if(R.Cx.defs(x), dead2, t2, u, y2, t3), 0n, t9) -> S.Step.right(Fl.Step.apply.if(dead2, t2, Fs.Prog.blocks(p), g, a, t6), p, x, n, q)}(Te.is_eq.quan(j), t, fewer.gets(x, n, Cd.Step.apply(R.Cx.defs(x), t, u, t4, kf), Nat.add(w2, R.Hands(t4, kf)), Nat.add(w2, R.Hands(y2, t3)), L.le.sum(w2, w2, R.Hands(y2, t3), R.Hands(t4, kf), K1.le.refl(w2), {\{Cd.Val.nil: L.le.up(2n, Nat.add(W.own(y2), Sp.Frames.words(kf))); \{Cd.Val.con: c12 => c22 => some.words(W.own(y2), W.own(Cd.Val.con{c12, c22}), Sp.Frames.words(kf)); \{Cd.Val.lab: i02 => none.words(W.own(y2), W.own(Cd.Val.lab{i02}), Sp.Frames.words(kf)); \{Cd.Val.rfl: none.words(W.own(y2), W.own(Cd.Val.rfl{}), Sp.Frames.words(kf)); \{Cd.Val.opq: none.words(W.own(y2), W.own(Cd.Val.opq{}), Sp.Frames.words(kf)); \{Cd.Val.tup: r2 => c12 => c22 => none.words(W.own(y2), W.own(Cd.Val.tup{r2, c12, c22}), Sp.Frames.words(kf)); \{Cd.Val.fun: d => f2 => us2 => none.words(W.own(y2), W.own(Cd.Val.fun{d, f2, us2}), Sp.Frames.words(kf)); \{Cd.Val.pap: i02 => d => us2 => none.words(W.own(y2), W.own(Cd.Val.pap{i02, d, us2}), Sp.Frames.words(kf)); \{Cd.Val.exp: f2 => us2 => none.words(W.own(y2), W.own(Cd.Val.exp{f2, us2}), Sp.Frames.words(kf)); \{}}}}}}}}}} : @zs2: Cd.Val -> W.Le(R.Hands(y2, Cd.Step.apply.rest(t, zs2, kf)), R.Hands(Cd.Val.con{Cd.Val.lab{j}, Cd.Val.con{y2, zs2}}, kf))}(zs3)), (%e2 : Applies(x, n, t, u, _, kf); k))))); \{}}; \{}}))); \{}}; \{}} : @h4: t7 -> S.Step.right(Fl.Step.apply(Fs.Prog.blocks(p), t, g, Te.con.lab(j, a, rest), fs), p, x, n, q)}({\{Tuple: y0 => \{Tuple: z0 => \{Tuple: e => \{Tuple: d2 => g3 => {\{Tuple: y => \{Tuple: zs => \{Tuple: f => g2 => (y, (zs, ((%f : {vs == Cd.Val.con{Cd.Val.lab{j}, _} : Cd.Val}; (%Equal.sym(Cd.Val, Cd.Val.lab{j}, y0, K1.some.inj(Cd.Val, Cd.Val.lab{j}, y0, d2)) : {vs == Cd.Val.con{_, z0} : Cd.Val}; e)), g2))); \{}}; \{}}; \{}} : @h2: Two(D.Val.den(R.Cx.env(x), a), t8, z0) -> t7}(Tn.con.look(D.Val.den(R.Cx.env(x), a), t8, z0, g3)); \{}}; \{}}; \{}}; \{}} : @h3: Two(Some{Cd.Val.lab{j}}, D.Val.den(R.Cx.env(x), Fl.Val.con{a, rest}), vs) -> t7}(Tn.con.look(Some{Cd.Val.lab{j}}, D.Val.den(R.Cx.env(x), Fl.Val.con{a, rest}), vs, dx)))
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
