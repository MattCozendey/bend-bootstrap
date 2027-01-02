# flat: the lists of K
# ====================
#
# A block that made a list itself knows its head and tail, and that it has a value. Else it
# looks at run time.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/val_kit.bend as Vk
import ../../Drive/proofs/val_spec.bend as V
# the law val.imm is filled in this file
import ../../Drive/proofs/val_imm.bend as Vi
import ../../Drive/proofs/step_kind.bend as Fo
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as Re
import ./run_code.bend as C
import ./run_shapes.bend as F
import ./run_flat.bend as Ff
import ./run_step_env.bend as Se
import ./run_step_kit.bend as Sk
import ./run_step_ends.bend as En
import ./run_step_op.bend as Op
import ./run_step_bind.bend as Bi
import ./run_step_apart.bend as Ap
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../Drive/proofs/terms.bend as Te
import ../../Select/proofs/terms.bend as Te2

# Values
# ------

def is_list(f: Fo.Form) -> Bool:
  match f:
    case Fo.Form.nil{}:
      True{}
    case Fo.Form.con{}:
      True{}
    case _:
      False{}

def is_con(f: Fo.Form) -> Bool:
  match f:
    case Fo.Form.con{}:
      True{}
    case _:
      False{}

# only a list is a list of terms
def list.no(y: Cd.Val, -G: Type, f: K1.No(is_list(Fo.form(y))), t: Bi.IsList(y)) -> G:
  match y:
    case Cd.Val.nil{}:
      K1.ft(G, f)
    case Cd.Val.con{_, _}:
      K1.ft(G, f)
    case Cd.Val.lab{_}:
      K1.ff(G, t)
    case Cd.Val.rfl{}:
      K1.ff(G, t)
    case Cd.Val.opq{}:
      K1.ff(G, t)
    case Cd.Val.tup{_, _, _}:
      K1.ff(G, t)
    case Cd.Val.fun{_, _, _}:
      K1.ff(G, t)
    case Cd.Val.exp{_, _}:
      K1.ff(G, t)
    case Cd.Val.pap{_, _, _}:
      K1.ff(G, t)

# a list is no value of a term
def term.no(y: Cd.Val, -G: Type, h: Bi.IsTerm(y), t: Bi.IsList(y)) -> G:
  match y:
    case Cd.Val.nil{}:
      K1.ff(G, h)
    case Cd.Val.con{_, _}:
      K1.ff(G, h)
    case Cd.Val.lab{_}:
      K1.ff(G, t)
    case Cd.Val.rfl{}:
      K1.ff(G, t)
    case Cd.Val.opq{}:
      K1.ff(G, t)
    case Cd.Val.tup{_, _, _}:
      K1.ff(G, t)
    case Cd.Val.fun{_, _, _}:
      K1.ff(G, t)
    case Cd.Val.exp{_, _}:
      K1.ff(G, t)
    case Cd.Val.pap{_, _, _}:
      K1.ff(G, t)

# or both are empty
def Lst(-u: Fl.Val, -E: D.Env, -y: Cd.Val) -> Data:
  K1.Alt(Sigma<&2, &2, Fl.Val, a => Sigma<&2, &2, Fl.Val, b => Sigma<&2, &2, Cd.Val, v => Sigma<&2, &2, Cd.Val, vs => K1.P4({u == Fl.Val.con{a, b} : Fl.Val}, {y == Cd.Val.con{v, vs} : Cd.Val}, R.Is(D.Val.den(E, a), v), R.Is(D.Val.den(E, b), vs))>>>>, K1.P2({u == Fl.Val.nil{} : Fl.Val}, {y == Cd.Val.nil{} : Cd.Val}))

def lists(u: Fl.Val, +E: D.Env, +y: Cd.Val, +d: R.Is(D.Val.den(E, u), y), t: Bi.IsList(y)) -> Lst(u, E, y):
  match u:
    case Fl.Val.nil{}:
      (False{}, ({==}, Equal.sym(Cd.Val, Cd.Val.nil{}, y, K1.some.inj(Cd.Val, Cd.Val.nil{}, y, d))))
    case Fl.Val.con{+a, +b}:
      Vk.con.use(D.Val.den(E, a), D.Val.den(E, b), z => Lst(u, E, z), y, d, v => vs => i => j => (True{}, (a, (b, (v, (vs, ({==}, ({==}, (i, j)))))))))
    case Fl.Val.lab{+k}:
      list.no(y, Lst(u, E, y), (%Fo.kind(u, E, y, d) : {is_list(Fo.form(y)) == is_list(_) : Bool}; {==}), t)
    case Fl.Val.rfl{}:
      list.no(y, Lst(u, E, y), (%Fo.kind(u, E, y, d) : {is_list(Fo.form(y)) == is_list(_) : Bool}; {==}), t)
    case Fl.Val.opq{}:
      list.no(y, Lst(u, E, y), (%Fo.kind(u, E, y, d) : {is_list(Fo.form(y)) == is_list(_) : Bool}; {==}), t)
    case Fl.Val.tup{+q, +a, +b}:
      list.no(y, Lst(u, E, y), (%Fo.kind(u, E, y, d) : {is_list(Fo.form(y)) == is_list(_) : Bool}; {==}), t)
    case Fl.Val.ctor{+k, +ws}:
      list.no(y, Lst(u, E, y), (%Fo.kind(u, E, y, d) : {is_list(Fo.form(y)) == is_list(_) : Bool}; {==}), t)
    case Fl.Val.nat{+n}:
      list.no(y, Lst(u, E, y), (%Fo.kind(u, E, y, d) : {is_list(Fo.form(y)) == is_list(_) : Bool}; {==}), t)
    case Fl.Val.u32{+w}:
      list.no(y, Lst(u, E, y), (%Fo.kind(u, E, y, d) : {is_list(Fo.form(y)) == is_list(_) : Bool}; {==}), t)
    case Fl.Val.word{+n, +w}:
      list.no(y, Lst(u, E, y), (%Fo.kind(u, E, y, d) : {is_list(Fo.form(y)) == is_list(_) : Bool}; {==}), t)
    case Fl.Val.odd{+k}:
      list.no(y, Lst(u, E, y), (%Fo.kind(u, E, y, d) : {is_list(Fo.form(y)) == is_list(_) : Bool}; {==}), t)
    case Fl.Val.fun{+f, +ws}:
      list.no(y, Lst(Fl.Val.fun{f, ws}, E, y), (%Fo.kind(Fl.Val.fun{f, ws}, E, y, d) : {is_list(Fo.form(y)) == is_list(_) : Bool}; {==}), t)
    case Fl.Val.exp{+f, +ws}:
      list.no(y, Lst(Fl.Val.exp{f, ws}, E, y), (%Fo.kind(Fl.Val.exp{f, ws}, E, y, d) : {is_list(Fo.form(y)) == is_list(_) : Bool}; {==}), t)

def fills.are(ls: List<&2, Ps.Lv>, i: Nat, xs: Cd.Val, -E: D.Env, -env: Fl.Val, +v: Cd.Val, +vs: Cd.Val, h: Re.Lvs.are(ls, E, env, xs), e: {Cd.Val.at(xs, i) == Some{Cd.Val.con{v, vs}} : Maybe<&2, Cd.Val>}) -> Re.Lvs.are(Ps.Lvs.fill(ls, i), E, env, xs):
  match ls i:
    case Nil{} _:
      h
    case Con{+l, +rest} 0n:
      -t1: Cd.Val = Cd.Val.con{v, vs}
      Se.con.use(xs, l, rest, E, env, z => (@e: {Cd.Val.at(z, 0n) == Some{t1} : Maybe<&2, Cd.Val>} -> Re.Lvs.are(Con{Ps.Lv.fill(l), rest}, E, env, z)), h, +y => ys => a => r => +e2 =>
        ((%Equal.sym(Cd.Val, y, t1, K1.some.inj(Cd.Val, y, t1, e2)) : Re.Lv.is(Ps.Lv.fill(l), E, env, _); {\{Ps.Lv.list: _ => \{Zero: h2 => h2; \{Succ: _ => h2 => h2; \{}}}; \{Ps.Lv.term: _ => h2 => h2; \{Ps.Lv.con: _ => _ => _ => h2 => h2; \{}}}} : @l2: Ps.Lv -> @h2: Re.Lv.is(l2, E, env, t1) -> Re.Lv.is(Ps.Lv.fill(l2), E, env, t1)}(l, (%K1.some.inj(Cd.Val, y, t1, e2) : Re.Lv.is(l, E, env, _); a))), r))(e)
    case Con{+l, +rest} 1n+(+j):
      Se.con.use(xs, l, rest, E, env, z => (@e: {Cd.Val.at(z, 1n+j) == Some{Cd.Val.con{v, vs}} : Maybe<&2, Cd.Val>} -> Re.Lvs.are(Con{l, Ps.Lvs.fill(rest, j)}, E, env, z)), h, y => ys => a => r => e2 => (a, fills.are(rest, j, ys, E, env, v, vs, r, e2)))(e)

# The instruction open
# --------------------

# there is code after it: the block made the list, or it has the list at run time
def Opens(l: Ps.Lv) -> Data:
  match l:
    case Ps.Lv.con{_, _, _}:
      Unit
    case Ps.Lv.list{Fl.Atom.loc{_}, _}:
      Unit
    case _:
      Empty

# no constant is a list with a value
def plain.form(v: Fl.Val, h: K1.Yes(Re.Imm.is_plain(v)), f: {Fo.Form.con{} == Fo.flow.form(v) : Fo.Form}) -> Empty:
  match v:
    case Fl.Val.lab{_}:
      K1.ft(Empty, (%f : {is_con(Fo.Form.con{}) == is_con(_) : Bool}; {==}))
    case Fl.Val.rfl{}:
      K1.ft(Empty, (%f : {is_con(Fo.Form.con{}) == is_con(_) : Bool}; {==}))
    case Fl.Val.opq{}:
      K1.ft(Empty, (%f : {is_con(Fo.Form.con{}) == is_con(_) : Bool}; {==}))
    case Fl.Val.tup{_, _, _}:
      K1.ff(Empty, h)
    case Fl.Val.ctor{_, _}:
      K1.ff(Empty, h)
    case Fl.Val.nat{_}:
      K1.ff(Empty, h)
    case Fl.Val.u32{_}:
      K1.ff(Empty, h)
    case Fl.Val.word{_, _}:
      K1.ff(Empty, h)
    case Fl.Val.odd{_}:
      K1.ff(Empty, h)
    case Fl.Val.fun{_, _}:
      K1.ft(Empty, (%f : {is_con(Fo.Form.con{}) == is_con(_) : Bool}; {==}))
    case Fl.Val.exp{_, _}:
      K1.ft(Empty, (%f : {is_con(Fo.Form.con{}) == is_con(_) : Bool}; {==}))
    case Fl.Val.nil{}:
      K1.ft(Empty, (%f : {is_con(Fo.Form.con{}) == is_con(_) : Bool}; {==}))
    case Fl.Val.con{_, _}:
      K1.ff(Empty, h)

def loc.of(a: Fl.Atom, +E: D.Env, -env: Fl.Val, +y: Cd.Val, -w: Cd.Val, -ws: Cd.Val, i: Re.At.is(a, E, env, y), e: {y == Cd.Val.con{w, ws} : Cd.Val}) -> Ap.Loc(a):
  match a i:
    case Fl.Atom.loc{_} _:
      Unit{}
    case Fl.Atom.imm{+v} Tuple{d, h}:
      plain.form(v, h, (%e : {Fo.form(_) == Fo.flow.form(v) : Fo.Form}; Fo.kind(v, E, y, V.val.imm(E, v, y, d))))

def opens.of(a: Fl.Atom, -n: Nat, h: Ap.Loc(a)) -> Opens(Ps.Lv.list{a, n}):
  match a:
    case Fl.Atom.loc{_}:
      Unit{}
    case Fl.Atom.imm{_}:
      h

# K's step, when the list has a head
def open.k(+a: Cd.Atom, +d: Cd.Code, -x: R.Cx, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, -y: Cd.Val, +v: Cd.Val, +vs: Cd.Val, st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.open{a, d}, xs, kf}) == Cd.Step.open(y, d, xs, kf) : Cd.Step}, e: {y == Cd.Val.con{v, vs} : Cd.Val}) ->
  {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.open{a, d}, xs, kf}) == Cd.Step.next{Cd.State{d, Cd.Val.append(xs, Te.con.con(v, vs)), kf}} : Cd.Step}:
  -t1 = Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.open{a, d}, xs, kf})
  %Ap.two.eq(xs, v, vs) : {t1 == Cd.Step.next{Cd.State{d, _, kf}} : Cd.Step}
  (%e : {t1 == Cd.Step.open(_, d, xs, kf) : Cd.Step}; st)

# the block opens the list b at run time. c2: the code after it
def open.run(+a: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +b: Fl.Atom, +r: Nat, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, le: K1.Yes(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.open{a, d}, xs, kf}} : Cd.Step}, +i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, +a1: Fl.Val, +b1: Fl.Val, +v: Cd.Val, +vs: Cd.Val, e2: {Fl.Atom.val(env, b) == Some{Fl.Val.con{a1, b1}} : Maybe<&2, Fl.Val>}, da: R.is.den(x, a1, v), db: R.is.den(x, b1, vs),
  t: K1.P2(Bi.IsTerm(v), K1.Yes(D.Val.is_long(K1.pred(r), vs))), st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.open{a, d}, xs, kf}) == Cd.Step.next{Cd.State{d, Cd.Val.append(xs, Te.con.con(v, vs)), kf}} : Cd.Step},
  k: @+env2: Fl.Val -> @here: C.Here(d, Ps.Lvs.append(ls, F.Open.levels(Ps.Lv.list{b, r}, n)), 2n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})) -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.open{b, c}), env, fs}):
  match t:
    case Tuple{tv, tl}:
      +env2 = {Te2.snoc.snoc(env, a1, b1) : Fl.Val}
      +h = {k(env2)(Bi.here.next(d, Ps.Lvs.append(ls, F.Open.levels(Ps.Lv.list{b, r}, n)), 2n+n, g, x, n0, env2, fs, m, Cd.State{Cd.Code.open{a, d}, xs, kf}, Cd.Val.append(xs, Te.con.con(v, vs)), kf, le, e, st,
        Ap.two.are(ls, Ps.Lv.list{Fl.Atom.loc{1n+n}, K1.pred(r)}, xs, v, vs, R.Cx.env(x), env, a1, b1, n, s, i, da, tv, (Op.last.is(Fl.Val.snoc(env, a1), b1, 1n+n, R.Cx.env(x), vs, Op.last.length(env, a1, n, s), db), tl)), Ap.two.length(env, a1, b1, n, s), b0)) :
          N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})}
      Sk.with.runs(c2, c => Fl.Code.open{b, c}, p, x, n0, q, env, fs, env2, fs, h,
        Sk.quiet(p, x, n0, q, Fl.State{Fl.Code.open{b, c2}, env, fs}, Fl.State{c2, env2, fs}, (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, b), Some{Fl.Val.con{a1, b1}}, e2) : {Fl.Step.with(_, v => Fl.Step.open(v, c2, env, fs)) == Fl.Step.next{Fl.State{c2, Te2.snoc.snoc(env, a1, b1), fs}} : Fl.Step}; {==}), {==}, h))

def open.cells(+a: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +b: Fl.Atom, +r: Nat, +p: Fs.Prog, +x: R.Cx, real: N.Real(x), +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, le: K1.Yes(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.open{a, d}, xs, kf}} : Cd.Step}, +i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, +u: Fl.Val, +e2: {Fl.Atom.val(env, b) == Some{u} : Maybe<&2, Fl.Val>}, ib: Re.At.is(b, R.Cx.env(x), env, y), lg: K1.Yes(D.Val.is_long(r, y)), +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.open{a, d}, xs, kf}) == Cd.Step.open(y, d, xs, kf) : Cd.Step}, h: Lst(u, R.Cx.env(x), y),
  k: @lo: Opens(Ps.Lv.list{b, r}) -> @+env2: Fl.Val -> @here: C.Here(d, Ps.Lvs.append(ls, F.Open.levels(Ps.Lv.list{b, r}, n)), 2n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})) -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.open{b, c}), env, fs}):
  match h:
    case Tuple{True{}, Tuple{+a1, Tuple{+b1, Tuple{+v, Tuple{+vs, Tuple{+eu, Tuple{+ey, Tuple{da, db}}}}}}}}:
      +t1 = Ks.Val.is_term(v)
      open.run(a, d, c2, b, r, p, x, ls, n, g, n0, q, env, fs, m, xs, kf, le, e, i, s, b0, y, a1, b1, v, vs, (%eu : {Fl.Atom.val(env, b) == Some{_} : Maybe<&2, Fl.Val>}; e2), da, db, By.nat(r, n2 => @+h2: K1.Yes(D.Val.is_long(n2, Cd.Val.con{v, vs})) -> K1.P2(Bi.IsTerm(v), K1.Yes(D.Val.is_long(K1.pred(n2), vs))), +h2 => (K1.and.l(t1, Ks.Val.are_terms(vs), h2), K1.and.r(t1, Ks.Val.are_terms(vs), h2)), +p2 => +h2 => (K1.and.l(t1, D.Val.is_long(p2, vs), h2), K1.and.r(t1, D.Val.is_long(p2, vs), h2)))((%ey : K1.Yes(D.Val.is_long(r, _)); lg)), open.k(a, d, x, xs, kf, y, v, vs, st, ey),
        k(opens.of(b, r, loc.of(b, R.Cx.env(x), env, y, v, vs, ib, ey))))
    case Tuple{False{}, Tuple{_, ey}}:
      K1.ft(N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.open{b, c}), env, fs}), (%ey : K1.No(R.Step.is_wrong(Cd.Step.open(_, d, xs, kf))); (%st : K1.No(R.Step.is_wrong(_)); Sk.step.fine(x, real, m, Cd.State{Cd.Code.open{a, d}, xs, kf}, e))))

def open.val(+a: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +b: Fl.Atom, +r: Nat, +p: Fs.Prog, +x: R.Cx, real: N.Real(x), +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, le: K1.Yes(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.open{a, d}, xs, kf}} : Cd.Step}, +i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, ib: Re.At.is(b, R.Cx.env(x), env, y), lg: K1.Yes(D.Val.is_long(r, y)), t: Bi.IsList(y), +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.open{a, d}, xs, kf}) == Cd.Step.open(y, d, xs, kf) : Cd.Step},
  h: Sigma<&2, &2, Fl.Val, u => K1.P2({Fl.Atom.val(env, b) == Some{u} : Maybe<&2, Fl.Val>}, R.is.den(x, u, y))>,
  k: @lo: Opens(Ps.Lv.list{b, r}) -> @+env2: Fl.Val -> @here: C.Here(d, Ps.Lvs.append(ls, F.Open.levels(Ps.Lv.list{b, r}, n)), 2n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})) -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.open{b, c}), env, fs}):
  match h:
    case Tuple{+u, Tuple{e2, d1}}:
      open.cells(a, d, c2, b, r, p, x, real, ls, n, g, n0, q, env, fs, m, xs, kf, le, e, i, s, b0, y, u, e2, ib, lg, st, lists(u, R.Cx.env(x), y, d1, t), k)

# the block made the list itself
def open.made(+a: Cd.Atom, +d: Cd.Code, -c2: Fl.Code, +j: Nat, +la: Ps.Lv, +lb: Ps.Lv, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, le: K1.Yes(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.open{a, d}, xs, kf}} : Cd.Step}, +i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.open{a, d}, xs, kf}) == Cd.Step.open(y, d, xs, kf) : Cd.Step},
  h: Sigma<&2, &2, Cd.Val, v => Sigma<&2, &2, Cd.Val, vs => K1.P3({y == Cd.Val.con{v, vs} : Cd.Val}, Re.Lv.is(la, R.Cx.env(x), env, v), Re.Lv.is(lb, R.Cx.env(x), env, vs))>>,
  k: @here: C.Here(d, Ps.Lvs.append(ls, [la, lb]), n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{c2, env, fs}):
  match h:
    case Tuple{+v, Tuple{+vs, Tuple{ey, Tuple{ia, ib}}}}:
      k(Bi.here.next(d, Ps.Lvs.append(ls, [la, lb]), n, g, x, n0, env, fs, m, Cd.State{Cd.Code.open{a, d}, xs, kf}, Cd.Val.append(xs, Te.con.con(v, vs)), kf, le, e, open.k(a, d, x, xs, kf, y, v, vs, st, ey),
        Se.append.are(ls, [la, lb], xs, Te.con.con(v, vs), R.Cx.env(x), env, i, (ia, (ib, Unit{}))), s, b0))

def open.at(l: Ps.Lv, body: List<&2, Ps.Lv> -> Nat -> Fl.Code, +a: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +x: R.Cx, real: N.Real(x), +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, le: K1.Yes(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.open{a, d}, xs, kf}} : Cd.Step}, +i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, t: Bi.IsList(y), +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.open{a, d}, xs, kf}) == Cd.Step.open(y, d, xs, kf) : Cd.Step}, h: Re.Lv.is(l, R.Cx.env(x), env, y),
  k: @lo: Opens(l) -> @+env2: Fl.Val -> @here: C.Here(d, Ps.Lvs.append(ls, F.Open.levels(l, n)), Ff.Open.count(l, n), g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{body(F.Open.levels(l, n))(Ff.Open.count(l, n)), env2, fs})) -> N.Runs(p, x, n0, q, Fl.State{C.Open.code(l, n, body), env, fs}):
  match l h:
    case Ps.Lv.con{+j, +la, +lb} Tuple{_, Tuple{_, w}}:
      open.made(a, d, body([la, lb])(n), j, la, lb, p, x, ls, n, g, n0, q, env, fs, m, xs, kf, le, e, i, s, b0, y, st, w, k(Unit{})(env))
    case Ps.Lv.list{+b, +r} Tuple{+ib, lg}:
      open.val(a, d, body([Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, K1.pred(r)}])(2n+n), b, r, p, x, real, ls, n, g, n0, q, env, fs, m, xs, kf, le, e, i, s, b0, y, ib, lg, t, st, Se.at.val(b, R.Cx.env(x), env, y, ib), k)
    case Ps.Lv.term{+b} Tuple{_, tt}:
      term.no(y, N.Runs(p, x, n0, q, Fl.State{C.Open.code(l, n, body), env, fs}), tt, t)

# The instruction more
# --------------------

# there is code for the way b: the list has a value (True), or it is empty
def Way(l: Ps.Lv, b: Bool) -> Data:
  match l b:
    case Ps.Lv.con{_, _, _} True{}:
      Unit
    case Ps.Lv.list{Fl.Atom.loc{_}, _} _:
      Unit
    case Ps.Lv.list{Fl.Atom.imm{_}, _} False{}:
      Unit
    case _ _:
      Empty

# K goes on where the list has a value, or where it is empty
def more.full(+a: Cd.Atom, +h1: Cd.Code, +m1: Cd.Code, -p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, -n: Nat, -g: Bool, +n0: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, le: K1.Yes(Nat.is_le(n0, m)),
  e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), -y: Cd.Val, e1: {R.val.defs(x, xs, a) == Some{y} : Maybe<&2, Cd.Val>}, st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}) == Cd.Step.more(y, h1, m1, xs, kf) : Cd.Step},
  +v: Cd.Val, +vs: Cd.Val, +ey: {y == Cd.Val.con{v, vs} : Cd.Val}) -> C.Here(h1, Ps.Atom.fill(ls, a), n, g, x, n0, env, fs):
  Bi.here.next(h1, Ps.Atom.fill(ls, a), n, g, x, n0, env, fs, m, Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}, xs, kf, le, e, (%ey : {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}) == Cd.Step.more(_, h1, m1, xs, kf) : Cd.Step}; st), {\{Cd.Atom.loc: +j => e2 => fills.are(ls, j, xs, R.Cx.env(x), env, v, vs, i, (%ey : {Cd.Val.at(xs, j) == Some{_} : Maybe<&2, Cd.Val>}; e2)); \{Cd.Atom.lab: _ => e2 => i; \{Cd.Atom.rfl: e2 => i; \{Cd.Atom.opq: e2 => i; \{Cd.Atom.nil: e2 => i; \{Cd.Atom.glo: _ => e2 => i; \{Cd.Atom.bad: e2 => i; \{}}}}}}}} : @a2: Cd.Atom -> @e2: {R.val.defs(x, xs, a2) == Some{y} : Maybe<&2, Cd.Val>} -> Re.Lvs.are(Ps.Atom.fill(ls, a2), R.Cx.env(x), env, xs)}(a, e1), s, b0)

def more.none(+a: Cd.Atom, +h1: Cd.Code, +m1: Cd.Code, -p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, -n: Nat, -g: Bool, +n0: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, le: K1.Yes(Nat.is_le(n0, m)),
  e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), -y: Cd.Val, st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}) == Cd.Step.more(y, h1, m1, xs, kf) : Cd.Step}, ey: {y == Cd.Val.nil{} : Cd.Val}) -> C.Here(m1, ls, n, g, x, n0, env, fs):
  Bi.here.next(m1, ls, n, g, x, n0, env, fs, m, Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}, xs, kf, le, e, (%ey : {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}) == Cd.Step.more(_, h1, m1, xs, kf) : Cd.Step}; st), i, s, b0)

def more.at(l: Ps.Lv, -F: Type, facts: F, +a: Cd.Atom, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, le: K1.Yes(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}} : Cd.Step}, +i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, +e1: {R.val.defs(x, xs, a) == Some{y} : Maybe<&2, Cd.Val>}, +ty: Bi.IsList(y), st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.more{a, h1, m1}, xs, kf}) == Cd.Step.more(y, h1, m1, xs, kf) : Cd.Step}, h: Re.Lv.is(l, R.Cx.env(x), env, y),
  kh: @facts: F -> @lo: Way(l, True{}) -> @here: C.Here(h1, Ps.Atom.fill(ls, a), n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env, fs}),
  km: @facts: F -> @lo: Way(l, False{}) -> @here: C.Here(m1, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{C.More.code(l, z => hc, z => mc), env, fs}):
  match l h:
    case Ps.Lv.con{_, _, _} Tuple{_, Tuple{_, Tuple{+v, Tuple{+vs, Tuple{ey, _}}}}}:
      kh(facts)(Unit{})(more.full(a, h1, m1, p, x, ls, n, g, n0, env, fs, m, xs, kf, le, e, i, s, b0, y, e1, st, v, vs, ey))
    case Ps.Lv.list{Fl.Atom.loc{+t}, _} Tuple{ib, _}:
      +t2: Fl.Atom = Fl.Atom.loc{t}
      -t1: Fl.State = Fl.State{Fl.Code.more{t2, hc, mc}, env, fs}
      {\{Tuple: +u => \{Tuple: +e2 => d1 => {\{Tuple: \{True: \{Tuple: _ => \{Tuple: _ => \{Tuple: v2 => \{Tuple: vs2 => \{Tuple: eu => \{Tuple: ey2 => _ => (+r = {kh(facts)(Unit{})(more.full(a, h1, m1, p, x, ls, n, g, n0, env, fs, m, xs, kf, le, e, i, s, b0, y, e1, st, v2, vs2, ey2)) : N.Runs(p, x, n0, q, Fl.State{hc, env, fs})}; Sk.or.first(hc, mc, ch2 => cm2 => Fl.Code.more{t2, ch2, cm2}, p, x, n0, q, env, fs, env, fs, r, Sk.quiet(p, x, n0, q, t1, Fl.State{hc, env, fs}, (%eu : {Fl.State.step(Fs.Prog.blocks(p), t1) == Fl.Step.more(_, hc, mc, env, fs) : Fl.Step}; (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, t2), Some{u}, e2) : {Fl.Step.with(_, v3 => Fl.Step.more(v3, hc, mc, env, fs)) == Fl.Step.more(u, hc, mc, env, fs) : Fl.Step}; {==})), {==}, r))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{False: \{Tuple: eu => ey2 => (+r = {km(facts)(Unit{})(more.none(a, h1, m1, p, x, ls, n, g, n0, env, fs, m, xs, kf, le, e, i, s, b0, y, st, ey2)) : N.Runs(p, x, n0, q, Fl.State{mc, env, fs})}; Sk.or.second(hc, mc, ch2 => cm2 => Fl.Code.more{t2, ch2, cm2}, p, x, n0, q, env, fs, env, fs, r, Sk.quiet(p, x, n0, q, t1, Fl.State{mc, env, fs}, (%eu : {Fl.State.step(Fs.Prog.blocks(p), t1) == Fl.Step.more(_, hc, mc, env, fs) : Fl.Step}; (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, t2), Some{u}, e2) : {Fl.Step.with(_, v3 => Fl.Step.more(v3, hc, mc, env, fs)) == Fl.Step.more(u, hc, mc, env, fs) : Fl.Step}; {==})), {==}, r))); \{}}; \{}}}; \{}} : @h2: Lst(u, R.Cx.env(x), y) -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch3 => cm3 => Fl.Code.more{t2, ch3, cm3}), env, fs})}(lists(u, R.Cx.env(x), y, d1, ty)); \{}}; \{}} : @h3: Sigma<&2, &2, Fl.Val, u2 => K1.P2({Fl.Atom.val(env, t2) == Some{u2} : Maybe<&2, Fl.Val>}, R.is.den(x, u2, y))> -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch => cm => Fl.Code.more{t2, ch, cm}), env, fs})}(Se.at.val(t2, R.Cx.env(x), env, y, ib))
    case Ps.Lv.list{Fl.Atom.imm{+v}, _} Tuple{ib, _}:
      match ib:
        case Tuple{+dv, pv}:
          {\{Tuple: \{False: \{Tuple: _ => ey22 => km(facts)(Unit{})(more.none(a, h1, m1, p, x, ls, n, g, n0, env, fs, m, xs, kf, le, e, i, s, b0, y, st, ey22)); \{}}; \{True: \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: eu2 => _ => K1.ff(N.Runs(p, x, n0, q, Fl.State{mc, env, fs}), (%eu2 : K1.Yes(Re.Imm.is_plain(_)); pv)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}}; \{}} : @c2: Lst(v, R.Cx.env(x), y) -> N.Runs(p, x, n0, q, Fl.State{mc, env, fs})}(lists(v, R.Cx.env(x), y, V.val.imm(R.Cx.env(x), v, y, dv), ty))
    case Ps.Lv.term{+b} Tuple{_, tt}:
      term.no(y, N.Runs(p, x, n0, q, Fl.State{C.More.code(l, z => hc, z => mc), env, fs}), tt, ty)

# LEMMA. The block does nothing: K leaves out values
def cut.right(+as: List<&2, Cd.Atom>, +d: Cd.Code, -c2: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +ss: List<&2, K.Sh>, +ea: {K.Atoms.shs(as, R.Cx.defs(x), Re.Lvs.shs(ls)) == Some{ss} : Maybe<&2, List<&2, K.Sh>>}, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  hr: C.Here(Cd.Code.cut{as, d}, ls, n, g, x, n0, env, fs), k: @here: C.Here(d, Ps.Atoms.lvs(ls, as), n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{c2, env, fs}):
  -t1 = N.Runs(p, x, n0, q, Fl.State{c2, env, fs})
  En.here.use(Cd.Code.cut{as, d}, ls, n, g, x, n0, env, fs, t1, hr, m => xs => kf => le => e => i => s => b0 =>
    {\{Tuple: +ys2 => \{Tuple: e2 => \{Tuple: q2 => i2 => k(Bi.here.next(d, Ps.Atoms.lvs(ls, as), n, g, x, n0, env, fs, m, Cd.State{Cd.Code.cut{as, d}, xs, kf}, ys2, kf, le, e, Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z => Cd.Step.with(z, vs => Te.next.State(d, vs, kf)), Cd.Atom.vals(R.Cx.defs(x), xs, as), Some{ys2}, e2), i2, s, b0)); \{}}; \{}}; \{}} : @h2: Se.Knowns(Ps.Atoms.lvs(ls, as), ss, Cd.Atom.vals(R.Cx.defs(x), xs, as), R.Cx.env(x), env) -> t1}(Se.atoms.known(as, ls, xs, R.Cx.env(x), env, ss, i, ea)))

# LEMMA. hc, mc: the code for a list with a value, and for the empty list
def more.right(-F: Type, facts: F, +a: Cd.Atom, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +sa: K.Sh, +ea: {K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls)) == Some{sa} : Maybe<&2, K.Sh>}, +ka: K1.Yes(K.Sh.is_list(Some{sa})), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  hr: C.Here(Cd.Code.more{a, h1, m1}, ls, n, g, x, n0, env, fs),
  kh: @facts: F -> @lo: Way(Ps.Atom.lv(ls, a), True{}) -> @here: C.Here(h1, Ps.Atom.fill(ls, a), n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env, fs}),
  km: @facts: F -> @lo: Way(Ps.Atom.lv(ls, a), False{}) -> @here: C.Here(m1, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{C.More.code(Ps.Atom.lv(ls, a), z => hc, z => mc), env, fs}):
  En.here.use(Cd.Code.more{a, h1, m1}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{C.More.code(Ps.Atom.lv(ls, a), z => hc, z => mc), env, fs}), hr, m => xs => kf => le => e => i => s => b0 =>
    Bi.known.use(Ps.Atom.lv(ls, a), sa, Cd.Atom.val(R.Cx.defs(x), xs, a), R.Cx.env(x), env, N.Runs(p, x, n0, q, Fl.State{C.More.code(Ps.Atom.lv(ls, a), z => hc, z => mc), env, fs}), Se.atom.known(a, ls, xs, R.Cx.env(x), env, sa, i, ea), y => e1 => q1 => i1 =>
      more.at(Ps.Atom.lv(ls, a), F, facts, a, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, xs, kf, le, e, i, s, b0, y, e1, Se.level.list(Ps.Atom.lv(ls, a), R.Cx.env(x), env, y, sa, q1, ka, i1),
        Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z => Cd.Step.with(z, w => Cd.Step.more(w, h1, m1, xs, kf)), Cd.Atom.val(R.Cx.defs(x), xs, a), Some{y}, e1), i1, kh, km)))

# LEMMA. body: the code after the instruction, for the levels of the head and the tail
def open.right(body: List<&2, Ps.Lv> -> Nat -> Fl.Code, +a: Cd.Atom, +d: Cd.Code, +p: Fs.Prog, +x: R.Cx, real: N.Real(x), +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +sa: K.Sh, +ea: {K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls)) == Some{sa} : Maybe<&2, K.Sh>}, +ka: K1.Yes(K.Sh.is_list(Some{sa})),
  +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, hr: C.Here(Cd.Code.open{a, d}, ls, n, g, x, n0, env, fs), k: @lo: Opens(Ps.Atom.lv(ls, a)) -> @+env2: Fl.Val -> @here: C.Here(d, Ps.Lvs.append(ls, F.Open.levels(Ps.Atom.lv(ls, a), n)), Ff.Open.count(Ps.Atom.lv(ls, a), n), g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{body(F.Open.levels(Ps.Atom.lv(ls, a), n))(Ff.Open.count(Ps.Atom.lv(ls, a), n)), env2, fs})) -> N.Runs(p, x, n0, q, Fl.State{C.Open.code(Ps.Atom.lv(ls, a), n, body), env, fs}):
  En.here.use(Cd.Code.open{a, d}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{C.Open.code(Ps.Atom.lv(ls, a), n, body), env, fs}), hr, m => xs => kf => le => e => i => s => b0 =>
    Bi.known.use(Ps.Atom.lv(ls, a), sa, Cd.Atom.val(R.Cx.defs(x), xs, a), R.Cx.env(x), env, N.Runs(p, x, n0, q, Fl.State{C.Open.code(Ps.Atom.lv(ls, a), n, body), env, fs}), Se.atom.known(a, ls, xs, R.Cx.env(x), env, sa, i, ea), y => e1 => q1 => i1 =>
      open.at(Ps.Atom.lv(ls, a), body, a, d, p, x, real, ls, n, g, n0, q, env, fs, m, xs, kf, le, e, i, s, b0, y, Se.level.list(Ps.Atom.lv(ls, a), R.Cx.env(x), env, y, sa, q1, ka, i1),
        Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z => Cd.Step.with(z, w => Cd.Step.open(w, d, xs, kf)), Cd.Atom.val(R.Cx.defs(x), xs, a), Some{y}, e1), i1, k)))
