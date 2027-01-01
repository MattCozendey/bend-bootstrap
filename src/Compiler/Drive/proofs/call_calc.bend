# Calls: a call that is arithmetic
# ================================
#
# What Dr.St.arith does with a call of a def that is arithmetic is right: it gives a name
# to the result, or builds a name first, or tests one.

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/proofs/kit.bend as K
import ../../Naive/proofs/nodes.bend as N
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ../../Prims/impl.bend as Pm
import ../../Prims/spec.bend as Ps
import ../../Build/impl.bend as Bd
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_names.bend as Tn
import ./act_spec.bend as A
import ./val_spec.bend as V
import ./code_kit.bend as Ki
import ./code_st.bend as St
import ./code_sym.bend as Sy
import ./code_act.bend as Ac
import ./val_num.bend as Vn
import ./call_num.bend as Nu
import ./call_prim.bend as Pr
import ./call_arith.bend as Ar
import ./call_held.bend as He
import ./call_take.bend as Ta
import ./call_words.bend as Wo
import ./call_does.bend as Do
import ./call_fit.bend as Fi
import ./call_form.bend as Cf
import ./call_ret.bend as Re
import ./call_state.bend as Cs
import ../../../Shared/proofs/nums.bend as Nms

# All arguments
# -------------

# what f says of the symbols ss, which stand for vs
def Fitted(f: Dr.Fit, -ts: List<&2, Nt.Num>, +ss: List<&2, Dr.Sym>, +t: Dr.Tab, -x: R.Cx, -r: D.Rho(), -vs: Cd.Val) -> Data:
  match f:
    case Dr.Fit.ok{}:
      Sigma<&2, &2, List<&2, Nt.Number>, zs => R.P3(R.True(Nu.Kinds(ts, zs)), Cf.Nums(t, ss, x, r, zs), {vs == Cf.vals(zs) : Cd.Val})>
    case Dr.Fit.no{}:
      Unit
    case Dr.Fit.miss{i}:
      R.Named(r, i)
    case Dr.Fit.ask{i, _, a}:
      Fi.Asks(t, i, a, x, r)

def fits.con(g: Dr.Fit, +u: Nt.Num, +ts: List<&2, Nt.Num>, +s: Dr.Sym, +ss: List<&2, Dr.Sym>, +t: Dr.Tab, -x: R.Cx, -r: D.Rho(), +v: Cd.Val, +ys: Cd.Val, d: R.Is(D.Sym.den(R.Cx.defs(x), r, s), v),
  h: Sigma<&2, &2, Nt.Number, z => R.P3({v == D.K.num(z) : Cd.Val}, Vn.Of(z, u), Do.Lit(Dr.Tab.look(t, s), z))>, k: Fitted(g, ts, ss, t, x, r, ys)) -> Fitted(g, Con{u, ts}, Con{s, ss}, t, x, r, Cd.Val.con{v, ys}):
  match g:
    case Dr.Fit.ok{}:
      (+z, p) = h
      (+q, p2) = p
      (+c, l) = p2
      (+zs, k1) = k
      (ks, k2) = k1
      (ns, e) = k2
      (Con{z, zs}, (K.and.i(Nt.Num.is_eq(Nt.Num.of(z), u), Nu.Kinds(ts, zs), c, ks), ((((%q : R.Is(D.Sym.den(R.Cx.defs(x), r, s), _); d), l), ns),
        (%Equal.sym(Cd.Val, v, D.K.num(z), q) : {Cd.Val.con{_, ys} == Cf.vals(Con{z, zs}) : Cd.Val}; Equal.cong(Cd.Val, Cd.Val, w => Cd.Val.con{D.K.num(z), w}, ys, Cf.vals(zs), e)))))
    case Dr.Fit.no{}:
      Unit{}
    case Dr.Fit.miss{_}:
      k
    case Dr.Fit.ask{_, _, _}:
      k

def fits.then(f: Dr.Fit, +g: Dr.Fit, +u: Nt.Num, +ts: List<&2, Nt.Num>, +s: Dr.Sym, +ss: List<&2, Dr.Sym>, +t: Dr.Tab, -x: R.Cx, -r: D.Rho(), +v: Cd.Val, +ys: Cd.Val, d: R.Is(D.Sym.den(R.Cx.defs(x), r, s), v),
  h: Fi.One(f, Dr.Tab.look(t, s), t, u, x, r, v), k: Fitted(g, ts, ss, t, x, r, ys)) -> Fitted(Dr.Fit.then(f, z => g), Con{u, ts}, Con{s, ss}, t, x, r, Cd.Val.con{v, ys}):
  match f:
    case Dr.Fit.ok{}:
      fits.con(g, u, ts, s, ss, t, x, r, v, ys, d, h, k)
    case Dr.Fit.no{}:
      Unit{}
    case Dr.Fit.miss{_}:
      h
    case Dr.Fit.ask{_, _, _}:
      h

# K held w words, and the values of vs are among them
def fits.ok(ts: List<&2, Nt.Num>, ss: List<&2, Dr.Sym>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +vs: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), vs), +w: Nat, +ev: R.Ever(x, w), +l: Ki.Le(Wo.all(vs), w)) ->
  Fitted(Dr.Args.fit(ts, ss, t), ts, ss, t, x, r, vs):
  match ts ss:
    case Nil{} Nil{}:
      Sy.is.use(Cd.Val.nil{}, z => Fitted(Dr.Fit.ok{}, Nil{}, Nil{}, t, x, r, z), vs, d, (Nil{}, ({==}, (Unit{}, {==}))))
    case Con{+u, +ts2} Con{+s, +ss2}:
      Sy.con.use(D.Sym.den(R.Cx.defs(x), r, s), D.Syms.den(R.Cx.defs(x), r, ss2), z => @+l: Ki.Le(Wo.all(z), w) -> Fitted(Dr.Args.fit(Con{u, ts2}, Con{s, ss2}, t), Con{u, ts2}, Con{s, ss2}, t, x, r, z), vs, d,
        v => ys => dv => dy => l => fits.then(Dr.Look.fit(Dr.Tab.look(t, s), u), Dr.Args.fit(ts2, ss2, t), u, ts2, s, ss2, t, x, r, v, ys, dv,
          Fi.one.fit(Dr.Tab.look(t, s), s, t, u, x, env, r, v, T.look.ok(t, x, env, r, h, s, v, dv), {==}, (w, (ev, Ki.le.trans(Wo.one(v), Wo.all(Cd.Val.con{v, ys}), w, Wo.all.first(v, ys), l)))),
          fits.ok(ts2, ss2, t, x, env, r, h, ys, dy, w, ev, Ki.le.trans(Wo.all(ys), Wo.all(Cd.Val.con{v, ys}), w, Wo.all.rest(v, ys), l))))(l)
    case Nil{} Con{_, _}:
      Unit{}
    case Con{_, _} Nil{}:
      Unit{}

# A test of a number
# ------------------

# the value v of a name at a, as the program has it
def At(-a: Fl.Atom, -x: R.Cx, -env: Fl.Val, -v: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, w => R.P2({Fl.Atom.val(env, a) == Some{w} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), w), v))>

def built.at(a: Fl.Atom, +nd: Dr.Node, +x: R.Cx, +env: Fl.Val, +v: Cd.Val, h: R.Built(Some{a}, nd, R.Cx.env(x), env, v)) -> At(a, x, env, v):
  match a:
    case Fl.Atom.loc{+j}:
      Tn.vals.at(Fl.Val.at(env, j), R.Cx.env(x), v, h)
    case Fl.Atom.imm{+w}:
      (w, ({==}, Tn.imm.den(R.Node.is_closure(nd), R.Cx.env(x), w, v, h)))

# a test says that the value v at a is a number
def num.sorted(-a: Fl.Atom, +x: R.Cx, +i: Nat, -env: Fl.Val, +v: Cd.Val, +u: Nt.Num, +w: Fl.Val, +e: {Fl.Atom.val(env, a) == Some{w} : Maybe<&2, Fl.Val>}, +d: R.Is(D.Val.den(R.Cx.env(x), w), v),
  +g: Do.Big(v, x), h: Sigma<&2, &2, Nt.Number, z => R.P2({w == Fl.Number.val(z) : Fl.Val}, Vn.Of(z, u))>) -> R.Sorted(Dr.Sort.num{u}, Some{a}, x, i, env, v):
  (+z, p) = h
  (+q, k) = p
  +vz = {Ki.some.one(Cd.Val, D.Val.den(R.Cx.env(x), w), v, D.K.num(z), d, (%Equal.sym(Fl.Val, w, Fl.Number.val(z), q) : R.Is(D.Val.den(R.Cx.env(x), _), D.K.num(z)); V.val.number(R.Cx.env(x), z))) : {v == D.K.num(z) : Cd.Val}}
  (z, (vz, (k, ((%q : {Fl.Atom.val(env, a) == Some{_} : Maybe<&2, Fl.Val>}; e), Do.few.ok(z, x, i, (%vz : Do.Big(_, x); g))))))

# the entry of its name
def num.ent(-a: Fl.Atom, -nd: Dr.Node, -so: Dr.Sort, -up: Maybe<&2, Nat>, +x: R.Cx, +i: Nat, -env: Fl.Val, -r: D.Rho(), +v: Cd.Val, +u: Nt.Num, +w: Fl.Val, e: {Fl.Atom.val(env, a) == Some{w} : Maybe<&2, Fl.Val>}, d: R.Is(D.Val.den(R.Cx.env(x), w), v),
  b: R.True(Fl.Val.is_num(u, w)), g: Do.Big(v, x), h: R.EntOk(Dr.Ent{Some{a}, nd, so, up}, x, i, env, r, v)) -> R.EntOk(Dr.Ent{Some{a}, nd, Dr.Sort.num{u}, up}, x, i, env, r, v):
  (c, h1) = h
  (bu, h2) = h1
  (kn, h3) = h2
  (_, h4) = h3
  (c, (bu, (kn, (num.sorted(a, x, i, env, v, u, w, e, d, g, Vn.is_num.val(u, w, b)), h4))))

def guard.if(b: Bool, +u: Nt.Num, +w: Fl.Val, +a: Fl.Atom, +nd: Dr.Node, +so: Dr.Sort, +up: Maybe<&2, Nat>, +i: Nat, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n),
  +v: Cd.Val, +q: R.Is(D.Rho.at(r, i), v), e: {Fl.Atom.val(env, a) == Some{w} : Maybe<&2, Fl.Val>}, d: R.Is(D.Val.den(R.Cx.env(x), w), v), g: Do.Big(v, x), k: R.EntOk(Dr.Ent{Some{a}, nd, so, up}, x, i, env, r, v), c: {Fl.Val.is_num(u, w) == b : Bool}) ->
  R.Data.if(b, R.Right(Dr.St.names(Dr.St{run, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent{Some{a}, nd, Dr.Sort.num{u}, up})), x, env), Unit):
  match b:
    case True{}:
      +t2 = Dr.Tab.set(t, i, Dr.Ent{Some{a}, nd, Dr.Sort.num{u}, up})
      (r, (n, T.st.names(Dr.St{run, fs, t, o}, x, env, r, n, h, t2, env, r, St.grown.refl(r),
        T.tab.set(t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n, h), i, Dr.Ent{Some{a}, nd, Dr.Sort.num{u}, up}, v, q, num.ent(a, nd, so, up, x, i, env, r, v, u, w, e, d, c, g, k)))))
    case False{}:
      Unit{}

def ent.built(-at: Maybe<&2, Fl.Atom>, -nd: Dr.Node, -so: Dr.Sort, -up: Maybe<&2, Nat>, -x: R.Cx, -i: Nat, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, h: R.EntOk(Dr.Ent{at, nd, so, up}, x, i, env, r, v)) -> R.Built(at, nd, R.Cx.env(x), env, v):
  (_, h1) = h
  (b, _) = h1
  b

# the value of a name is no list
def ent.term(e0: Dr.Ent, -x: R.Cx, -i: Nat, -env: Fl.Val, -r: D.Rho(), +v: Cd.Val, h: R.EntOk(e0, x, i, env, r, v)) -> R.True(Ks.Val.is_term(v)):
  match e0:
    case Dr.Ent{_, _, _, _}:
      (c, _) = h
      Tn.clean.term(v, c)

# the program tests whether the name i, whose entry is e0, is a number of the kind u
def guard.ent(e0: Dr.Ent, +i: Nat, +u: Nt.Num, +a: Fl.Atom, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n),
  +v: Cd.Val, +q: R.Is(D.Rho.at(r, i), v), +qa: {Ac.Ent.at(e0) == Some{a} : Maybe<&2, Fl.Atom>}, +g: Do.Big(v, x), k: R.EntOk(e0, x, i, env, r, v)) ->
  R.Guard.is(Fl.Atom.val(env, a), u, x, env, Dr.St.names(Dr.St{run, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent.num(e0, u)))):
  match e0:
    case Dr.Ent{+at, +nd, +so, +up}:
      +k2 = {(%qa : R.EntOk(Dr.Ent{_, nd, so, up}, x, i, env, r, v); k) : R.EntOk(Dr.Ent{Some{a}, nd, so, up}, x, i, env, r, v)}
      %Equal.sym(Maybe<&2, Fl.Atom>, at, Some{a}, qa) : R.Guard.is(Fl.Atom.val(env, a), u, x, env, Dr.St.names(Dr.St{run, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent{_, nd, Dr.Sort.num{u}, up})))
      Ki.sig.use(Fl.Val, w => R.P2({Fl.Atom.val(env, a) == Some{w} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), w), v)),
        R.Guard.is(Fl.Atom.val(env, a), u, x, env, Dr.St.names(Dr.St{run, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent{Some{a}, nd, Dr.Sort.num{u}, up}))),
        built.at(a, nd, x, env, v, ent.built(Some{a}, nd, so, up, x, i, env, r, v, k2)),
        w => p => Ki.p2.use({Fl.Atom.val(env, a) == Some{w} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), w), v),
          R.Guard.is(Fl.Atom.val(env, a), u, x, env, Dr.St.names(Dr.St{run, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent{Some{a}, nd, Dr.Sort.num{u}, up}))), p,
          e => d => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{w}, e) : R.Guard.is(_, u, x, env, Dr.St.names(Dr.St{run, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent{Some{a}, nd, Dr.Sort.num{u}, up})));
            (Equal.trans(Bool, Fl.Val.is_term(w), Ks.Val.is_term(v), True{}, V.val.term(R.Cx.env(x), w, v, d), ent.term(Dr.Ent{Some{a}, nd, so, up}, x, i, env, r, v, k2)),
              guard.if(Fl.Val.is_num(u, w), u, w, a, nd, so, up, i, run, fs, t, o, x, env, r, n, h, v, q, e, d, g, k2, {==})))))

# the way of a test of a number: s1 when it is one, s2 when not
def pick.num(c: Bool, -x: R.Cx, +env: Fl.Val, -s1: Dr.St, -s2: Dr.St, d: R.Data.if(c, R.Right(s1, x, env), Unit), no: R.Right(s2, x, env)) -> R.Way.is(R.Way.pick(c, env), x, env, s1, s2):
  match c:
    case True{}:
      d
    case False{}:
      no

def fork.num(v: Maybe<&2, Fl.Val>, +u: Nt.Num, +env: Fl.Val, -x: R.Cx, -s1: Dr.St, -s2: Dr.St, g: R.Guard.is(v, u, x, env, s1), no: R.Right(s2, x, env)) ->
  R.Way.is(R.Way.if(Fl.Val.is_term(Maybe.default(&2, Fl.Val, v, Fl.Val.nil{})), R.Way.num(v, u, env)), x, env, s1, s2):
  match v:
    case Some{+w}:
      (+c, d) = g
      %Equal.sym(Bool, Fl.Val.is_term(w), True{}, c) : R.Way.is(R.Way.if(_, R.Way.num(Some{w}, u, env)), x, env, s1, s2)
      pick.num(Fl.Val.is_num(u, w), x, env, s1, s2, d, no)
    case None{}:
      Empty.absurd(R.Way.is(R.Way.if(Fl.Val.is_term(Fl.Val.nil{}), R.Way.num(None{}, u, env)), x, env, s1, s2), g)

def ask.if(b: Bool, +i: Nat, +u: Nt.Num, +a: Fl.Atom, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n), k: Fi.Asks(t, i, a, x, r),
  e: {Dr.Mode.has_plain(o) == b : Bool}) -> A.Maybe.right(Dr.St.arith.ask(b, Dr.St.names(Dr.St{run, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent.num(Dr.Tab.at(t, i), u))), i, u, a, Dr.St{run, fs, t, o}), x, env):
  match b:
    case True{}:
      (+v, p) = k
      (+q, p2) = p
      (qa, g) = p2
      St.ok.use(run, fs, t, o, x, env, r, n, R.Act.is(Dr.Act.guard{u, a, Dr.St.names(Dr.St{run, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent.num(Dr.Tab.at(t, i), u)))}, x, env), h,
        tb => _ => _ => _ => _ => pl => (Equal.trans(Bool, R.Cx.plain(x), Dr.Mode.has_plain(o), True{}, Equal.sym(Bool, Dr.Mode.has_plain(o), R.Cx.plain(x), pl), e),
          guard.ent(Dr.Tab.at(t, i), i, u, a, run, fs, t, o, x, env, r, n, h, v, q, qa, g, T.tab.at(t, x, env, r, tb, i, v, q))))
    case False{}:
      (+v, p) = k
      (+q, p2) = p
      (qa, g) = p2
      fork.num(Fl.Atom.val(env, a), u, env, x, Dr.St.names(Dr.St{run, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent.num(Dr.Tab.at(t, i), u))), Dr.St.stay(Dr.St{run, fs, t, o}),
        guard.ent(Dr.Tab.at(t, i), i, u, a, run, fs, t, o, x, env, r, n, h, v, q, qa, g, T.tab.at(t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n, h), i, v, q)),
        (r, (n, Cs.stay.ok(Dr.St{run, fs, t, o}, x, env, r, n, h))))

# The operation
# -------------

# K gives the value of the operation d for the numbers zs to the frames gs
def Runs(+d: Fc.Does, +zs: List<&2, Nt.Number>, -x: R.Cx, -n: Nat, +gs: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Cd.Val, w => R.P2({Nu.Does.args(d, zs) == Some{w} : Maybe<&2, Cd.Val>}, He.Gave(x, n, w, gs))>

def named.ok(ts: List<&2, Nt.Num>, ss: List<&2, Dr.Sym>, zs: List<&2, Nt.Number>, +d: Fc.Does, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n),
  k: R.True(Nu.Kinds(ts, zs)), ns: Cf.Nums(t, ss, x, r, zs), +w: Cd.Val, e: {Nu.Does.args(d, zs) == Some{w} : Maybe<&2, Cd.Val>}, +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +g: He.Gave(x, n, w, gs)) ->
  A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Args.named(d, t, ts, ss)), x, env):
  match ts ss zs:
    case Con{+u, +ts2} Con{+s1, Nil{}} Con{+z1, Nil{}}:
      (+n1, _) = ns
      Re.ret.ok(Dr.Does.named(d, t, u, s1, s1), run, fs, t, o, x, env, r, n, h, w,
        Do.does.ok(d, t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n, h), u, s1, s1, z1, z1, n1, n1, K.and.l(Nt.Num.is_eq(Nt.Num.of(z1), u), Nu.Kinds(ts2, Nil{}), k), w, e, Re.big.gave(x, n, w, gs, g)), gs, a, g)
    case Con{+u, +ts2} Con{+s1, Con{+s2, Nil{}}} Con{+z1, Con{+z2, Nil{}}}:
      (n1, ns2) = ns
      (n2, _) = ns2
      Re.ret.ok(Dr.Does.named(d, t, u, s1, s2), run, fs, t, o, x, env, r, n, h, w,
        Do.does.ok(d, t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n, h), u, s1, s2, z1, z2, n1, n2, K.and.l(Nt.Num.is_eq(Nt.Num.of(z1), u), Nu.Kinds(ts2, [z2]), k), w, e, Re.big.gave(x, n, w, gs, g)), gs, a, g)
    case Nil{} _ _:
      Unit{}
    case Con{_, _} Nil{} _:
      Unit{}
    case Con{_, _} Con{_, Con{_, Con{_, _}}} _:
      Unit{}
    case Con{+u, +ts2} Con{+s1, Nil{}} Nil{}:
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Args.named(d, t, Con{u, ts2}, [s1])), x, env), ns)
    case Con{+u, +ts2} Con{+s1, Nil{}} Con{_, Con{_, _}}:
      (_, ns2) = ns
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Args.named(d, t, Con{u, ts2}, [s1])), x, env), ns2)
    case Con{+u, +ts2} Con{+s1, Con{+s2, Nil{}}} Nil{}:
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Args.named(d, t, Con{u, ts2}, [s1, s2])), x, env), ns)
    case Con{+u, +ts2} Con{+s1, Con{+s2, Nil{}}} Con{_, Nil{}}:
      (_, ns2) = ns
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Args.named(d, t, Con{u, ts2}, [s1, s2])), x, env), ns2)
    case Con{+u, +ts2} Con{+s1, Con{+s2, Nil{}}} Con{_, Con{_, Con{_, _}}}:
      (_, ns2) = ns
      (_, ns3) = ns2
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Args.named(d, t, Con{u, ts2}, [s1, s2])), x, env), ns3)

# the operation d on the symbols ss, which stand for vs
def of.ok(f: Dr.Fit, +d: Fc.Does, +ts: List<&2, Nt.Num>, +ss: List<&2, Dr.Sym>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n), -vs: Cd.Val,
  k: Fitted(f, ts, ss, t, x, r, vs), +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), kc: @+zs: List<&2, Nt.Number> -> @+q: R.True(Nu.Kinds(ts, zs)) -> @+e: {vs == Cf.vals(zs) : Cd.Val} -> Runs(d, zs, x, n, gs)) ->
  A.Maybe.right(Dr.St.arith.of(f, d, ts, ss, Dr.St{run, fs, t, o}), x, env):
  match f:
    case Dr.Fit.ok{}:
      (+zs, k1) = k
      (+ks, k2) = k1
      (+ns, ez) = k2
      Ki.sig.use(Cd.Val, w => R.P2({Nu.Does.args(d, zs) == Some{w} : Maybe<&2, Cd.Val>}, He.Gave(x, n, w, gs)), A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Args.named(d, t, ts, ss)), x, env), kc(zs, ks, ez),
        w => p => Ki.p2.use({Nu.Does.args(d, zs) == Some{w} : Maybe<&2, Cd.Val>}, He.Gave(x, n, w, gs), A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Args.named(d, t, ts, ss)), x, env), p,
          e => g => named.ok(ts, ss, zs, d, run, fs, t, o, x, env, r, n, h, ks, ns, w, e, gs, a, g)))
    case Dr.Fit.no{}:
      Unit{}
    case Dr.Fit.miss{+i}:
      Ac.task.act(Dr.St{run, fs, t, o}, x, env, r, n, h, i, k)
    case Dr.Fit.ask{+i, +u, +b}:
      ask.if(Dr.Mode.has_plain(o), i, u, b, run, fs, t, o, x, env, r, n, h, k, {==})

def word.ok(small: Bool, +d: Fc.Does, +ts: List<&2, Nt.Num>, +ss: List<&2, Dr.Sym>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n), +vs: Cd.Val,
  dv: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), vs), +w: Nat, +ev: R.Ever(x, w), +l: Ki.Le(Wo.all(vs), w), +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs),
  kc: @+zs: List<&2, Nt.Number> -> @+q: R.True(Nu.Kinds(ts, zs)) -> @+e: {vs == Cf.vals(zs) : Cd.Val} -> Runs(d, zs, x, n, gs)) -> A.Maybe.right(Dr.St.arith.word(small, ts, d, ss, Dr.St{run, fs, t, o}), x, env):
  match small:
    case True{}:
      of.ok(Dr.Args.fit(ts, ss, t), d, ts, ss, run, fs, t, o, x, env, r, n, h, vs, fits.ok(ts, ss, t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n, h), vs, dv, w, ev, l), gs, a, kc)
    case False{}:
      Unit{}

# Calls with constant arguments
# -----------------------------

# the form g on the symbols ys, which stand for ws. cl: what the shape promises
def form.ok(f: Dr.Fit, +ps: List<&2, Fc.Par>, +g: Fc.Form, +ys: List<&2, Dr.Sym>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n), -ws: Cd.Val, k0: Fitted(f, Fc.Pars.nums(ps), ys, t, x, r, ws), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, at: Cf.At(ps, ws, x, n, k, gs),
  cl: Cf.Claim(Some{Fc.Shape{ps, g}}, run, fs, t, o, x, env, r, n, k, gs)) -> A.Maybe.right(Dr.St.form.of(f, g, ys, Dr.St{run, fs, t, o}), x, env):
  match f:
    case Dr.Fit.ok{}:
      (+zs, k1) = k0
      (kz, k2) = k1
      (ns, ez) = k2
      cl(ys, zs, kz, ns, (%ez : Cf.At(ps, _, x, n, k, gs); at))
    case Dr.Fit.no{}:
      Unit{}
    case Dr.Fit.miss{+i}:
      Ac.task.act(Dr.St{run, fs, t, o}, x, env, r, n, h, i, k0)
    case Dr.Fit.ask{+i, +u, +b}:
      ask.if(Dr.Mode.has_plain(o), i, u, b, run, fs, t, o, x, env, r, n, h, k0, {==})

def seen.ok(+ps: List<&2, Fc.Par>, +g: Fc.Form, +ys: List<&2, Dr.Sym>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n), +vs: Cd.Val, +w: Nat, +ev: R.Ever(x, w), +l: Ki.Le(Wo.all(vs), w), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +e: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Cf.alive(vs), gs) : Cd.Step},
  h1: Cf.Seen(ps, ys, x, r, vs), cl: Cf.Claim(Some{Fc.Shape{ps, g}}, run, fs, t, o, x, env, r, n, k, gs)) -> A.Maybe.right(Dr.St.form.of(Dr.Args.fit(Fc.Pars.nums(ps), ys, t), g, ys, Dr.St{run, fs, t, o}), x, env):
  (+ws, h2) = h1
  (dw, h3) = h2
  (fl, lw) = h3
  form.ok(Dr.Args.fit(Fc.Pars.nums(ps), ys, t), ps, g, ys, run, fs, t, o, x, env, r, n, h, ws, fits.ok(Fc.Pars.nums(ps), ys, t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n, h), ws, dw, w, ev, Ki.le.trans(Wo.all(ws), Wo.all(vs), w, lw, l)), k, gs, (vs, (fl, e)), cl)

def shape.ok(m: Maybe<&2, List<&2, Dr.Sym>>, +ps: List<&2, Fc.Par>, +g: Fc.Form, +ss: List<&2, Dr.Sym>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n), +vs: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), vs), +w: Nat, +ev: R.Ever(x, w), +l: Ki.Le(Wo.all(vs), w), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +e: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Cf.alive(vs), gs) : Cd.Step},
  em: {Dr.Pars.fit(ps, ss) == m : Maybe<&2, List<&2, Dr.Sym>>}, cl: Cf.Claim(Some{Fc.Shape{ps, g}}, run, fs, t, o, x, env, r, n, k, gs)) -> A.Maybe.right(Dr.St.form(m, Fc.Pars.nums(ps), g, Dr.St{run, fs, t, o}), x, env):
  match m:
    case Some{+ys}:
      seen.ok(ps, g, ys, run, fs, t, o, x, env, r, n, h, vs, w, ev, l, k, gs, e, Cf.seen(ps, ss, ys, x, r, vs, em, d), cl)
    case None{}:
      Unit{}

# LEMMA: what Drive does with a call that has the shape m is right
def sized.ok(m: Maybe<&2, Fc.Shape>, +ss: List<&2, Dr.Sym>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n), +vs: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), vs), +w: Nat, +ev: R.Ever(x, w), +l: Ki.Le(Wo.all(vs), w), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +e: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Cf.alive(vs), gs) : Cd.Step},
  cl: Cf.Claim(m, run, fs, t, o, x, env, r, n, k, gs)) -> A.Maybe.right(Dr.St.sized(m, ss, Dr.St{run, fs, t, o}), x, env):
  match m:
    case Some{Fc.Shape{+ps, +g}}:
      shape.ok(Dr.Pars.fit(ps, ss), ps, g, ss, run, fs, t, o, x, env, r, n, h, vs, d, w, ev, l, k, gs, e, {==}, cl)
    case None{}:
      Unit{}

# The call in K
# -------------

# all arguments are live
def lives.zip(ds: List<&2, Bool>, zs: List<&2, Nt.Number>, l: {Ar.live(ds) == True{} : Bool}, s: Ta.Same(ds, Cf.vals(zs))) -> {Ta.zip(ds, Cf.vals(zs)) == Ar.lives(zs) : Cd.Val}:
  match ds zs:
    case Nil{} Nil{}:
      {==}
    case Con{False{}, +rest} Con{+z, +zs2}:
      Equal.cong(Cd.Val, Cd.Val, w => N.ar(False{}, D.K.num(z), w), Ta.zip(rest, Cf.vals(zs2)), Ar.lives(zs2), lives.zip(rest, zs2, l, s))
    case Con{True{}, +rest} Con{+z, +zs2}:
      K.ff({Ta.zip(Con{True{}, rest}, Cf.vals(Con{z, zs2})) == Ar.lives(Con{z, zs2}) : Cd.Val}, l)
    case Nil{} Con{+z, +zs2}:
      Empty.absurd({Ta.zip(Nil{}, Cf.vals(Con{z, zs2})) == Ar.lives(Con{z, zs2}) : Cd.Val}, s)
    case Con{+d, +rest} Nil{}:
      Empty.absurd({Ta.zip(Con{d, rest}, Cf.vals(Nil{})) == Ar.lives(Nil{}) : Cd.Val}, s)

# the same for any arguments
def alive.zip(ds: List<&2, Bool>, vs: Cd.Val, l: {Ar.live(ds) == True{} : Bool}, s: Ta.Same(ds, vs)) -> {Ta.zip(ds, vs) == Cf.alive(vs) : Cd.Val}:
  match ds vs:
    case Nil{} Cd.Val.nil{}:
      {==}
    case Con{False{}, +rest} Cd.Val.con{+z, +us}:
      Equal.cong(Cd.Val, Cd.Val, w => N.ar(False{}, z, w), Ta.zip(rest, us), Cf.alive(us), alive.zip(rest, us, l, s))
    case Con{True{}, +rest} Cd.Val.con{+z, +us}:
      K.ff({Ta.zip(Con{True{}, rest}, Cd.Val.con{z, us}) == Cf.alive(Cd.Val.con{z, us}) : Cd.Val}, l)
    case Nil{} Cd.Val.con{+z, +us}:
      Empty.absurd({Ta.zip(Nil{}, Cd.Val.con{z, us}) == Cf.alive(Cd.Val.con{z, us}) : Cd.Val}, s)
    case Con{+d, +rest} Cd.Val.nil{}:
      Empty.absurd({Ta.zip(Con{d, rest}, Cd.Val.nil{}) == Cf.alive(Cd.Val.nil{}) : Cd.Val}, s)
    case Nil{} Cd.Val.lab{+a1}:
      Empty.absurd({Ta.zip(Nil{}, Cd.Val.lab{a1}) == Cf.alive(Cd.Val.lab{a1}) : Cd.Val}, s)
    case Con{+d, +rest} Cd.Val.lab{+a1}:
      Empty.absurd({Ta.zip(Con{d, rest}, Cd.Val.lab{a1}) == Cf.alive(Cd.Val.lab{a1}) : Cd.Val}, s)
    case Nil{} Cd.Val.rfl{}:
      Empty.absurd({Ta.zip(Nil{}, Cd.Val.rfl{}) == Cf.alive(Cd.Val.rfl{}) : Cd.Val}, s)
    case Con{+d, +rest} Cd.Val.rfl{}:
      Empty.absurd({Ta.zip(Con{d, rest}, Cd.Val.rfl{}) == Cf.alive(Cd.Val.rfl{}) : Cd.Val}, s)
    case Nil{} Cd.Val.opq{}:
      Empty.absurd({Ta.zip(Nil{}, Cd.Val.opq{}) == Cf.alive(Cd.Val.opq{}) : Cd.Val}, s)
    case Con{+d, +rest} Cd.Val.opq{}:
      Empty.absurd({Ta.zip(Con{d, rest}, Cd.Val.opq{}) == Cf.alive(Cd.Val.opq{}) : Cd.Val}, s)
    case Nil{} Cd.Val.tup{+a1, +a2, +a3}:
      Empty.absurd({Ta.zip(Nil{}, Cd.Val.tup{a1, a2, a3}) == Cf.alive(Cd.Val.tup{a1, a2, a3}) : Cd.Val}, s)
    case Con{+d, +rest} Cd.Val.tup{+a1, +a2, +a3}:
      Empty.absurd({Ta.zip(Con{d, rest}, Cd.Val.tup{a1, a2, a3}) == Cf.alive(Cd.Val.tup{a1, a2, a3}) : Cd.Val}, s)
    case Nil{} Cd.Val.fun{+a1, +a2, +a3}:
      Empty.absurd({Ta.zip(Nil{}, Cd.Val.fun{a1, a2, a3}) == Cf.alive(Cd.Val.fun{a1, a2, a3}) : Cd.Val}, s)
    case Con{+d, +rest} Cd.Val.fun{+a1, +a2, +a3}:
      Empty.absurd({Ta.zip(Con{d, rest}, Cd.Val.fun{a1, a2, a3}) == Cf.alive(Cd.Val.fun{a1, a2, a3}) : Cd.Val}, s)
    case Nil{} Cd.Val.exp{+a1, +a2}:
      Empty.absurd({Ta.zip(Nil{}, Cd.Val.exp{a1, a2}) == Cf.alive(Cd.Val.exp{a1, a2}) : Cd.Val}, s)
    case Con{+d, +rest} Cd.Val.exp{+a1, +a2}:
      Empty.absurd({Ta.zip(Con{d, rest}, Cd.Val.exp{a1, a2}) == Cf.alive(Cd.Val.exp{a1, a2}) : Cd.Val}, s)
    case Nil{} Cd.Val.pap{+a1, +a2, +a3}:
      Empty.absurd({Ta.zip(Nil{}, Cd.Val.pap{a1, a2, a3}) == Cf.alive(Cd.Val.pap{a1, a2, a3}) : Cd.Val}, s)
    case Con{+d, +rest} Cd.Val.pap{+a1, +a2, +a3}:
      Empty.absurd({Ta.zip(Con{d, rest}, Cd.Val.pap{a1, a2, a3}) == Cf.alive(Cd.Val.pap{a1, a2, a3}) : Cd.Val}, s)
# K gives the value of the arithmetic a for the numbers zs
def Gives(+a: Fc.Arith, +zs: List<&2, Nt.Number>, -x: R.Cx, -n: Nat, +gs: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Cd.Val, w => R.P2({Nu.Arith.val(a, zs) == Some{w} : Maybe<&2, Cd.Val>}, He.Gave(x, n, w, gs))>

def gives.ok(~limits: Cfg.Limits, +x: R.Cx, +n: Nat, +k: List<&2, Word(8n)>, +i: Fc.Info, +hi: {D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k) == Some{i} : Maybe<&2, Fc.Info>}, +a: Fc.Arith, +ha: {Ar.Info.arith(i) == Some{a} : Maybe<&2, Fc.Arith>}, +zs: List<&2, Nt.Number>,
  +hz: R.True(Nu.Arith.fits(a, zs)), +gs: List<&2, Cd.Frame>, +xs: Cd.Val, e: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs) : Cd.Step}, +vs: Cd.Val, q: {xs == Ta.zip(Fc.Info.args(Some{i}), vs) : Cd.Val},
  s: Ta.Same(Fc.Info.args(Some{i}), vs), +ez: {vs == Cf.vals(zs) : Cd.Val}) -> Gives(a, zs, x, n, gs):
  +ds = D.Env.book(R.Cx.env(x))
  +fl = Fc.Info.args(Some{i})
  +xl = {Equal.trans(Cd.Val, xs, Ta.zip(fl, Cf.vals(zs)), Ar.lives(zs), (%ez : {xs == Ta.zip(fl, _) : Cd.Val}; q), lives.zip(fl, zs, Ar.arith.live(~limits, ds, k, i, hi, a, ha), (%ez : Ta.Same(fl, _); s))) : {xs == Ar.lives(zs) : Cd.Val}}
  Ki.sig.use(Cd.Val, w => K.P2({Nu.Arith.val(a, zs) == Some{w} : Maybe<&2, Cd.Val>}, Pr.Calls(ds, k, gs, Ar.lives(zs), w)), Gives(a, zs, x, n, gs), Ar.arith(~limits, ds, k, i, hi, a, ha, zs, hz, gs),
    w => p => (w, (K.p2.fst({Nu.Arith.val(a, zs) == Some{w} : Maybe<&2, Cd.Val>}, Pr.Calls(ds, k, gs, Ar.lives(zs), w), p),
      He.gave(x, n, Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ar.lives(zs), gs), w, gs, (%xl : {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), _, gs) : Cd.Step}; e),
        K.p2.snd({Nu.Arith.val(a, zs) == Some{w} : Maybe<&2, Cd.Val>}, Pr.Calls(ds, k, gs, Ar.lives(zs), w), p)))))

# the def k is the primitive p0, so its shape keeps its promise
def shape.found(+p0: Pm.Prim, +n1: Nat, +m1: Nat, +b1: Bool, +u1: U32, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), g: Ar.Prim.is(D.Env.book(R.Cx.env(x)), k, Fc.Arith.form{p0})) ->
  Cf.Claim(Fc.Shape.of(p0, n1, m1, b1, u1), run, fs, t, o, x, env, r, n, k, gs):
  (+p, q) = g
  (hp, e) = q
  Cf.table(p0, n1, m1, b1, u1, run, fs, t, o, x, env, r, n, h, k, gs, a, (%Cf.form.is(p, p0, e) : Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, _); hp))

def shape.of(~limits: Cfg.Limits, +p0: Pm.Prim, +n1: Nat, +m1: Nat, +b1: Bool, +u1: U32, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n), +k: List<&2, Word(8n)>, +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +i: Fc.Info, +hi: {D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k) == Some{i} : Maybe<&2, Fc.Info>}, +ha: {Ar.Info.arith(i) == Some{Fc.Arith.form{p0}} : Maybe<&2, Fc.Arith>}) ->
  Cf.Claim(Fc.Shape.of(p0, n1, m1, b1, u1), run, fs, t, o, x, env, r, n, k, gs):
  shape.found(p0, n1, m1, b1, u1, run, fs, t, o, x, env, r, n, h, k, gs, a, Ar.arith.prim(~limits, D.Env.book(R.Cx.env(x)), k, i, hi, Fc.Arith.form{p0}, ha))

# LEMMA: what Drive does with the call of a def that is the arithmetic m is right
def arith.ok(~limits: Cfg.Limits, m: Maybe<&2, Fc.Arith>, ss: List<&2, Dr.Sym>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n), +k: List<&2, Word(8n)>, +i: Fc.Info,
  +hi: {D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k) == Some{i} : Maybe<&2, Fc.Info>}, +ha: {Ar.Info.arith(i) == m : Maybe<&2, Fc.Arith>}, +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +vs: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), vs), +xs: Cd.Val,
  +e: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs) : Cd.Step}, +q: {xs == Ta.zip(Fc.Info.args(Some{i}), vs) : Cd.Val}, +sm: Ta.Same(Fc.Info.args(Some{i}), vs), +w: Nat, +ev: R.Ever(x, w), +l: Ki.Le(Wo.all(vs), w)) ->
  A.Maybe.right(Dr.St.arith(m, ss, Dr.St{run, fs, t, o}), x, env):
  match m ss:
    case None{} _:
      Unit{}
    case Some{Fc.Arith{+ts, +d0}} +ss0:
      of.ok(Dr.Args.fit(ts, ss0, t), d0, ts, ss0, run, fs, t, o, x, env, r, n, h, vs, fits.ok(ts, ss0, t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n, h), vs, d, w, ev, l), gs, a,
        zs => kz => ez => gives.ok(~limits, x, n, k, i, hi, Fc.Arith{ts, d0}, ha, zs, kz, gs, xs, e, vs, q, sm, ez))
    case Some{Fc.Arith.word{+d0}} Con{Dr.Sym.imm{Fl.Val.nat{+j}}, +ss2}:
      Sy.con.use(Some{D.K.nat(j)}, D.Syms.den(R.Cx.defs(x), r, ss2), z => @+q: {xs == Ta.zip(Fc.Info.args(Some{i}), z) : Cd.Val} -> @+sm: Ta.Same(Fc.Info.args(Some{i}), z) -> @+l: Ki.Le(Wo.all(z), w) ->
          A.Maybe.right(Dr.St.arith.word(Nat.is_le(j, Nms.n32()), Dr.Nums.two(Nt.Num.word{j}), d0, ss2, Dr.St{run, fs, t, o}), x, env), vs, d,
        v0 => ys => d1 => d2 => Sy.is.use(D.K.nat(j), v => @+q: {xs == Ta.zip(Fc.Info.args(Some{i}), Cd.Val.con{v, ys}) : Cd.Val} -> @+sm: Ta.Same(Fc.Info.args(Some{i}), Cd.Val.con{v, ys}) -> @+l: Ki.Le(Wo.all(Cd.Val.con{v, ys}), w) ->
            A.Maybe.right(Dr.St.arith.word(Nat.is_le(j, Nms.n32()), Dr.Nums.two(Nt.Num.word{j}), d0, ss2, Dr.St{run, fs, t, o}), x, env), v0, d1,
          q => sm => l => word.ok(Nat.is_le(j, Nms.n32()), d0, Dr.Nums.two(Nt.Num.word{j}), ss2, run, fs, t, o, x, env, r, n, h, ys, d2, w, ev, Ki.le.trans(Wo.all(ys), Wo.all(Cd.Val.con{D.K.nat(j), ys}), w, Wo.all.rest(D.K.nat(j), ys), l), gs, a,
            zs => kz => ez => gives.ok(~limits, x, n, k, i, hi, Fc.Arith.word{d0}, ha, Con{Nt.Number.nat{j}, zs}, kz, gs, xs, e, Cd.Val.con{D.K.nat(j), ys}, q, sm, Equal.cong(Cd.Val, Cd.Val, u => Cd.Val.con{D.K.nat(j), u}, ys, Cf.vals(zs), ez)))))(q, sm, l)
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.nat{+j}}, +ss2}:
      Sy.con.use(Some{D.K.nat(j)}, D.Syms.den(R.Cx.defs(x), r, ss2), z => @+q: {xs == Ta.zip(Fc.Info.args(Some{i}), z) : Cd.Val} -> @+sm: Ta.Same(Fc.Info.args(Some{i}), z) -> @+l: Ki.Le(Wo.all(z), w) ->
          A.Maybe.right(Dr.St.arith.word(Nat.is_le(j, Nms.n32()), [Nt.Num.word{j}], Fc.Does.prim{Nt.Prim.word_nat{j}}, ss2, Dr.St{run, fs, t, o}), x, env), vs, d,
        v0 => ys => d1 => d2 => Sy.is.use(D.K.nat(j), v => @+q: {xs == Ta.zip(Fc.Info.args(Some{i}), Cd.Val.con{v, ys}) : Cd.Val} -> @+sm: Ta.Same(Fc.Info.args(Some{i}), Cd.Val.con{v, ys}) -> @+l: Ki.Le(Wo.all(Cd.Val.con{v, ys}), w) ->
            A.Maybe.right(Dr.St.arith.word(Nat.is_le(j, Nms.n32()), [Nt.Num.word{j}], Fc.Does.prim{Nt.Prim.word_nat{j}}, ss2, Dr.St{run, fs, t, o}), x, env), v0, d1,
          q => sm => l => word.ok(Nat.is_le(j, Nms.n32()), Fc.Does.prim{Nt.Prim.word_nat{j}}, [Nt.Num.word{j}], ss2, run, fs, t, o, x, env, r, n, h, ys, d2, w, ev, Ki.le.trans(Wo.all(ys), Wo.all(Cd.Val.con{D.K.nat(j), ys}), w, Wo.all.rest(D.K.nat(j), ys), l), gs, a,
            zs => kz => ez => gives.ok(~limits, x, n, k, i, hi, Fc.Arith.nat{}, ha, Con{Nt.Number.nat{j}, zs}, kz, gs, xs, e, Cd.Val.con{D.K.nat(j), ys}, q, sm, Equal.cong(Cd.Val, Cd.Val, u => Cd.Val.con{D.K.nat(j), u}, ys, Cf.vals(zs), ez)))))(q, sm, l)
    case Some{Fc.Arith.form{+p0}} +ss0:
      +ds = D.Env.book(R.Cx.env(x))
      +fl = Fc.Info.args(Some{i})
      +n1 = Dr.Syms.nat(ss0, 0n)
      +m1 = Dr.Syms.nat(ss0, 1n)
      +b1 = Dr.Syms.is_true(ss0, 3n)
      +u1 = Dr.Syms.u32(ss0, 2n)
      +xl = {Equal.trans(Cd.Val, xs, Ta.zip(fl, vs), Cf.alive(vs), q, alive.zip(fl, vs, Ar.arith.live(~limits, ds, k, i, hi, Fc.Arith.form{p0}, ha), sm)) : {xs == Cf.alive(vs) : Cd.Val}}
      sized.ok(Fc.Shape.of(p0, n1, m1, b1, u1), ss0, run, fs, t, o, x, env, r, n, h, vs, d, w, ev, l, k, gs, (%xl : {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), _, gs) : Cd.Step}; e),
        shape.of(~limits, p0, n1, m1, b1, u1, run, fs, t, o, x, env, r, n, h, k, gs, a, i, hi, ha))
    case Some{Fc.Arith.word{_}} Nil{}:
      Unit{}
    case Some{Fc.Arith.word{_}} Con{Dr.Sym.nam{_}, _}:
      Unit{}
    case Some{Fc.Arith.word{_}} Con{Dr.Sym.con{_, _}, _}:
      Unit{}
    case Some{Fc.Arith.word{_}} Con{Dr.Sym.imm{Fl.Val.lab{_}}, _}:
      Unit{}
    case Some{Fc.Arith.word{_}} Con{Dr.Sym.imm{Fl.Val.rfl{}}, _}:
      Unit{}
    case Some{Fc.Arith.word{_}} Con{Dr.Sym.imm{Fl.Val.opq{}}, _}:
      Unit{}
    case Some{Fc.Arith.word{_}} Con{Dr.Sym.imm{Fl.Val.tup{_, _, _}}, _}:
      Unit{}
    case Some{Fc.Arith.word{_}} Con{Dr.Sym.imm{Fl.Val.ctor{_, _}}, _}:
      Unit{}
    case Some{Fc.Arith.word{_}} Con{Dr.Sym.imm{Fl.Val.u32{_}}, _}:
      Unit{}
    case Some{Fc.Arith.word{_}} Con{Dr.Sym.imm{Fl.Val.word{_, _}}, _}:
      Unit{}
    case Some{Fc.Arith.word{_}} Con{Dr.Sym.imm{Fl.Val.odd{_}}, _}:
      Unit{}
    case Some{Fc.Arith.word{_}} Con{Dr.Sym.imm{Fl.Val.fun{_, _}}, _}:
      Unit{}
    case Some{Fc.Arith.word{_}} Con{Dr.Sym.imm{Fl.Val.exp{_, _}}, _}:
      Unit{}
    case Some{Fc.Arith.word{_}} Con{Dr.Sym.imm{Fl.Val.nil{}}, _}:
      Unit{}
    case Some{Fc.Arith.word{_}} Con{Dr.Sym.imm{Fl.Val.con{_, _}}, _}:
      Unit{}
    case Some{Fc.Arith.nat{}} Nil{}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.nam{_}, _}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.con{_, _}, _}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.lab{_}}, _}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.rfl{}}, _}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.opq{}}, _}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.tup{_, _, _}}, _}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.ctor{_, _}}, _}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.u32{_}}, _}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.word{_, _}}, _}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.odd{_}}, _}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.fun{_, _}}, _}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.exp{_, _}}, _}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.nil{}}, _}:
      Unit{}
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.con{_, _}}, _}:
      Unit{}
