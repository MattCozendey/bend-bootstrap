# Calls: a call that is arithmetic
# ================================
#
# What Dr.St.arith does with a call of a def that is arithmetic is right: it gives a name
# to the result, or builds a name first, or tests one.

import Base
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
import ../../../Shared/proofs/split.bend as By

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

# K held w words, and the values of vs are among them
def fits.ok(ts: List<&2, Nt.Num>, ss: List<&2, Dr.Sym>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +vs: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), vs), +w: Nat, +ev: R.Ever(x, w), +l: Ki.Le(Wo.all(vs), w)) ->
  Fitted(Dr.Args.fit(ts, ss, t), ts, ss, t, x, r, vs):
  match ts ss:
    case Nil{} Nil{}:
      Sy.is.use(Cd.Val.nil{}, z => Fitted(Dr.Fit.ok{}, ts, ts, t, x, r, z), vs, d, (ts, ({==}, (Unit{}, {==}))))
    case Con{+u, +ts2} Con{+s, +ss2}:
      Sy.con.use(D.Sym.den(R.Cx.defs(x), r, s), D.Syms.den(R.Cx.defs(x), r, ss2), z => @+l: Ki.Le(Wo.all(z), w) -> Fitted(Dr.Args.fit(ts, ss, t), ts, ss, t, x, r, z), vs, d,
        v => +ys => dv => dy => l => {\{Dr.Fit.ok: \{Dr.Fit.ok: \{Tuple: +z2 => \{Tuple: +q => \{Tuple: +c => l2 => \{Tuple: +zs => \{Tuple: ks => \{Tuple: ns => e => (Con{z2, zs}, (K.and.i(Nt.Num.is_eq(Nt.Num.of(z2), u), Nu.Kinds(ts2, zs), c, ks), ((((%q : R.Is(D.Sym.den(R.Cx.defs(x), r, s), _); dv), l2), ns), (%Equal.sym(Cd.Val, v, D.K.num(z2), q) : {Cd.Val.con{_, ys} == Cf.vals(Con{z2, zs}) : Cd.Val}; Equal.cong(Cd.Val, Cd.Val, w2 => Cd.Val.con{D.K.num(z2), w2}, ys, Cf.vals(zs), e))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{Dr.Fit.no: h2 => k3 => Unit{}; \{Dr.Fit.miss: _ => h2 => k3 => k3; \{Dr.Fit.ask: _ => _ => _ => h2 => k3 => k3; \{}}}}}; \{Dr.Fit.no: +g2 => h2 => k3 => Unit{}; \{Dr.Fit.miss: _ => +g2 => h2 => k3 => h2; \{Dr.Fit.ask: _ => _ => _ => +g2 => h2 => k3 => h2; \{}}}}} : @f2: Dr.Fit -> @+g2: Dr.Fit -> @h2: Fi.One(f2, Dr.Tab.look(t, s), t, u, x, r, v) -> @k3: Fitted(g2, ts2, ss2, t, x, r, ys) -> Fitted(Dr.Fit.then(f2, z4 => g2), Con{u, ts2}, Con{s, ss2}, t, x, r, Cd.Val.con{v, ys})}(Dr.Look.fit(Dr.Tab.look(t, s), u), Dr.Args.fit(ts2, ss2, t), Fi.one.fit(Dr.Tab.look(t, s), s, t, u, x, env, r, v, T.look.ok(t, x, env, r, h, s, v, dv), {==}, (w, (ev, Ki.le.trans(Wo.one(v), Wo.all(Cd.Val.con{v, ys}), w, Wo.all.first(v, ys), l)))), fits.ok(ts2, ss2, t, x, env, r, h, ys, dy, w, ev, Ki.le.trans(Wo.all(ys), Wo.all(Cd.Val.con{v, ys}), w, Wo.all.rest(v, ys), l))))(l)
    case Nil{} Con{_, _}:
      Unit{}
    case Con{_, _} Nil{}:
      Unit{}

# A test of a number
# ------------------

# the value v of a name at a, as the program has it
def At(-a: Fl.Atom, -x: R.Cx, -env: Fl.Val, -v: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, w => R.P2({Fl.Atom.val(env, a) == Some{w} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), w), v))>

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
        {\{Fl.Atom.loc: +j => h2 => Tn.vals.at(Fl.Val.at(env, j), R.Cx.env(x), v, h2); \{Fl.Atom.imm: +w2 => h2 => (w2, ({==}, Tn.imm.den(R.Node.is_closure(nd), R.Cx.env(x), w2, v, h2))); \{}}} : @a2: Fl.Atom -> @h2: R.Built(Some{a2}, nd, R.Cx.env(x), env, v) -> At(a2, x, env, v)}(a, {\{Tuple: _ => \{Tuple: b2 => _ => b2; \{}}; \{}} : @h3: R.EntOk(Dr.Ent{Some{a}, nd, so, up}, x, i, env, r, v) -> R.Built(Some{a}, nd, R.Cx.env(x), env, v)}(k2)),
        +w => p => Ki.p2.use({Fl.Atom.val(env, a) == Some{w} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), w), v),
          R.Guard.is(Fl.Atom.val(env, a), u, x, env, Dr.St.names(Dr.St{run, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent{Some{a}, nd, Dr.Sort.num{u}, up}))), p,
          e => d => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{w}, e) : R.Guard.is(_, u, x, env, Dr.St.names(Dr.St{run, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent{Some{a}, nd, Dr.Sort.num{u}, up})));
            (Equal.trans(Bool, Fl.Val.is_term(w), Ks.Val.is_term(v), True{}, V.val.term(R.Cx.env(x), w, v, d), ent.term(Dr.Ent{Some{a}, nd, so, up}, x, i, env, r, v, k2)),
              By.bool.of(Fl.Val.is_num(u, w), b => R.Data.if(b, R.Right(Dr.St.names(Dr.St{run, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent{Some{a}, nd, Dr.Sort.num{u}, up})), x, env), Unit), c => (+t2 = Dr.Tab.set(t, i, Dr.Ent{Some{a}, nd, Dr.Sort.num{u}, up}); (r, (n, T.st.names(Dr.St{run, fs, t, o}, x, env, r, n, h, t2, env, r, St.grown.refl(r), T.tab.set(t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n, h), i, Dr.Ent{Some{a}, nd, Dr.Sort.num{u}, up}, v, q, {\{Tuple: c2 => \{Tuple: bu => \{Tuple: kn => \{Tuple: _ => h4 => (c2, (bu, (kn, ({\{Tuple: +z => \{Tuple: +q2 => k3 => (+vz = {Ki.some.one(Cd.Val, D.Val.den(R.Cx.env(x), w), v, D.K.num(z), d, (%Equal.sym(Fl.Val, w, Fl.Number.val(z), q2) : R.Is(D.Val.den(R.Cx.env(x), _), D.K.num(z)); V.val.number(R.Cx.env(x), z))) : {v == D.K.num(z) : Cd.Val}}; (z, (vz, (k3, ((%q2 : {Fl.Atom.val(env, a) == Some{_} : Maybe<&2, Fl.Val>}; e), Do.few.ok(z, x, i, (%vz : Do.Big(_, x); g))))))); \{}}; \{}} : @h5: Sigma<&2, &2, Nt.Number, z2 => R.P2({w == Fl.Number.val(z2) : Fl.Val}, Vn.Of(z2, u))> -> R.Sorted(Dr.Sort.num{u}, Some{a}, x, i, env, v)}(Vn.is_num.val(u, w, c)), h4)))); \{}}; \{}}; \{}}; \{}} : @h6: R.EntOk(Dr.Ent{Some{a}, nd, so, up}, x, i, env, r, v) -> R.EntOk(Dr.Ent{Some{a}, nd, Dr.Sort.num{u}, up}, x, i, env, r, v)}(k2)))))), c => Unit{})))))

def fork.num(v: Maybe<&2, Fl.Val>, +u: Nt.Num, +env: Fl.Val, -x: R.Cx, -s1: Dr.St, -s2: Dr.St, g: R.Guard.is(v, u, x, env, s1), no: R.Right(s2, x, env)) ->
  R.Way.is(R.Way.if(Fl.Val.is_term(Maybe.default(&2, Fl.Val, v, Fl.Val.nil{})), R.Way.num(v, u, env)), x, env, s1, s2):
  match v:
    case Some{+w}:
      (+c, d) = g
      %Equal.sym(Bool, Fl.Val.is_term(w), True{}, c) : R.Way.is(R.Way.if(_, R.Way.num(v, u, env)), x, env, s1, s2)
      By.bool(Fl.Val.is_num(u, w), c2 => @d2: R.Data.if(c2, R.Right(s1, x, env), Unit) -> R.Way.is(R.Way.pick(c2, env), x, env, s1, s2), d2 => d2, d2 => no)(d)
    case None{}:
      Empty.absurd(R.Way.is(R.Way.if(Fl.Val.is_term(Fl.Val.nil{}), R.Way.num(v, u, env)), x, env, s1, s2), g)

def ask.if(b: Bool, +i: Nat, +u: Nt.Num, +a: Fl.Atom, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n), k: Fi.Asks(t, i, a, x, r),
  e: {Dr.Mode.has_plain(o) == b : Bool}) -> A.Maybe.right(Dr.St.arith.ask(b, Dr.St.names(Dr.St{run, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent.num(Dr.Tab.at(t, i), u))), i, u, a, Dr.St{run, fs, t, o}), x, env):
  match b:
    case True{}:
      (+v, p) = k
      (+q, p2) = p
      (qa, g) = p2
      St.ok.use(run, fs, t, o, x, env, r, n, R.Act.is(Dr.Act.guard{u, a, Dr.St.names(Dr.St{run, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent.num(Dr.Tab.at(t, i), u)))}, x, env), h,
        tb => _ => _ => _ => _ => pl => (Equal.trans(Bool, R.Cx.plain(x), Dr.Mode.has_plain(o), b, Equal.sym(Bool, Dr.Mode.has_plain(o), R.Cx.plain(x), pl), e),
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
    case Con{_, _} Con{+s1, Nil{}} Nil{}:
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Args.named(d, t, ts, [s1])), x, env), ns)
    case Con{_, _} Con{+s1, Nil{}} Con{_, Con{_, _}}:
      (_, ns2) = ns
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Args.named(d, t, ts, [s1])), x, env), ns2)
    case Con{_, _} Con{+s1, Con{+s2, Nil{}}} Nil{}:
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Args.named(d, t, ts, [s1, s2])), x, env), ns)
    case Con{_, _} Con{+s1, Con{+s2, Nil{}}} Con{_, Nil{}}:
      (_, ns2) = ns
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Args.named(d, t, ts, [s1, s2])), x, env), ns2)
    case Con{_, _} Con{+s1, Con{+s2, Nil{}}} Con{_, Con{_, Con{_, _}}}:
      (_, ns2) = ns
      (_, ns3) = ns2
      Empty.absurd(A.Maybe.right(Dr.Named.act(Dr.St{run, fs, t, o}, Dr.Args.named(d, t, ts, [s1, s2])), x, env), ns3)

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

# The call in K
# -------------

# all arguments are live
def lives.zip(ds: List<&2, Bool>, zs: List<&2, Nt.Number>, l: {Ar.live(ds) == True{} : Bool}, s: Ta.Same(ds, Cf.vals(zs))) -> {Ta.zip(ds, Cf.vals(zs)) == Ar.lives(zs) : Cd.Val}:
  match ds zs:
    case Nil{} Nil{}:
      {==}
    case Con{False{}, +rest} Con{+z, +zs2}:
      Equal.cong(Cd.Val, Cd.Val, w => N.ar(False{}, D.K.num(z), w), Ta.zip(rest, Cf.vals(zs2)), Ar.lives(zs2), lives.zip(rest, zs2, l, s))
    case Con{True{}, _} Con{_, _}:
      K.ff({Ta.zip(ds, Cf.vals(zs)) == Ar.lives(zs) : Cd.Val}, l)
    case Nil{} Con{_, _}:
      Empty.absurd({Ta.zip(ds, Cf.vals(zs)) == Ar.lives(zs) : Cd.Val}, s)
    case Con{_, _} Nil{}:
      Empty.absurd({Ta.zip(ds, Cf.vals(zs)) == Ar.lives(zs) : Cd.Val}, s)

# the same for any arguments
def alive.zip(ds: List<&2, Bool>, vs: Cd.Val, l: {Ar.live(ds) == True{} : Bool}, s: Ta.Same(ds, vs)) -> {Ta.zip(ds, vs) == Cf.alive(vs) : Cd.Val}:
  match ds vs:
    case Nil{} Cd.Val.nil{}:
      {==}
    case Con{False{}, +rest} Cd.Val.con{+z, +us}:
      Equal.cong(Cd.Val, Cd.Val, w => N.ar(False{}, z, w), Ta.zip(rest, us), Cf.alive(us), alive.zip(rest, us, l, s))
    case Con{True{}, _} Cd.Val.con{_, _}:
      K.ff({Ta.zip(ds, vs) == Cf.alive(vs) : Cd.Val}, l)
    case Nil{} Cd.Val.con{_, _}:
      Empty.absurd({Ta.zip(ds, vs) == Cf.alive(vs) : Cd.Val}, s)
    case Con{_, _} Cd.Val.nil{}:
      Empty.absurd({Ta.zip(ds, vs) == Cf.alive(vs) : Cd.Val}, s)
    case Nil{} Cd.Val.lab{_}:
      Empty.absurd({Ta.zip(ds, vs) == Cf.alive(vs) : Cd.Val}, s)
    case Con{_, _} Cd.Val.lab{_}:
      Empty.absurd({Ta.zip(ds, vs) == Cf.alive(vs) : Cd.Val}, s)
    case Nil{} Cd.Val.rfl{}:
      Empty.absurd({Ta.zip(ds, vs) == Cf.alive(vs) : Cd.Val}, s)
    case Con{_, _} Cd.Val.rfl{}:
      Empty.absurd({Ta.zip(ds, vs) == Cf.alive(vs) : Cd.Val}, s)
    case Nil{} Cd.Val.opq{}:
      Empty.absurd({Ta.zip(ds, vs) == Cf.alive(vs) : Cd.Val}, s)
    case Con{_, _} Cd.Val.opq{}:
      Empty.absurd({Ta.zip(ds, vs) == Cf.alive(vs) : Cd.Val}, s)
    case Nil{} Cd.Val.tup{_, _, _}:
      Empty.absurd({Ta.zip(ds, vs) == Cf.alive(vs) : Cd.Val}, s)
    case Con{_, _} Cd.Val.tup{_, _, _}:
      Empty.absurd({Ta.zip(ds, vs) == Cf.alive(vs) : Cd.Val}, s)
    case Nil{} Cd.Val.fun{_, _, _}:
      Empty.absurd({Ta.zip(ds, vs) == Cf.alive(vs) : Cd.Val}, s)
    case Con{_, _} Cd.Val.fun{_, _, _}:
      Empty.absurd({Ta.zip(ds, vs) == Cf.alive(vs) : Cd.Val}, s)
    case Nil{} Cd.Val.exp{_, _}:
      Empty.absurd({Ta.zip(ds, vs) == Cf.alive(vs) : Cd.Val}, s)
    case Con{_, _} Cd.Val.exp{_, _}:
      Empty.absurd({Ta.zip(ds, vs) == Cf.alive(vs) : Cd.Val}, s)
    case Nil{} Cd.Val.pap{_, _, _}:
      Empty.absurd({Ta.zip(ds, vs) == Cf.alive(vs) : Cd.Val}, s)
    case Con{_, _} Cd.Val.pap{_, _, _}:
      Empty.absurd({Ta.zip(ds, vs) == Cf.alive(vs) : Cd.Val}, s)
# K gives the value of the arithmetic a for the numbers zs
def Gives(+a: Fc.Arith, +zs: List<&2, Nt.Number>, -x: R.Cx, -n: Nat, +gs: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Cd.Val, w => R.P2({Nu.Arith.val(a, zs) == Some{w} : Maybe<&2, Cd.Val>}, He.Gave(x, n, w, gs))>

def gives.ok(+x: R.Cx, +n: Nat, +k: List<&2, Word(8n)>, +i: Fc.Info, +hi: {D.Info.of(D.Env.book(R.Cx.env(x)), k) == Some{i} : Maybe<&2, Fc.Info>}, +a: Fc.Arith, +ha: {Ar.Info.arith(i) == Some{a} : Maybe<&2, Fc.Arith>}, +zs: List<&2, Nt.Number>,
  +hz: R.True(Nu.Arith.fits(a, zs)), +gs: List<&2, Cd.Frame>, +xs: Cd.Val, e: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs) : Cd.Step}, +vs: Cd.Val, q: {xs == Ta.zip(Fc.Info.args(Some{i}), vs) : Cd.Val},
  s: Ta.Same(Fc.Info.args(Some{i}), vs), +ez: {vs == Cf.vals(zs) : Cd.Val}) -> Gives(a, zs, x, n, gs):
  +ds = D.Env.book(R.Cx.env(x))
  +fl = Fc.Info.args(Some{i})
  +xl = {Equal.trans(Cd.Val, xs, Ta.zip(fl, Cf.vals(zs)), Ar.lives(zs), (%ez : {xs == Ta.zip(fl, _) : Cd.Val}; q), lives.zip(fl, zs, Ar.arith.live(ds, k, i, hi, a, ha), (%ez : Ta.Same(fl, _); s))) : {xs == Ar.lives(zs) : Cd.Val}}
  Ki.sig.use(Cd.Val, w => K.P2({Nu.Arith.val(a, zs) == Some{w} : Maybe<&2, Cd.Val>}, Pr.Calls(ds, k, gs, Ar.lives(zs), w)), Gives(a, zs, x, n, gs), Ar.arith(ds, k, i, hi, a, ha, zs, hz, gs),
    w => p => (w, (K.p2.fst({Nu.Arith.val(a, zs) == Some{w} : Maybe<&2, Cd.Val>}, Pr.Calls(ds, k, gs, Ar.lives(zs), w), p),
      He.gave(x, n, Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ar.lives(zs), gs), w, gs, (%xl : {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), _, gs) : Cd.Step}; e),
        K.p2.snd({Nu.Arith.val(a, zs) == Some{w} : Maybe<&2, Cd.Val>}, Pr.Calls(ds, k, gs, Ar.lives(zs), w), p)))))

# LEMMA: what Drive does with the call of a def that is the arithmetic m is right
def arith.ok(m: Maybe<&2, Fc.Arith>, ss: List<&2, Dr.Sym>, +run: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{run, fs, t, o}, x, env, r, n), +k: List<&2, Word(8n)>, +i: Fc.Info,
  +hi: {D.Info.of(D.Env.book(R.Cx.env(x)), k) == Some{i} : Maybe<&2, Fc.Info>}, +ha: {Ar.Info.arith(i) == m : Maybe<&2, Fc.Arith>}, +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +vs: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), vs), +xs: Cd.Val,
  +e: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs) : Cd.Step}, +q: {xs == Ta.zip(Fc.Info.args(Some{i}), vs) : Cd.Val}, +sm: Ta.Same(Fc.Info.args(Some{i}), vs), +w: Nat, +ev: R.Ever(x, w), +l: Ki.Le(Wo.all(vs), w)) ->
  A.Maybe.right(Dr.St.arith(m, ss, Dr.St{run, fs, t, o}), x, env):
  match m ss:
    case None{} _:
      Unit{}
    case Some{Fc.Arith{+ts, +d0}} +ss0:
      of.ok(Dr.Args.fit(ts, ss0, t), d0, ts, ss0, run, fs, t, o, x, env, r, n, h, vs, fits.ok(ts, ss0, t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n, h), vs, d, w, ev, l), gs, a,
        zs => kz => ez => gives.ok(x, n, k, i, hi, Fc.Arith{ts, d0}, ha, zs, kz, gs, xs, e, vs, q, sm, ez))
    case Some{Fc.Arith.word{+d0}} Con{Dr.Sym.imm{Fl.Val.nat{+j}}, +ss2}:
      Sy.con.use(Some{D.K.nat(j)}, D.Syms.den(R.Cx.defs(x), r, ss2), z => @+q: {xs == Ta.zip(Fc.Info.args(Some{i}), z) : Cd.Val} -> @+sm: Ta.Same(Fc.Info.args(Some{i}), z) -> @+l: Ki.Le(Wo.all(z), w) ->
          A.Maybe.right(Dr.St.arith.word(Nat.is_le(j, 32n), Dr.Nums.two(Nt.Num.word{j}), d0, ss2, Dr.St{run, fs, t, o}), x, env), vs, d,
        v0 => ys => d1 => d2 => Sy.is.use(D.K.nat(j), v => @+q: {xs == Ta.zip(Fc.Info.args(Some{i}), Cd.Val.con{v, ys}) : Cd.Val} -> @+sm: Ta.Same(Fc.Info.args(Some{i}), Cd.Val.con{v, ys}) -> @+l: Ki.Le(Wo.all(Cd.Val.con{v, ys}), w) ->
            A.Maybe.right(Dr.St.arith.word(Nat.is_le(j, 32n), Dr.Nums.two(Nt.Num.word{j}), d0, ss2, Dr.St{run, fs, t, o}), x, env), v0, d1,
          q => sm => l => word.ok(Nat.is_le(j, 32n), d0, Dr.Nums.two(Nt.Num.word{j}), ss2, run, fs, t, o, x, env, r, n, h, ys, d2, w, ev, Ki.le.trans(Wo.all(ys), Wo.all(Cd.Val.con{D.K.nat(j), ys}), w, Wo.all.rest(D.K.nat(j), ys), l), gs, a,
            zs => kz => ez => gives.ok(x, n, k, i, hi, Fc.Arith.word{d0}, ha, Con{Nt.Number.nat{j}, zs}, kz, gs, xs, e, Cd.Val.con{D.K.nat(j), ys}, q, sm, Equal.cong(Cd.Val, Cd.Val, u => Cd.Val.con{D.K.nat(j), u}, ys, Cf.vals(zs), ez)))))(q, sm, l)
    case Some{Fc.Arith.nat{}} Con{Dr.Sym.imm{Fl.Val.nat{+j}}, +ss2}:
      Sy.con.use(Some{D.K.nat(j)}, D.Syms.den(R.Cx.defs(x), r, ss2), z => @+q: {xs == Ta.zip(Fc.Info.args(Some{i}), z) : Cd.Val} -> @+sm: Ta.Same(Fc.Info.args(Some{i}), z) -> @+l: Ki.Le(Wo.all(z), w) ->
          A.Maybe.right(Dr.St.arith.word(Nat.is_le(j, 32n), [Nt.Num.word{j}], Fc.Does.prim{Nt.Prim.word_nat{j}}, ss2, Dr.St{run, fs, t, o}), x, env), vs, d,
        v0 => ys => d1 => d2 => Sy.is.use(D.K.nat(j), v => @+q: {xs == Ta.zip(Fc.Info.args(Some{i}), Cd.Val.con{v, ys}) : Cd.Val} -> @+sm: Ta.Same(Fc.Info.args(Some{i}), Cd.Val.con{v, ys}) -> @+l: Ki.Le(Wo.all(Cd.Val.con{v, ys}), w) ->
            A.Maybe.right(Dr.St.arith.word(Nat.is_le(j, 32n), [Nt.Num.word{j}], Fc.Does.prim{Nt.Prim.word_nat{j}}, ss2, Dr.St{run, fs, t, o}), x, env), v0, d1,
          q => sm => l => word.ok(Nat.is_le(j, 32n), Fc.Does.prim{Nt.Prim.word_nat{j}}, [Nt.Num.word{j}], ss2, run, fs, t, o, x, env, r, n, h, ys, d2, w, ev, Ki.le.trans(Wo.all(ys), Wo.all(Cd.Val.con{D.K.nat(j), ys}), w, Wo.all.rest(D.K.nat(j), ys), l), gs, a,
            zs => kz => ez => gives.ok(x, n, k, i, hi, Fc.Arith.nat{}, ha, Con{Nt.Number.nat{j}, zs}, kz, gs, xs, e, Cd.Val.con{D.K.nat(j), ys}, q, sm, Equal.cong(Cd.Val, Cd.Val, u => Cd.Val.con{D.K.nat(j), u}, ys, Cf.vals(zs), ez)))))(q, sm, l)
    case Some{Fc.Arith.form{+p0}} +ss0:
      +ds = D.Env.book(R.Cx.env(x))
      +fl = Fc.Info.args(Some{i})
      +n1 = Dr.Syms.nat(ss0, 0n)
      +m1 = Dr.Syms.nat(ss0, 1n)
      +b1 = Dr.Syms.is_true(ss0, 3n)
      +u1 = Dr.Syms.u32(ss0, 2n)
      +xl = {Equal.trans(Cd.Val, xs, Ta.zip(fl, vs), Cf.alive(vs), q, alive.zip(fl, vs, Ar.arith.live(ds, k, i, hi, Fc.Arith.form{p0}, ha), sm)) : {xs == Cf.alive(vs) : Cd.Val}}
      {\{Some: \{Fc.Shape: +ps => +g => cl2 => By.maybe.of(List<&2, Dr.Sym>, Dr.Pars.fit(ps, ss0), m2 => A.Maybe.right(Dr.St.form(m2, Fc.Pars.nums(ps), g, Dr.St{run, fs, t, o}), x, env), em => Unit{}, +ys2 => em => {\{Tuple: +ws => \{Tuple: dw => \{Tuple: fl2 => lw => {\{Dr.Fit.ok: \{Tuple: +zs2 => \{Tuple: kz2 => \{Tuple: ns => ez2 => cl2(ys2, zs2, kz2, ns, (%ez2 : Cf.At(ps, _, x, n, k, gs); (vs, (fl2, (%xl : {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), _, gs) : Cd.Step}; e))))); \{}}; \{}}; \{}}; \{Dr.Fit.no: k02 => Unit{}; \{Dr.Fit.miss: +i2 => k02 => Ac.task.act(Dr.St{run, fs, t, o}, x, env, r, n, h, i2, k02); \{Dr.Fit.ask: +i2 => +u2 => +b => k02 => ask.if(Dr.Mode.has_plain(o), i2, u2, b, run, fs, t, o, x, env, r, n, h, k02, {==}); \{}}}}} : @f2: Dr.Fit -> @k02: Fitted(f2, Fc.Pars.nums(ps), ys2, t, x, r, ws) -> A.Maybe.right(Dr.St.form.of(f2, g, ys2, Dr.St{run, fs, t, o}), x, env)}(Dr.Args.fit(Fc.Pars.nums(ps), ys2, t), fits.ok(Fc.Pars.nums(ps), ys2, t, x, env, r, St.tab.of(run, fs, t, o, x, env, r, n, h), ws, dw, w, ev, Ki.le.trans(Wo.all(ws), Wo.all(vs), w, lw, l))); \{}}; \{}}; \{}} : @h12: Cf.Seen(ps, ys2, x, r, vs) -> A.Maybe.right(Dr.St.form.of(Dr.Args.fit(Fc.Pars.nums(ps), ys2, t), g, ys2, Dr.St{run, fs, t, o}), x, env)}(Cf.seen(ps, ss0, ys2, x, r, vs, em, d))); \{}}; \{None: cl2 => Unit{}; \{}}} : @m3: Maybe<&2, Fc.Shape> -> @cl2: Cf.Claim(m3, run, fs, t, o, x, env, r, n, k, gs) -> A.Maybe.right(Dr.St.sized(m3, ss0, Dr.St{run, fs, t, o}), x, env)}(Fc.Shape.of(p0, n1, m1, b1, u1), {\{Tuple: +p => \{Tuple: hp => e2 => Cf.table(p0, n1, m1, b1, u1, run, fs, t, o, x, env, r, n, h, k, gs, a, (%Cf.form.is(p, p0, e2) : Ps.Is(Bd.Defs.of(D.Env.book(R.Cx.env(x))), k, _); hp)); \{}}; \{}} : @g2: Ar.Prim.is(D.Env.book(R.Cx.env(x)), k, Fc.Arith.form{p0}) -> Cf.Claim(Fc.Shape.of(p0, n1, m1, b1, u1), run, fs, t, o, x, env, r, n, k, gs)}(Ar.arith.prim(D.Env.book(R.Cx.env(x)), k, i, hi, Fc.Arith.form{p0}, ha)))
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
