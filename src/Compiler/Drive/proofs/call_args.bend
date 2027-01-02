# Calls: law args.ok
# ==================

import Base
import ../../../Shared/shared.bend as Sd
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/lin.bend as L
import ../../Naive/proofs/nodes.bend as N
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_names.bend as Tn
import ./act_spec.bend as A
import ./info_spec.bend as Is
import ./name_pair.bend as Na
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_step.bend as Se
import ./code_name.bend as Co
import ./code_tail.bend as Tl
import ./call_defs.bend as Df
import ./call_few.bend as F
import ./call_arith.bend as Ar
import ./call_held.bend as He
import ./call_take.bend as Ta
import ./call_words.bend as Wo
import ./call_state.bend as Cs
import ./call_ret.bend as Re
import ./call_calc.bend as Ca
import ./call_goes.bend as Go
import ./loop_self.bend as Ls
import ../../../Shared/proofs/split.bend as By
import ./call_on.bend as Cal
import ../../Build/proofs/whole.bend as Who
import ../../Naive/impl.bend as Imp
import ../../Naive/proofs/ghost.bend as Gho
import ../../Naive/proofs/sigs.bend as Sig
import ../../Naive/proofs/pick.bend as Pic
import ../../Naive/proofs/arity.bend as Ari
import ./tab_fuel.bend as Tab
import ./loop_place.bend as Loo
import ../../Native/impl.bend as Imp2
import ./code_act.bend as Cod
import ./terms.bend as Te

# The def that K calls
# --------------------

# a call that is not wrong is one of a function
def call.use(m: Maybe<&2, Cd.Def>, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, -s: Cd.Step, -G: Type, e: {s == Cd.Step.call(m, xs, gs) : Cd.Step}, w: Kt.No(R.Step.is_wrong(s)),
  f: @+j: List<&2, Word(8n)> -> @+d: Bool -> @+c: Cd.Code -> @+q: {m == Some{Cd.Def.fun{j, d, c}} : Maybe<&2, Cd.Def>} -> @+k: {s == Cd.Step.next{Cd.State{c, Sy.one(xs), gs}} : Cd.Step} -> G) -> G:
  match m:
    case Some{Cd.Def.fun{+j, +d, +c}}:
      f(j, d, c, {==}, e)
    case Some{Cd.Def.run{_, _}}:
      Se.not.wrong(G, s, e, w)
    case None{}:
      Se.not.wrong(G, s, e, w)

# c is the code of the function k
def Coded(-kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>, -c: Cd.Code) -> Data:
  Sigma<&2, &2, List<&2, Word(8n)>, j => Sigma<&2, &2, Bool, d => {Cd.Def.find(kd, k) == Some{Cd.Def.fun{j, d, c}} : Maybe<&2, Cd.Def>}>>

# the code m that the optimizer has at hand is the one of the function k
def Has(m: Maybe<&2, Cd.Code>, -kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>) -> Data:
  match m:
    case Some{c}:
      Coded(kd, k, c)
    case None{}:
      Unit

def fun.has(d: Cd.Def, -kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>, h: {Cd.Def.find(kd, k) == Some{d} : Maybe<&2, Cd.Def>}) -> Has(Dr.Fun.code(d), kd, k):
  match d:
    case Cd.Def.fun{+j, +e, _}:
      (j, (e, h))
    case Cd.Def.run{_, _}:
      Unit{}

# what is known of the name k is so in the book of E
def Known(i: Maybe<&2, Fc.Info>, -E: D.Env, -k: List<&2, Word(8n)>) -> Data:
  R.Info.part(i, D.Info.of(D.Env.book(E), k))

def code.if(own: Bool, d: Cd.Def, i: Maybe<&2, Fc.Info>, +E: D.Env, +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(Cd.Def.name(d), k) == own : Bool}, h: {Cd.Def.find(D.Env.defs(E), Cd.Def.name(d)) == Some{d} : Maybe<&2, Cd.Def>}, kn: Known(i, E, k)) ->
  Has(Dr.Ctx.code.if(own, d, i), D.Env.defs(E), k):
  match own d i:
    case True{} +d0 _:
      fun.has(d0, D.Env.defs(E), k, (%Np.name.eq(Cd.Def.name(d0), k, e) : {Cd.Def.find(D.Env.defs(E), _) == Some{d0} : Maybe<&2, Cd.Def>}; h))
    case False{} _ Some{Fc.Info{+ds, +w, Some{Fc.Body{+z, +c}}, +a, +il}}:
      fun.has(c, D.Env.defs(E), k, Is.info.code(D.Env.book(E), k, Fc.Info{ds, w, Some{Fc.Body{z, c}}, a, il}, kn, z, c, {==}))
    case False{} _ Some{Fc.Info{_, _, Some{Fc.Body.val{_}}, _, _}}:
      Unit{}
    case False{} _ Some{Fc.Info{_, _, Some{Fc.Body.rec{_, _}}, _, _}}:
      Unit{}
    case False{} _ Some{Fc.Info{_, _, None{}, _, _}}:
      Unit{}
    case False{} _ None{}:
      Unit{}

def code.has(cx: Dr.Ctx, +i: Maybe<&2, Fc.Info>, +E: D.Env, +k: List<&2, Word(8n)>, own: R.Ctx.own(cx, E), kn: Known(i, E, k)) -> Has(Dr.Ctx.code(cx, i, k), D.Env.defs(E), k):
  match cx:
    case Dr.Ctx{_, +d, _}:
      code.if(Sd.Name.is_eq(Cd.Def.name(d), k), d, i, E, k, {==}, own, kn)

# States and acts
# ---------------

# the state goes on with the code c of the def k
def enter.at(+c: Cd.Code, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>,
  +a: St.Below(fs, x, r, gs), +b: R.is.defs(x, r, p, xs), +k0: {R.Cx.at(x, n) == R.call.find(x, k, xs, gs) : Cd.Step}, +m: R.Held(x, n, 2n, R.Hands(xs, gs)), q: Coded(R.Cx.defs(x), k, c)) ->
  R.Right(Dr.St.enter(Dr.St{Dr.Run.args{k, p}, fs, t, o}, c, [p]), x, env):
  St.ok.use(Dr.Run.args{k, p}, fs, t, o, x, env, r, n, R.Right(Dr.St.enter(Dr.St{Dr.Run.args{k, p}, fs, t, o}, c, [p]), x, env), h,
    tb => _ => w => _ => tk => pl => (r, (n, Cs.enter.ok(Dr.Run.args{k, p}, c, [p], fs, t, o, x, env, r, n, tb, gs, a, Sy.one(xs), Sy.syms.one(p, R.Cx.defs(x), r, xs, b), {\{Tuple: j => \{Tuple: d => q2 => (%q2 : {R.Cx.at(x, n) == Cd.Step.call(_, xs, gs) : Cd.Step}; k0); \{}}; \{}} : @h2: Coded(R.Cx.defs(x), k, c) -> {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c, Sy.one(xs), gs}} : Cd.Step}}(q), w,
      Wo.held.by(x, n, 2n, R.Hands(xs, gs), 4n, R.Gives(Sy.one(xs), gs), m,
        L.le([Wo.all(Sy.one(xs)), Wo.one(xs), Sp.Frames.words(gs)], [L.f.V7()], L.P{L.P{L.V{0n}, L.V{2n}}, L.C{2n}}, L.P{L.P{L.V{1n}, L.V{2n}}, L.C{4n}}, (Wo.all.one(xs), {==}))),
      tk, pl))))

def inline.ok(m: Maybe<&2, Cd.Code>, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>,
  +a: St.Below(fs, x, r, gs), +b: R.is.defs(x, r, p, xs), +k0: {R.Cx.at(x, n) == R.call.find(x, k, xs, gs) : Cd.Step}, +m2: R.Held(x, n, 2n, R.Hands(xs, gs)), q: Has(m, R.Cx.defs(x), k)) ->
  R.Act.is(Dr.St.inline(m, Dr.St{Dr.Run.args{k, p}, fs, t, o}, p), x, env):
  match m:
    case Some{+c}:
      enter.at(c, k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m2, q)
    case None{}:
      Unit{}

def or.ok(m: Maybe<&2, Dr.Act>, -other: Unit -> Dr.Act, -x: R.Cx, -env: Fl.Val, h: A.Maybe.right(m, x, env), g: R.Act.is(other(Unit{}), x, env)) -> R.Act.is(Dr.Act.or(m, other), x, env):
  match m:
    case Some{_}:
      h
    case None{}:
      g

# the code bd that can go in place of the call
def small.ok(bd: Maybe<&2, Fc.Body>, stays: Bool, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), +xs: Cd.Val,
  +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +b: R.is.defs(x, r, p, xs), +k0: {R.Cx.at(x, n) == R.call.find(x, k, xs, gs) : Cd.Step}, +m2: R.Held(x, n, 2n, R.Hands(xs, gs)),
  +i: Fc.Info, +hi: {R.of.book(x, k) == Some{i} : Maybe<&2, Fc.Info>}, hb: {Is.Info.body(i) == bd : Maybe<&2, Fc.Body>}) -> A.Maybe.right(Dr.St.small(bd, stays, k, p, Dr.St{Dr.Run.args{k, p}, fs, t, o}), x, env):
  match bd stays:
    case Some{Fc.Body{+z, Cd.Def.fun{+j, +d, +c}}} False{}:
      (enter.at(c, k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m2, (j, (d, Is.info.code(D.Env.book(R.Cx.env(x)), k, i, hi, z, Cd.Def.fun{j, d, c}, hb)))),
        (r, (n, Cs.stay.ok(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n, h))))
    case Some{Fc.Body{_, Cd.Def.fun{_, _, _}}} True{}:
      Unit{}
    case Some{Fc.Body{_, Cd.Def.run{_, _}}} _:
      Unit{}
    case Some{Fc.Body.rec{+z, Cd.Def.fun{+j, +d, +c}}} False{}:
      +t4: Dr.St = Dr.St{Dr.Run.args{k, p}, fs, t, o}
      -t3: Cd.Def = Cd.Def.fun{j, d, c}
      +t1 = D.Env.book(R.Cx.env(x))
      -t2 = Cd.Def.find(Who.Book.made(t1), k)
      By.bool(Dr.Sym.is_closed(p), b2 => A.Maybe.right(Dr.Act.if(b2, u => Dr.Act.ask{z, k, Dr.St.enter(t4, c, [p]), Dr.St.stay(t4)}), x, env), (enter.at(c, k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m2, (j, (d, {\{Df.Found.none: _ => e => Df.info.no({t2 == Some{t3} : Maybe<&2, Cd.Def>}, i, (%e : {_ == Some{i} : Maybe<&2, Fc.Info>}; hi)); \{Df.Found.def: +v => _ => g => e => (+j2 = Df.info(t1, k, v); +ij = {Df.info.inj(j2, i, (%e : {_ == Some{i} : Maybe<&2, Fc.Info>}; hi)) : {j2 == i : Fc.Info}}; (%Df.body.rec(Fc.Term.const(v, False{}), Bool.or(Fc.Copy.is(k), Nat.is_lt(0n, Fc.Term.left(v, k, Fc.Term.limit()))), Fc.Copy.is(k), Df.Rec(v, k), Df.code(t1, k, v), z, t3, (%Equal.sym(Fc.Info, j2, i, ij) : {Is.Info.body(_) == Some{Fc.Body.rec{z, t3}} : Maybe<&2, Fc.Body>}; hb : {Is.Info.body(j2) == Some{Fc.Body.rec{z, t3}} : Maybe<&2, Fc.Body>})) : {t2 == Some{_} : Maybe<&2, Cd.Def>}; g)); \{}}} : @f2: Df.Found<t1, k> -> {t2 == Some{t3} : Maybe<&2, Cd.Def>}}(Df.found(t1, k))))), (r, (n, Cs.stay.ok(t4, x, env, r, n, h)))), Unit{})
    case Some{Fc.Body.rec{_, Cd.Def.fun{_, _, _}}} True{}:
      Unit{}
    case Some{Fc.Body.rec{_, Cd.Def.run{_, _}}} _:
      Unit{}
    case Some{Fc.Body.val{_}} _:
      Unit{}
    case None{} _:
      Unit{}

# what holds of b and of no body holds of Drive's choice between them
def fit.or(b: Maybe<&2, Fc.Body>, runs: Cd.Def -> Bool, +num: Bool, -G: Maybe<&2, Fc.Body> -> Type, g: G(b), h: G(None{})) -> G(Dr.Body.fit(b, runs, u => num)):
  match b:
    case Some{Fc.Body{+z, +d}}:
      By.bool(Sd.Bool.then(Bool.or(Nat.is_le(z, Dr.Body.short()), Sd.Bool.then(Nat.is_le(z, Fc.Body.limit()), u => num)), u => Bool.not(runs(d))), ok => G(Dr.Body.when(ok, Fc.Body{z, d})), g, h)
    case Some{Fc.Body.val{_}}:
      g
    case Some{Fc.Body.rec{_, _}}:
      g
    case None{}:
      g

# as this, when the def is no instruction
def slow.ok(ar: Maybe<&2, Fc.Arith>, runs: Cd.Def -> Bool, +num: Bool, +bd: Maybe<&2, Fc.Body>, +stays: Bool, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), +xs: Cd.Val,
  +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +b: R.is.defs(x, r, p, xs), +k0: {R.Cx.at(x, n) == R.call.find(x, k, xs, gs) : Cd.Step}, +m2: R.Held(x, n, 2n, R.Hands(xs, gs)),
  +i: Fc.Info, +hi: {R.of.book(x, k) == Some{i} : Maybe<&2, Fc.Info>}, +hb: {Is.Info.body(i) == bd : Maybe<&2, Fc.Body>}) -> A.Maybe.right(Dr.St.small(Dr.Body.slow(ar, bd, runs, u => num), stays, k, p, Dr.St{Dr.Run.args{k, p}, fs, t, o}), x, env):
  match ar:
    case Some{_}:
      Unit{}
    case None{}:
      fit.or(bd, runs, num, z => A.Maybe.right(Dr.St.small(z, stays, k, p, Dr.St{Dr.Run.args{k, p}, fs, t, o}), x, env), small.ok(bd, stays, k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m2, i, hi, hb), Unit{})

# The call stays
# --------------

# the values vs at the atoms, as a list of Flow
def Vals(+as: List<&2, Fl.Atom>, -E: D.Env, +env: Fl.Val, -vs: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, us => Kt.P2({Fl.Atom.vals(env, as) == Some{us} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, us), vs))>

def each.vals(as: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val, vs: Cd.Val, h: Tl.Each(as, E, env, vs)) -> Vals(as, E, env, vs):
  match as vs:
    case Nil{} Cd.Val.nil{}:
      (Fl.Val.nil{}, ({==}, {==}))
    case Con{+b, +rest} Cd.Val.con{+v, +ys}:
      (p, q) = h
      -t1 = Fl.Atom.vals(env, rest)
      {\{Tuple: +u => \{Tuple: e => d => \{Tuple: +us => \{Tuple: e2 => d2 => (Fl.Val.con{u, us}, ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, b), Some{u}, e) : {Fl.Atom.vals.con(_, t1) == Some{Fl.Val.con{u, us}} : Maybe<&2, Fl.Val>}; (%Equal.sym(Maybe<&2, Fl.Val>, t1, Some{us}, e2) : {Fl.Atom.vals.con(Some{u}, _) == Some{Fl.Val.con{u, us}} : Maybe<&2, Fl.Val>}; {==} : {Fl.Atom.vals.con(Some{u}, t1) == Some{Fl.Val.con{u, us}} : Maybe<&2, Fl.Val>})), Sy.con.mk(D.Val.den(E, u), D.Val.den(E, us), v, ys, d, d2))); \{}}; \{}}; \{}}; \{}} : @h2: Sigma<&2, &2, Fl.Val, u2 => Kt.P2({Fl.Atom.val(env, b) == Some{u2} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, u2), v))> -> @g2: Vals(rest, E, env, ys) -> Vals(Con{b, rest}, E, env, Cd.Val.con{v, ys})}(Tn.vals.at(Fl.Atom.val(env, b), E, v, p), each.vals(rest, E, env, ys, q))
    case _ Cd.Val.tup{_, _, _}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case _ Cd.Val.lab{_}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case _ Cd.Val.rfl{}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case _ Cd.Val.opq{}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case _ Cd.Val.fun{_, _, _}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case _ Cd.Val.exp{_, _}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case _ Cd.Val.pap{_, _, _}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case Nil{} Cd.Val.con{_, _}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case Con{_, _} Cd.Val.nil{}:
      Empty.absurd(Vals(as, E, env, vs), h)

# the block ends with a call of the def d of the code c, whose arguments are ds
def end.ok(+as: List<&2, Fl.Atom>, +k: List<&2, Word(8n)>, +d: Cd.Def, +ds: List<&2, Bool>, +x: R.Cx, +env: Fl.Val, +n: Nat, +vs: Cd.Val, +gs: List<&2, Cd.Frame>, h: Tl.Each(as, R.Cx.env(x), env, vs), +w: Kt.Yes(Ks.Val.are_terms(vs)), +s: Ta.Same(ds, vs),
  +l: Ki.Lt(R.Cx.start(x), n), +q: {Cd.Def.find(R.Cx.defs(x), k) == Some{d} : Maybe<&2, Cd.Def>}, +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Dr.Def.code(d), Sy.one(Ta.zip(ds, vs)), gs}} : Cd.Step}, +m: R.Held(x, n, 2n, R.Hands(Ta.zip(ds, vs), gs)),
  +hd: {Fc.Info.args(R.of.book(x, k)) == ds : List<&2, Bool>}) -> R.End.is(Dr.End.call{k, as}, x, env, gs):
  -t1 = R.End.is(Dr.End.call{k, as}, x, env, gs)
  Ki.sig.use(Fl.Val, us => Kt.P2({Fl.Atom.vals(env, as) == Some{us} : Maybe<&2, Fl.Val>}, R.is.den(x, us, vs)), t1, each.vals(as, R.Cx.env(x), env, vs, h),
    us => p => Kt.both({Fl.Atom.vals(env, as) == Some{us} : Maybe<&2, Fl.Val>}, R.is.den(x, us, vs), t1, p, e => du => (us, (d, (e, (q, (%Equal.sym(List<&2, Bool>, Fc.Info.args(R.of.book(x, k)), ds, hd) : R.Calls(Dr.Def.entry(_, Dr.Def.code(d)), x, us, gs);
        Go.calls.ok(ds, Dr.Def.code(d), x, n, us, vs, gs, du, s, w, l, k0, m))))))))

# Fewer arguments than the def takes at once
# ------------------------------------------

# the node of the def k on the list p of arguments
def pap.den(+kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, +d: Bool, +p: Dr.Sym, +r: D.Rho(), +xs: Cd.Val, b: R.Is(D.Sym.den(kd, r, p), xs)) -> R.Is(D.Node.den(kd, r, Dr.Node.pap{k, d, p}), Cd.Val.pap{k, d, xs}):
  %Equal.sym(Maybe<&2, Cd.Val>, D.Sym.den(kd, r, p), Some{xs}, b) : R.Is(D.Val.map(_, z => Cd.Val.pap{k, d, z}), Cd.Val.pap{k, d, xs})
  {==}

def of.ok(f: Dr.Take, i: Maybe<&2, Fc.Info>, +cx: Dr.Ctx, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), own: R.Ctx.own(cx, R.Cx.env(x)),
  +kn: Known(i, R.Cx.env(x), k), w: R.Fine(x, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +b: R.Is(D.Sym.den(R.Cx.defs(x), r, p), xs), +k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs) : Cd.Step},
  +m: R.Held(x, n, 2n, R.Hands(xs, gs)), tk: Ta.Took(f, Fc.Info.args(i), R.Cx.defs(x), r, xs)) -> R.Act.is(Dr.St.args.of(f, i, cx, Dr.St{Dr.Run.args{k, p}, fs, t, o}, k, p), x, env):
  match f i:
    case Dr.Take.all{+ss} Some{Fc.Info{+ds, +n0, +bd, +ar, +il}}:
      (+vs, q1) = tk
      Ki.p3.use(R.Is(D.Syms.den(R.Cx.defs(x), r, ss), vs), {xs == Ta.zip(ds, vs) : Cd.Val}, Ta.Same(ds, vs), R.Act.is(Dr.St.args.of(f, i, cx, Dr.St{Dr.Run.args{k, p}, fs, t, o}, k, p), x, env), q1,
        +dv => +e => +s => (+st = {Dr.St{Dr.Run.args{k, p}, fs, t, o} : Dr.St}; +ds2 = Fc.Info.args(Some{Fc.Info{ds, n0, bd, ar, il}}); +f2 = Sp.Frames.words(gs); or.ok(Dr.St.arith(Dr.Arith.unless(Dr.Mode.stays(o), ar), ss, st), u2 => Dr.Act.or(Dr.St.small(Dr.Body.slow(ar, bd, d4 => Dr.Ctx.runs(cx, Dr.Info.chain(Some{Fc.Info{ds, n0, bd, ar, il}}), d4), u2 => Dr.Syms.have_num(Fc.Info.args(Some{Fc.Info{ds, n0, bd, ar, il}}), ss, t)), Dr.Mode.stays(o), k, p, st), u2 => Dr.St.self(Dr.Ctx.loop(cx, k, ds2, ss, t), st, ss, k)), x, env, By.bool(Dr.Mode.stays(o), stays => A.Maybe.right(Dr.St.arith(Dr.Arith.unless(stays, ar), ss, st), x, env), Unit{}, Ca.arith.ok(ar, ss, Dr.Run.args{k, p}, fs, t, o, x, env, r, n, h, k, Fc.Info{ds, n0, bd, ar, il}, kn, {==}, gs, a, vs, dv, xs, k0, e, s, R.Hands(xs, gs), (n, Ru.held.more(x, n, 2n, 6n, R.Hands(xs, gs), m)), Kt.le.trans(Wo.all(vs), Wo.one(xs), R.Hands(xs, gs), (%Equal.sym(Cd.Val, xs, Ta.zip(ds2, vs), e) : Ki.Le(Wo.all(vs), Wo.one(_)); Wo.all.zip(ds2, vs, s)), Kt.le.add(Wo.one(xs), f2)))), or.ok(Dr.St.small(Dr.Body.slow(ar, bd, d4 => Dr.Ctx.runs(cx, Dr.Info.chain(Some{Fc.Info{ds, n0, bd, ar, il}}), d4), u2 => Dr.Syms.have_num(Fc.Info.args(Some{Fc.Info{ds, n0, bd, ar, il}}), ss, t)), Dr.Mode.stays(o), k, p, st), u2 => Dr.St.self(Dr.Ctx.loop(cx, k, ds2, ss, t), st, ss, k), x, env, slow.ok(ar, d4 => Dr.Ctx.runs(cx, Dr.Info.chain(Some{Fc.Info{ds, n0, bd, ar, il}}), d4), Dr.Syms.have_num(Fc.Info.args(Some{Fc.Info{ds, n0, bd, ar, il}}), ss, t), bd, Dr.Mode.stays(o), k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m, Fc.Info{ds, n0, bd, ar, il}, kn, {==}), Ls.loop.use(cx, k, ds2, ss, t, l3 => R.Act.is(Dr.St.self(l3, Dr.St{Dr.Run.args{k, p}, fs, t, o}, ss, k), x, env), call.use(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds2, vs), gs, R.Cx.at(x, n), R.Act.is(Dr.St.tail(Dr.St{Dr.Run.args{k, p}, fs, t, o}, Dr.Mode.goes(o), ss, Dr.Fin.call{k}), x, env), (%e : {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), _, gs) : Cd.Step}; k0), w, j => d22 => c => q13 => k1 => St.ok.use(Dr.Run.args{k, p}, fs, t, o, x, env, r, n, R.Act.is(Dr.St.tail(Dr.St{Dr.Run.args{k, p}, fs, t, o}, Dr.Mode.goes(o), ss, Dr.Fin.call{k}), x, env), h, _ => _ => went2 => _ => _ => _ => Tl.tail.ok(Dr.Run.args{k, p}, fs, t, o, Dr.Mode.goes(o), ss, Dr.Fin.call{k}, x, env, r, n, h, gs, a, vs, dv, as => ea => ws => go => end.ok(as, k, Cd.Def.fun{j, d22, c}, ds2, x, env, n, vs, gs, ea, ws, s, (%go : R.Went(_, x, n); went2), q13, k1, (%e : R.Held(x, n, 2n, R.Hands(_, gs)); m), Equal.cong(Maybe<&2, Fc.Info>, List<&2, Bool>, z => Fc.Info.args(z), D.Info.of(D.Env.book(R.Cx.env(x)), k), Some{Fc.Info{ds, n0, bd, ar, il}}, kn))))), ks => b22 => Ls.round.ok(ks, ds2, k, p, fs, t, o, x, env, r, n, h, vs, gs, a, (%e : {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), _, gs) : Cd.Step}; k0), (%e : R.Held(x, n, 2n, R.Hands(_, gs)); m), ss, dv, s, b22))))))
    case Dr.Take.some{+m0, +p2, +d, +y} Some{Fc.Info{+ds, +n0, +bd, +ar, +il}}:
      (+ys, q1) = tk
      (+v, q2) = q1
      (+b2, q3) = q2
      (+c2, q4) = q3
      (+q, q5) = q4
      (+pp, q6) = q5
      (+d0, q7) = q6
      (+pr, q8) = q7
      (+e, q9) = q8
      (+es, q10) = q9
      (+g, q11) = q10
      (+l, ft) = q11
      %Equal.sym(Bool, Maybe.default(&2, Bool, List.get(&2, Bool, ds, 1n+m0), False{}), e, Ta.next.flag(ds, m0, d0, pr, e, es, g, l)) :
        R.Act.is(Dr.St.args.some(d3 => Dr.Ctx.runs(cx, il, d3), Nat.is_lt(m0, n0), _, bd, Dr.St{Dr.Run.args{k, p}, fs, t, o}, k, p, d, p2, y), x, env)
      By.bool(Nat.is_lt(m0, n0), few => @l2: {Nat.is_lt(F.len(pr), F.Info.few(Fc.Info{ds, n0, bd, ar, il})) == few : Bool} -> R.Act.is(Dr.St.args.some(d32 => Dr.Ctx.runs(cx, il, d32), few, e, bd, Dr.St{Dr.Run.args{k, p}, fs, t, o}, k, p, d, p2, y), x, env), l2 => (+v2 = {Cd.Val.pap{k, e, xs} : Cd.Val}; +q12 = D.Rho.snoc(r, Some{v2}); Re.ret.ok(Dr.Tab.node(t, Dr.Node.pap{k, e, p}, Dr.Sort.any{}), Dr.Run.args{k, p}, fs, t, o, x, env, r, n, h, v2, Na.node.makes(t, x, env, r, St.tab.of(Dr.Run.args{k, p}, fs, t, o, x, env, r, n, h), Dr.Node.pap{k, e, p}, Dr.Sort.any{}, v2, {==}, Unit{}, pap.den(R.Cx.defs(x), k, e, p, q12, xs, T.sym.grow(R.Cx.defs(x), r, q12, Na.grown.snoc(r, Some{v2}), p, xs, b)), Unit{}), gs, a, He.gave(x, n, Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs), v2, gs, k0, F.few(D.Env.book(R.Cx.env(x)), k, Fc.Info{ds, n0, bd, ar, il}, kn, d0, pr, e, es, g, l2, xs, ft, gs)))), l2 => or.ok(Dr.St.small(Dr.Body.fit(bd, d32 => Dr.Ctx.runs(cx, il, d32), u => False{}), Dr.Mode.stays(o), k, p, Dr.St{Dr.Run.args{k, p}, fs, t, o}), u => Dr.Act.step{Dr.St.part.call(Dr.St{Dr.Run.args{k, p}, fs, t, o}, k, d, p2, y)}, x, env, slow.ok(None{}, d32 => Dr.Ctx.runs(cx, il, d32), False{}, bd, Dr.Mode.stays(o), k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m, Fc.Info{ds, n0, bd, ar, il}, kn, {==}), (+kd = R.Cx.defs(x); +w2 = {Cd.Val.pap{k, d, ys} : Cd.Val}; +r2 = D.Rho.snoc(r, Some{w2}); +g2 = {Na.grown.snoc(r, Some{w2}) : R.Grown(r, r2)}; +t2 = Dr.Tab.add(t, Dr.Ent{None{}, Dr.Node.pap{k, d, p2}, Dr.Sort.any{}, None{}}); +e2 = {(%q : {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(kd, k), _, gs) : Cd.Step}; k0) : {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(ys, N.ar(d, v, Cd.Val.nil{})), gs) : Cd.Step}}; +tb = St.tab.of(Dr.Run.args{k, p}, fs, t, o, x, env, r, n, h); St.ok.use(Dr.Run.args{k, p}, fs, t, o, x, env, r, n, R.Right(Dr.St.part.call(Dr.St{Dr.Run.args{k, p}, fs, t, o}, k, d, p2, y), x, env), h, _ => _ => went => _ => tk2 => pl => (r2, (n, Cs.stay.ok(Dr.St{Dr.Run.app{d, Dr.Tab.next(t), y}, fs, t2, o}, x, env, r2, n, Cs.st.app(d, Dr.Tab.next(t), y, fs, t2, o, x, env, r2, n, T.tab.add(t, x, env, r, tb, Dr.Ent{None{}, Dr.Node.pap{k, d, p2}, Dr.Sort.any{}, None{}}, w2, ({==}, (Unit{}, (pap.den(kd, k, d, p2, r2, ys, T.sym.grow(kd, r, r2, g2, p2, ys, b2)), (Unit{}, (Unit{}, Unit{})))))), gs, T.frs.grow(kd, r, r2, g2, fs, R.Cx.frames(x), gs, a), w2, Co.next.den(t, x, env, r, tb, w2), v, T.sym.grow(kd, r, r2, g2, y, v, c2), Equal.trans(Cd.Step, R.Cx.at(x, n), Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(ys, N.ar(d, v, Cd.Val.nil{})), gs), Cd.Step.app(kd, d, w2, v, gs), e2, Equal.sym(Cd.Step, Cd.Step.app(kd, d, w2, v, gs), Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(ys, N.ar(d, v, Cd.Val.nil{})), gs), By.bool(d, d2 => {Cd.Step.app(kd, d2, Cd.Val.pap{k, d2, ys}, v, gs) == Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(ys, N.ar(d2, v, Cd.Val.nil{})), gs) : Cd.Step}, {==}, {==}))), went, Wo.held.by(x, n, 2n, R.Hands(xs, gs), 0n, Nat.add(Nat.add(Wo.one(w2), Wo.one(v)), Sp.Frames.words(gs)), m, L.le([Wo.one(w2), Wo.one(v), Sp.Frames.words(gs), Wo.one(xs)], [L.F{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}}], L.P{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.C{2n}}, L.P{L.P{L.V{3n}, L.V{2n}}, L.C{0n}}, ((%Equal.sym(Cd.Val, xs, Cd.Val.append(ys, N.ar(d, v, Cd.Val.nil{})), q) : Ki.Le(2n+Nat.add(Wo.in(ys), Wo.one(v)), Wo.one(_)); Wo.snoc.ge(ys, pp, d, v)), {==}))), St.tasks.grow(St.tasks(o), r, r2, g2, tk2), pl))))))))((%Equal.sym(Nat, F.len(pr), m0, l) : {Nat.is_lt(_, n0) == Nat.is_lt(m0, n0) : Bool}; {==}))
    case Dr.Take.all{_} None{}:
      inline.ok(Dr.Ctx.code(cx, i, k), k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m, code.has(cx, i, R.Cx.env(x), k, own, kn))
    case Dr.Take.some{_, _, _, _} None{}:
      inline.ok(Dr.Ctx.code(cx, i, k), k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m, code.has(cx, i, R.Cx.env(x), k, own, kn))
    case Dr.Take.end{} +i0:
      inline.ok(Dr.Ctx.code(cx, i0, k), k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m, code.has(cx, i0, R.Cx.env(x), k, own, kn))
    case Dr.Take.no{} +i0:
      inline.ok(Dr.Ctx.code(cx, i0, k), k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m, code.has(cx, i0, R.Cx.env(x), k, own, kn))

def args.ok(+cx: Dr.Ctx, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), own: R.Ctx.own(cx, R.Cx.env(x)),
  +kn: Known(Dr.Ctx.info(cx, k), R.Cx.env(x), k), w: R.Fine(x, n)) -> R.Act.is(Dr.St.args(cx, Dr.St{Dr.Run.args{k, p}, fs, t, o}, k, p), x, env):
  Cs.args.use(k, p, fs, t, o, x, env, r, n, R.Act.is(Dr.St.args(cx, Dr.St{Dr.Run.args{k, p}, fs, t, o}, k, p), x, env), h,
    xs => gs => a => b => k0 => m => of.ok(Dr.Args.take(Fc.Info.args(Dr.Ctx.info(cx, k)), p), Dr.Ctx.info(cx, k), cx, k, p, fs, t, o, x, env, r, n, h, own, kn, w, xs, gs, a, b, k0, m,
      Ta.take.ok(Fc.Info.args(Dr.Ctx.info(cx, k)), p, R.Cx.defs(x), r, xs, b)))

# LAW: what the optimizer does with a call of the def k is right
def A.args.ok(x, cx, hc, k, p, fs, t, o, env, r, n, h, hn):
  (own, kn) = hc
  (w, _) = hn
  args.ok(cx, k, p, fs, t, o, x, env, r, n, h, own, kn(k), w)
