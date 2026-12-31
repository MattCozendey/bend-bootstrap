# Calls: law args.ok
# ==================

import Base
import ../../shared.bend as Cfg
import ../../../Shared/shared.bend as Sd
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../../Shared/proofs/lin.bend as Li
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

# The def that K calls
# --------------------

# a call that is not wrong is one of a function
def call.use(m: Maybe<&2, Cd.Def>, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, -s: Cd.Step, -G: Type, e: {s == Cd.Step.call(m, xs, gs) : Cd.Step}, w: {R.Step.is_wrong(s) == False{} : Bool},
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

# so K goes to c
def coded.at(+kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, +c: Cd.Code, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, -s: Cd.Step, e: {s == Cd.Step.call(Cd.Def.find(kd, k), xs, gs) : Cd.Step}, h: Coded(kd, k, c)) -> {s == Cd.Step.next{Cd.State{c, Sy.one(xs), gs}} : Cd.Step}:
  (+j, p) = h
  (+d, q) = p
  (%q : {s == Cd.Step.call(_, xs, gs) : Cd.Step}; e)

# the code m that the optimizer has at hand is the one of the function k
def Has(m: Maybe<&2, Cd.Code>, -kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>) -> Data:
  match m:
    case Some{c}:
      Coded(kd, k, c)
    case None{}:
      Unit

def fun.has(d: Cd.Def, -kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>, h: {Cd.Def.find(kd, k) == Some{d} : Maybe<&2, Cd.Def>}) -> Has(Dr.Fun.code(d), kd, k):
  match d:
    case Cd.Def.fun{+j, +e, +c}:
      (j, (e, h))
    case Cd.Def.run{_, _}:
      Unit{}

# what is known of the name k is so in the book of E
def Known(~limits: Cfg.Limits, i: Maybe<&2, Fc.Info>, -E: D.Env, -k: List<&2, Word(8n)>) -> Data:
  R.Info.part(i, D.Info.of(~limits, D.Env.book(E), k))

def code.if(~limits: Cfg.Limits, own: Bool, d: Cd.Def, i: Maybe<&2, Fc.Info>, +E: D.Env, +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(Cd.Def.name(d), k) == own : Bool}, h: {Cd.Def.find(D.Env.defs(E), Cd.Def.name(d)) == Some{d} : Maybe<&2, Cd.Def>}, kn: Known(~limits, i, E, k)) ->
  Has(Dr.Ctx.code.if(own, d, i), D.Env.defs(E), k):
  match own d i:
    case True{} +d0 _:
      fun.has(d0, D.Env.defs(E), k, (%Np.name.eq(Cd.Def.name(d0), k, e) : {Cd.Def.find(D.Env.defs(E), _) == Some{d0} : Maybe<&2, Cd.Def>}; h))
    case False{} _ Some{Fc.Info{+ds, +w, Some{Fc.Body{+z, +c}}, +a, +il}}:
      fun.has(c, D.Env.defs(E), k, Is.info.code(~limits, D.Env.book(E), k, Fc.Info{ds, w, Some{Fc.Body{z, c}}, a, il}, kn, z, c, {==}))
    case False{} _ Some{Fc.Info{_, _, Some{Fc.Body.val{_}}, _, _}}:
      Unit{}
    case False{} _ Some{Fc.Info{_, _, Some{Fc.Body.rec{_, _}}, _, _}}:
      Unit{}
    case False{} _ Some{Fc.Info{_, _, None{}, _, _}}:
      Unit{}
    case False{} _ None{}:
      Unit{}

def code.has(~limits: Cfg.Limits, cx: Dr.Ctx, +i: Maybe<&2, Fc.Info>, +E: D.Env, +k: List<&2, Word(8n)>, own: R.Ctx.own(cx, E), kn: Known(~limits, i, E, k)) -> Has(Dr.Ctx.code(cx, i, k), D.Env.defs(E), k):
  match cx:
    case Dr.Ctx{_, +d, _}:
      code.if(~limits, Sd.Name.is_eq(Cd.Def.name(d), k), d, i, E, k, {==}, own, kn)

# States and acts
# ---------------

# the state goes on with the code c of the def k
def enter.at(~limits: Cfg.Limits, +c: Cd.Code, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>,
  +a: St.Below(fs, x, r, gs), +b: R.Is(D.Sym.den(R.Cx.defs(x), r, p), xs), +k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs) : Cd.Step}, +m: R.Held(x, n, 2n, R.Hands(xs, gs)), q: Coded(R.Cx.defs(x), k, c)) ->
  R.Right(Dr.St.enter(~limits, Dr.St{Dr.Run.args{k, p}, fs, t, o}, c, [p]), x, env):
  St.ok.use(Dr.Run.args{k, p}, fs, t, o, x, env, r, n, R.Right(Dr.St.enter(~limits, Dr.St{Dr.Run.args{k, p}, fs, t, o}, c, [p]), x, env), h,
    tb => _ => w => _ => tk => pl => (r, (n, Cs.enter.ok(~limits, Dr.Run.args{k, p}, c, [p], fs, t, o, x, env, r, n, tb, gs, a, Sy.one(xs), Sy.syms.one(p, R.Cx.defs(x), r, xs, b), coded.at(R.Cx.defs(x), k, c, xs, gs, R.Cx.at(x, n), k0, q), w,
      Wo.held.by(x, n, 2n, R.Hands(xs, gs), 4n, R.Gives(Sy.one(xs), gs), m,
        Li.lin([Wo.all(Sy.one(xs)), Wo.one(xs), Sp.Frames.words(gs)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.k{4n}}, {==}, (Wo.all.one(xs), {==}))),
      tk, pl))))

def inline.ok(~limits: Cfg.Limits, m: Maybe<&2, Cd.Code>, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>,
  +a: St.Below(fs, x, r, gs), +b: R.Is(D.Sym.den(R.Cx.defs(x), r, p), xs), +k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs) : Cd.Step}, +m2: R.Held(x, n, 2n, R.Hands(xs, gs)), q: Has(m, R.Cx.defs(x), k)) ->
  R.Act.is(Dr.St.inline(~limits, m, Dr.St{Dr.Run.args{k, p}, fs, t, o}, p), x, env):
  match m:
    case Some{+c}:
      enter.at(~limits, c, k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m2, q)
    case None{}:
      Unit{}

def or.ok(m: Maybe<&2, Dr.Act>, -other: Unit -> Dr.Act, -x: R.Cx, -env: Fl.Val, h: A.Maybe.right(m, x, env), g: R.Act.is(other(Unit{}), x, env)) -> R.Act.is(Dr.Act.or(m, other), x, env):
  match m:
    case Some{_}:
      h
    case None{}:
      g

def if.ok(b: Bool, -f: Unit -> Dr.Act, -x: R.Cx, +env: Fl.Val, g: R.Act.is(f(Unit{}), x, env)) -> A.Maybe.right(Dr.Act.if(b, f), x, env):
  match b:
    case True{}:
      g
    case False{}:
      Unit{}

# the code bd that can go in place of the call
def small.ok(~limits: Cfg.Limits, bd: Maybe<&2, Fc.Body>, stays: Bool, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), +xs: Cd.Val,
  +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +b: R.Is(D.Sym.den(R.Cx.defs(x), r, p), xs), +k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs) : Cd.Step}, +m2: R.Held(x, n, 2n, R.Hands(xs, gs)),
  +i: Fc.Info, +hi: {D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k) == Some{i} : Maybe<&2, Fc.Info>}, hb: {Is.Info.body(i) == bd : Maybe<&2, Fc.Body>}) -> A.Maybe.right(Dr.St.small(~limits, bd, stays, k, p, Dr.St{Dr.Run.args{k, p}, fs, t, o}), x, env):
  match bd stays:
    case Some{Fc.Body{+z, Cd.Def.fun{+j, +d, +c}}} False{}:
      (enter.at(~limits, c, k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m2, (j, (d, Is.info.code(~limits, D.Env.book(R.Cx.env(x)), k, i, hi, z, Cd.Def.fun{j, d, c}, hb)))),
        (r, (n, Cs.stay.ok(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n, h))))
    case Some{Fc.Body{_, Cd.Def.fun{_, _, _}}} True{}:
      Unit{}
    case Some{Fc.Body{_, Cd.Def.run{_, _}}} _:
      Unit{}
    case Some{Fc.Body.rec{+z, Cd.Def.fun{+j, +d, +c}}} False{}:
      if.ok(Dr.Sym.is_closed(~limits, p), u => Dr.Act.ask{z, k, Dr.St.enter(~limits, Dr.St{Dr.Run.args{k, p}, fs, t, o}, c, [p]), Dr.St.stay(Dr.St{Dr.Run.args{k, p}, fs, t, o})}, x, env,
        (enter.at(~limits, c, k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m2, (j, (d, Df.info.rec(~limits, D.Env.book(R.Cx.env(x)), k, i, hi, z, Cd.Def.fun{j, d, c}, hb)))),
          (r, (n, Cs.stay.ok(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n, h)))))
    case Some{Fc.Body.rec{_, Cd.Def.fun{_, _, _}}} True{}:
      Unit{}
    case Some{Fc.Body.rec{_, Cd.Def.run{_, _}}} _:
      Unit{}
    case Some{Fc.Body.val{_}} _:
      Unit{}
    case None{} _:
      Unit{}

def when.or(ok: Bool, +b: Fc.Body, -G: Maybe<&2, Fc.Body> -> Type, g: G(Some{b}), h: G(None{})) -> G(Dr.Body.when(ok, b)):
  match ok:
    case True{}:
      g
    case False{}:
      h

# what holds of b and of no body holds of Drive's choice between them
def fit.or(~limits: Cfg.Limits, b: Maybe<&2, Fc.Body>, runs: Cd.Def -> Bool, +num: Bool, -G: Maybe<&2, Fc.Body> -> Type, g: G(b), h: G(None{})) -> G(Dr.Body.fit(~limits, b, runs, u => num)):
  match b:
    case Some{Fc.Body{+z, +d}}:
      when.or(Dr.Bool.all(Bool.or(Nat.is_le(z, Cfg.limit(~Dr.Body.short(limits))), Dr.Bool.all(Nat.is_le(z, Cfg.limit(~Fc.Body.limit(limits))), u => num)), u => Bool.not(runs(d))), Fc.Body{z, d}, G, g, h)
    case Some{Fc.Body.val{_}}:
      g
    case Some{Fc.Body.rec{_, _}}:
      g
    case None{}:
      g

# as this, when the def is no instruction
def slow.ok(~limits: Cfg.Limits, ar: Maybe<&2, Fc.Arith>, runs: Cd.Def -> Bool, +num: Bool, +bd: Maybe<&2, Fc.Body>, +stays: Bool, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), +xs: Cd.Val,
  +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +b: R.Is(D.Sym.den(R.Cx.defs(x), r, p), xs), +k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs) : Cd.Step}, +m2: R.Held(x, n, 2n, R.Hands(xs, gs)),
  +i: Fc.Info, +hi: {D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k) == Some{i} : Maybe<&2, Fc.Info>}, +hb: {Is.Info.body(i) == bd : Maybe<&2, Fc.Body>}) -> A.Maybe.right(Dr.St.small(~limits, Dr.Body.slow(~limits, ar, bd, runs, u => num), stays, k, p, Dr.St{Dr.Run.args{k, p}, fs, t, o}), x, env):
  match ar:
    case Some{_}:
      Unit{}
    case None{}:
      fit.or(~limits, bd, runs, num, z => A.Maybe.right(Dr.St.small(~limits, z, stays, k, p, Dr.St{Dr.Run.args{k, p}, fs, t, o}), x, env), small.ok(~limits, bd, stays, k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m2, i, hi, hb), Unit{})

# The call stays
# --------------

# the values vs at the atoms, as a list of Flow
def Vals(+as: List<&2, Fl.Atom>, -E: D.Env, +env: Fl.Val, -vs: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, us => R.P2({Fl.Atom.vals(env, as) == Some{us} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, us), vs))>

def vals.con(+b: Fl.Atom, +as: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val, +v: Cd.Val, +ys: Cd.Val, h: Sigma<&2, &2, Fl.Val, u => R.P2({Fl.Atom.val(env, b) == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, u), v))>, g: Vals(as, E, env, ys)) ->
  Vals(Con{b, as}, E, env, Cd.Val.con{v, ys}):
  (+u, p) = h
  (e, d) = p
  (+us, q) = g
  (e2, d2) = q
  (Fl.Val.con{u, us}, ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, b), Some{u}, e) : {Fl.Atom.vals.con(_, Fl.Atom.vals(env, as)) == Some{Fl.Val.con{u, us}} : Maybe<&2, Fl.Val>};
    (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, as), Some{us}, e2) : {Fl.Atom.vals.con(Some{u}, _) == Some{Fl.Val.con{u, us}} : Maybe<&2, Fl.Val>}; {==} : {Fl.Atom.vals.con(Some{u}, Fl.Atom.vals(env, as)) == Some{Fl.Val.con{u, us}} : Maybe<&2, Fl.Val>})),
    Sy.con.mk(D.Val.den(E, u), D.Val.den(E, us), v, ys, d, d2)))

def each.vals(as: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val, vs: Cd.Val, h: Tl.Each(as, E, env, vs)) -> Vals(as, E, env, vs):
  match as vs:
    case Nil{} Cd.Val.nil{}:
      (Fl.Val.nil{}, ({==}, {==}))
    case Con{+b, +rest} Cd.Val.con{+v, +ys}:
      (p, q) = h
      vals.con(b, rest, E, env, v, ys, Tn.vals.at(Fl.Atom.val(env, b), E, v, p), each.vals(rest, E, env, ys, q))
    case Nil{} Cd.Val.tup{_, _, _}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case Nil{} Cd.Val.lab{_}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case Nil{} Cd.Val.rfl{}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case Nil{} Cd.Val.opq{}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case Nil{} Cd.Val.fun{_, _, _}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case Nil{} Cd.Val.exp{_, _}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case Nil{} Cd.Val.pap{_, _, _}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case Nil{} Cd.Val.con{_, _}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case Con{_, _} Cd.Val.tup{_, _, _}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case Con{_, _} Cd.Val.lab{_}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case Con{_, _} Cd.Val.rfl{}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case Con{_, _} Cd.Val.opq{}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case Con{_, _} Cd.Val.fun{_, _, _}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case Con{_, _} Cd.Val.exp{_, _}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case Con{_, _} Cd.Val.pap{_, _, _}:
      Empty.absurd(Vals(as, E, env, vs), h)
    case Con{_, _} Cd.Val.nil{}:
      Empty.absurd(Vals(as, E, env, vs), h)

# the block ends with a call of the def d of the code c, whose arguments are ds
def end.ok(~limits: Cfg.Limits, +as: List<&2, Fl.Atom>, +k: List<&2, Word(8n)>, +d: Cd.Def, +ds: List<&2, Bool>, +x: R.Cx, +env: Fl.Val, +n: Nat, +vs: Cd.Val, +gs: List<&2, Cd.Frame>, h: Tl.Each(as, R.Cx.env(x), env, vs), +w: R.True(Ks.Val.are_terms(vs)), +s: Ta.Same(ds, vs),
  +l: Ki.Lt(R.Cx.start(x), n), +q: {Cd.Def.find(R.Cx.defs(x), k) == Some{d} : Maybe<&2, Cd.Def>}, +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Dr.Def.code(d), Sy.one(Ta.zip(ds, vs)), gs}} : Cd.Step}, +m: R.Held(x, n, 2n, R.Hands(Ta.zip(ds, vs), gs)),
  +hd: {D.Args.of(D.Env.book(R.Cx.env(x)), k) == ds : List<&2, Bool>}) -> R.End.is(Dr.End.call{k, as}, x, env, gs):
  Ki.sig.use(Fl.Val, us => R.P2({Fl.Atom.vals(env, as) == Some{us} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), us), vs)), R.End.is(Dr.End.call{k, as}, x, env, gs), each.vals(as, R.Cx.env(x), env, vs, h),
    us => p => Ki.p2.use({Fl.Atom.vals(env, as) == Some{us} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), us), vs), R.End.is(Dr.End.call{k, as}, x, env, gs), p,
      e => du => (us, (d, (e, (q, (%Equal.sym(List<&2, Bool>, D.Args.of(D.Env.book(R.Cx.env(x)), k), ds, hd) : R.Calls(Dr.Def.entry(_, Dr.Def.code(d)), x, us, gs);
        Go.calls.ok(ds, Dr.Def.code(d), x, n, us, vs, gs, du, s, w, l, k0, m))))))))

def tail.ok(~limits: Cfg.Limits, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), +ds: List<&2, Bool>, +vs: Cd.Val, +gs: List<&2, Cd.Frame>,
  +a: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, vs), gs) : Cd.Step}, +m: R.Held(x, n, 2n, R.Hands(Ta.zip(ds, vs), gs)), w: R.Fine(x, n), +ss: List<&2, Dr.Sym>, +dv: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), vs),
  +s: Ta.Same(ds, vs), +hd: {D.Args.of(D.Env.book(R.Cx.env(x)), k) == ds : List<&2, Bool>}) -> R.Act.is(Dr.St.tail(~limits, Dr.St{Dr.Run.args{k, p}, fs, t, o}, Dr.Mode.goes(o), ss, Dr.Fin.call{k}), x, env):
  call.use(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, vs), gs, R.Cx.at(x, n), R.Act.is(Dr.St.tail(~limits, Dr.St{Dr.Run.args{k, p}, fs, t, o}, Dr.Mode.goes(o), ss, Dr.Fin.call{k}), x, env), k0, w,
    j => d => c => q => k1 => St.ok.use(Dr.Run.args{k, p}, fs, t, o, x, env, r, n, R.Act.is(Dr.St.tail(~limits, Dr.St{Dr.Run.args{k, p}, fs, t, o}, Dr.Mode.goes(o), ss, Dr.Fin.call{k}), x, env), h,
      _ => _ => went => _ => _ => _ => Tl.tail.ok(~limits, Dr.Run.args{k, p}, fs, t, o, Dr.Mode.goes(o), ss, Dr.Fin.call{k}, x, env, r, n, h, gs, a, vs, dv, Cs.args.plain(k, p, fs, t, o, x, env, r, n, h, gs, a),
        as => ea => ws => go => end.ok(~limits, as, k, Cd.Def.fun{j, d, c}, ds, x, env, n, vs, gs, ea, ws, s, (%go : R.Went(_, x, n); went), q, k1, m, hd))))

# Fewer arguments than the def takes at once
# ------------------------------------------

# the node of the def k on the list p of arguments
def pap.den(+kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, +d: Bool, +p: Dr.Sym, +r: D.Rho(), +xs: Cd.Val, b: R.Is(D.Sym.den(kd, r, p), xs)) -> R.Is(D.Node.den(kd, r, Dr.Node.pap{k, d, p}), Cd.Val.pap{k, d, xs}):
  %Equal.sym(Maybe<&2, Cd.Val>, D.Sym.den(kd, r, p), Some{xs}, b) : R.Is(D.Val.map(_, z => Cd.Val.pap{k, d, z}), Cd.Val.pap{k, d, xs})
  {==}

# a def that looks into none of its arguments gives itself with them
def few.ok(~limits: Cfg.Limits, +e: Bool, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>,
  +a: St.Below(fs, x, r, gs), +b: R.Is(D.Sym.den(R.Cx.defs(x), r, p), xs), +k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs) : Cd.Step}, +i: Fc.Info, +hi: {D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k) == Some{i} : Maybe<&2, Fc.Info>},
  +d0: Bool, +pr: List<&2, Bool>, +es: List<&2, Bool>, +g: {F.Info.flags(i) == Con{d0, F.app(pr, Con{e, es})} : List<&2, Bool>}, +l: {Nat.is_lt(F.len(pr), F.Info.few(i)) == True{} : Bool}, +ft: F.Fits(Con{d0, pr}, xs)) ->
  R.Act.is(Dr.Act.step{Dr.Named.ret(Dr.St{Dr.Run.args{k, p}, fs, t, o}, Dr.Tab.node(t, Dr.Node.pap{k, e, p}, Dr.Sort.any{}))}, x, env):
  +v = {Cd.Val.pap{k, e, xs} : Cd.Val}
  +q = D.Rho.snoc(r, Some{v})
  Re.ret.ok(Dr.Tab.node(t, Dr.Node.pap{k, e, p}, Dr.Sort.any{}), Dr.Run.args{k, p}, fs, t, o, x, env, r, n, h, v,
    Na.node.makes(t, x, env, r, St.tab.of(Dr.Run.args{k, p}, fs, t, o, x, env, r, n, h), Dr.Node.pap{k, e, p}, Dr.Sort.any{}, v, {==}, Unit{},
      pap.den(R.Cx.defs(x), k, e, p, q, xs, T.sym.grow(R.Cx.defs(x), r, q, Na.grown.snoc(r, Some{v}), p, xs, b)), Unit{}),
    gs, a, He.gave(x, n, Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs), v, gs, k0, F.few(~limits, D.Env.book(R.Cx.env(x)), k, i, hi, d0, pr, e, es, g, l, xs, ft, gs)))

# K calls a part of a call with its last argument
def app.part(d: Bool, +kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>, -ys: Cd.Val, -v: Cd.Val, -gs: List<&2, Cd.Frame>) ->
  {Cd.Step.app(kd, d, Cd.Val.pap{k, d, ys}, v, gs) == Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(ys, N.ar(d, v, Cd.Val.nil{})), gs) : Cd.Step}:
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def call.live(d: Maybe<&2, Cd.Def>, -xs: Cd.Val, -gs: List<&2, Cd.Frame>) -> {R.Step.is_stuck(Cd.Step.call(d, xs, gs)) == False{} : Bool}:
  match d:
    case Some{Cd.Def.fun{_, _, _}}:
      {==}
    case Some{Cd.Def.run{_, _}}:
      {==}
    case None{}:
      {==}

def part.live(+d: Bool, +kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, +ys: Cd.Val, +v: Cd.Val, +gs: List<&2, Cd.Frame>) -> {R.Step.is_stuck(Cd.Step.app(kd, d, Cd.Val.pap{k, d, ys}, v, gs)) == False{} : Bool}:
  %Equal.sym(Cd.Step, Cd.Step.app(kd, d, Cd.Val.pap{k, d, ys}, v, gs), Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(ys, N.ar(d, v, Cd.Val.nil{})), gs), app.part(d, kd, k, ys, v, gs)) : {R.Step.is_stuck(_) == False{} : Bool}
  call.live(Cd.Def.find(kd, k), Cd.Val.append(ys, N.ar(d, v, Cd.Val.nil{})), gs)

# the call becomes a call of the def on all arguments but the last one
def part.ok(+k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>,
  +a: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs) : Cd.Step}, +m: R.Held(x, n, 2n, R.Hands(xs, gs)), +d: Bool, +p2: Dr.Sym, +y: Dr.Sym, +ys: Cd.Val, +v: Cd.Val,
  +b: R.Is(D.Sym.den(R.Cx.defs(x), r, p2), ys), +c: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v), +q: Ta.Snoc(ys, d, v, xs), +pr: R.True(Ta.proper(ys))) -> R.Right(Dr.St.part.call(Dr.St{Dr.Run.args{k, p}, fs, t, o}, k, d, p2, y), x, env):
  +kd = R.Cx.defs(x)
  +w = {Cd.Val.pap{k, d, ys} : Cd.Val}
  +r2 = D.Rho.snoc(r, Some{w})
  +g = {Na.grown.snoc(r, Some{w}) : R.Grown(r, r2)}
  +t2 = Dr.Tab.add(t, Dr.Ent{None{}, Dr.Node.pap{k, d, p2}, Dr.Sort.any{}, None{}})
  +e = {(%q : {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(kd, k), _, gs) : Cd.Step}; k0) : {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(ys, N.ar(d, v, Cd.Val.nil{})), gs) : Cd.Step}}
  +tb = St.tab.of(Dr.Run.args{k, p}, fs, t, o, x, env, r, n, h)
  St.ok.use(Dr.Run.args{k, p}, fs, t, o, x, env, r, n, R.Right(Dr.St.part.call(Dr.St{Dr.Run.args{k, p}, fs, t, o}, k, d, p2, y), x, env), h,
    _ => _ => went => _ => tk => pl => (r2, (n, Cs.stay.ok(Dr.St{Dr.Run.app{d, Dr.Tab.next(t), y}, fs, t2, o}, x, env, r2, n,
      Cs.st.app(d, Dr.Tab.next(t), y, fs, t2, o, x, env, r2, n,
        T.tab.add(t, x, env, r, tb, Dr.Ent{None{}, Dr.Node.pap{k, d, p2}, Dr.Sort.any{}, None{}}, w, ({==}, (Unit{}, (pap.den(kd, k, d, p2, r2, ys, T.sym.grow(kd, r, r2, g, p2, ys, b)), (Unit{}, (Unit{}, Unit{})))))),
        gs, T.frs.grow(kd, r, r2, g, fs, R.Cx.frames(x), gs, a), w, Co.next.den(t, x, env, r, tb, w), v, T.sym.grow(kd, r, r2, g, y, v, c),
        Equal.trans(Cd.Step, R.Cx.at(x, n), Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(ys, N.ar(d, v, Cd.Val.nil{})), gs), Cd.Step.app(kd, d, w, v, gs), e, Equal.sym(Cd.Step, Cd.Step.app(kd, d, w, v, gs), Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(ys, N.ar(d, v, Cd.Val.nil{})), gs), app.part(d, kd, k, ys, v, gs))),
        went, Wo.held.by(x, n, 2n, R.Hands(xs, gs), 0n, Nat.add(Nat.add(Wo.one(w), Wo.one(v)), Sp.Frames.words(gs)), m,
          Li.lin([Wo.one(w), Wo.one(v), Sp.Frames.words(gs), Wo.one(xs)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}}],
            Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}, Li.Ex.k{0n}}, {==},
            ((%Equal.sym(Cd.Val, xs, Cd.Val.append(ys, N.ar(d, v, Cd.Val.nil{})), q) : Ki.Le(2n+Nat.add(Wo.in(ys), Wo.one(v)), Wo.one(_)); Wo.snoc.ge(ys, pr, d, v)), {==}))),
        (Cs.args.plain(k, p, fs, t, o, x, env, r, n, h, gs, a), (True{}, part.live(d, kd, k, ys, v, gs))), St.tasks.grow(St.tasks(o), r, r2, g, tk), pl)))))

def some.ok(~limits: Cfg.Limits, +cx: Dr.Ctx, +il: Bool, few: Bool, +e: Bool, +bd: Maybe<&2, Fc.Body>, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), +xs: Cd.Val,
  +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +b: R.Is(D.Sym.den(R.Cx.defs(x), r, p), xs), +k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs) : Cd.Step}, +m: R.Held(x, n, 2n, R.Hands(xs, gs)),
  +i: Fc.Info, +hi: {D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k) == Some{i} : Maybe<&2, Fc.Info>}, +hb: {Is.Info.body(i) == bd : Maybe<&2, Fc.Body>}, +d: Bool, +p2: Dr.Sym, +y: Dr.Sym, +ys: Cd.Val, +v: Cd.Val, +b2: R.Is(D.Sym.den(R.Cx.defs(x), r, p2), ys),
  +c2: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v), +q: Ta.Snoc(ys, d, v, xs), +pp: R.True(Ta.proper(ys)), +d0: Bool, +pr: List<&2, Bool>, +es: List<&2, Bool>, +g: {F.Info.flags(i) == Con{d0, F.app(pr, Con{e, es})} : List<&2, Bool>}, +ft: F.Fits(Con{d0, pr}, xs),
  l: {Nat.is_lt(F.len(pr), F.Info.few(i)) == few : Bool}) -> R.Act.is(Dr.St.args.some(~limits, d3 => Dr.Ctx.runs(cx, il, d3), few, e, bd, Dr.St{Dr.Run.args{k, p}, fs, t, o}, k, p, d, p2, y), x, env):
  match few:
    case True{}:
      few.ok(~limits, e, k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, i, hi, d0, pr, es, g, l, ft)
    case False{}:
      or.ok(Dr.St.small(~limits, Dr.Body.fit(~limits, bd, d3 => Dr.Ctx.runs(cx, il, d3), u => False{}), Dr.Mode.stays(o), k, p, Dr.St{Dr.Run.args{k, p}, fs, t, o}), u => Dr.Act.step{Dr.St.part.call(Dr.St{Dr.Run.args{k, p}, fs, t, o}, k, d, p2, y)}, x, env,
        slow.ok(~limits, None{}, d3 => Dr.Ctx.runs(cx, il, d3), False{}, bd, Dr.Mode.stays(o), k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m, i, hi, hb), part.ok(k, p, fs, t, o, x, env, r, n, h, xs, gs, a, k0, m, d, p2, y, ys, v, b2, c2, q, pp))

# All arguments
# -------------

# the call stays, or it is a round of a loop
def self.ok(~limits: Cfg.Limits, +cx: Dr.Ctx, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), +ds: List<&2, Bool>, +vs: Cd.Val, +gs: List<&2, Cd.Frame>,
  +a: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, vs), gs) : Cd.Step}, +m: R.Held(x, n, 2n, R.Hands(Ta.zip(ds, vs), gs)), w: R.Fine(x, n), +ss: List<&2, Dr.Sym>, +dv: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), vs),
  +s: Ta.Same(ds, vs), +hd: {D.Args.of(D.Env.book(R.Cx.env(x)), k) == ds : List<&2, Bool>}) -> R.Act.is(Dr.St.self(~limits, Dr.Ctx.loop(cx, k, ds, ss, t), Dr.St{Dr.Run.args{k, p}, fs, t, o}, ss, k), x, env):
  Ls.loop.use(cx, k, ds, ss, t, l => R.Act.is(Dr.St.self(~limits, l, Dr.St{Dr.Run.args{k, p}, fs, t, o}, ss, k), x, env), tail.ok(~limits, k, p, fs, t, o, x, env, r, n, h, ds, vs, gs, a, k0, m, w, ss, dv, s, hd),
    ks => b => Ls.round.ok(~limits, ks, ds, k, p, fs, t, o, x, env, r, n, h, vs, gs, a, k0, m, ss, dv, s, b))

# a call that stays looks for no numbers
def unless.ok(stays: Bool, -ar: Maybe<&2, Fc.Arith>, -ss: List<&2, Dr.Sym>, -st: Dr.St, -x: R.Cx, -env: Fl.Val, h: A.Maybe.right(Dr.St.arith(ar, ss, st), x, env)) ->
  A.Maybe.right(Dr.St.arith(Dr.Arith.unless(stays, ar), ss, st), x, env):
  match stays:
    case True{}:
      Unit{}
    case False{}:
      h

def all.ok(~limits: Cfg.Limits, +cx: Dr.Ctx, +ss: List<&2, Dr.Sym>, +i: Fc.Info, +bd: Maybe<&2, Fc.Body>, +ar: Maybe<&2, Fc.Arith>, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +b: R.Is(D.Sym.den(R.Cx.defs(x), r, p), xs), +k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs) : Cd.Step},
  +m: R.Held(x, n, 2n, R.Hands(xs, gs)), w: R.Fine(x, n), +hi: {D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k) == Some{i} : Maybe<&2, Fc.Info>}, +hb: {Is.Info.body(i) == bd : Maybe<&2, Fc.Body>}, +ha: {Ar.Info.arith(i) == ar : Maybe<&2, Fc.Arith>},
  +vs: Cd.Val, +dv: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), vs), +e: {xs == Ta.zip(Fc.Info.args(Some{i}), vs) : Cd.Val}, +s: Ta.Same(Fc.Info.args(Some{i}), vs)) ->
  R.Act.is(Dr.Act.or(Dr.St.arith(Dr.Arith.unless(Dr.Mode.stays(o), ar), ss, Dr.St{Dr.Run.args{k, p}, fs, t, o}), u => Dr.Act.or(Dr.St.small(~limits, Dr.Body.slow(~limits, ar, bd, d => Dr.Ctx.runs(cx, Dr.Info.chain(Some{i}), d), u => Dr.Syms.have_num(Fc.Info.args(Some{i}), ss, t)), Dr.Mode.stays(o), k, p, Dr.St{Dr.Run.args{k, p}, fs, t, o}), u => Dr.St.self(~limits, Dr.Ctx.loop(cx, k, Fc.Info.args(Some{i}), ss, t), Dr.St{Dr.Run.args{k, p}, fs, t, o}, ss, k))), x, env):
  +st = {Dr.St{Dr.Run.args{k, p}, fs, t, o} : Dr.St}
  +ds = Fc.Info.args(Some{i})
  +f = Sp.Frames.words(gs)
  or.ok(Dr.St.arith(Dr.Arith.unless(Dr.Mode.stays(o), ar), ss, st), u => Dr.Act.or(Dr.St.small(~limits, Dr.Body.slow(~limits, ar, bd, d => Dr.Ctx.runs(cx, Dr.Info.chain(Some{i}), d), u => Dr.Syms.have_num(Fc.Info.args(Some{i}), ss, t)), Dr.Mode.stays(o), k, p, st), u => Dr.St.self(~limits, Dr.Ctx.loop(cx, k, ds, ss, t), st, ss, k)), x, env,
    unless.ok(Dr.Mode.stays(o), ar, ss, st, x, env, Ca.arith.ok(~limits, ar, ss, Dr.Run.args{k, p}, fs, t, o, x, env, r, n, h, k, i, hi, ha, gs, a, vs, dv, xs, k0, e, s, R.Hands(xs, gs), (n, Ru.held.more(x, n, 2n, 6n, R.Hands(xs, gs), m)),
      Ki.le.trans(Wo.all(vs), Wo.one(xs), R.Hands(xs, gs), (%Equal.sym(Cd.Val, xs, Ta.zip(ds, vs), e) : Ki.Le(Wo.all(vs), Wo.one(_)); Wo.all.zip(ds, vs, s)), Li.le.add(Wo.one(xs), f)))),
    or.ok(Dr.St.small(~limits, Dr.Body.slow(~limits, ar, bd, d => Dr.Ctx.runs(cx, Dr.Info.chain(Some{i}), d), u => Dr.Syms.have_num(Fc.Info.args(Some{i}), ss, t)), Dr.Mode.stays(o), k, p, st), u => Dr.St.self(~limits, Dr.Ctx.loop(cx, k, ds, ss, t), st, ss, k), x, env, slow.ok(~limits, ar, d => Dr.Ctx.runs(cx, Dr.Info.chain(Some{i}), d), Dr.Syms.have_num(Fc.Info.args(Some{i}), ss, t), bd, Dr.Mode.stays(o), k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m, i, hi, hb),
      self.ok(~limits, cx, k, p, fs, t, o, x, env, r, n, h, ds, vs, gs, a, (%e : {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), _, gs) : Cd.Step}; k0), (%e : R.Held(x, n, 2n, R.Hands(_, gs)); m), w, ss, dv, s,
        Df.args.info(~limits, D.Env.book(R.Cx.env(x)), k, i, hi))))

def of.ok(~limits: Cfg.Limits, f: Dr.Take, i: Maybe<&2, Fc.Info>, +cx: Dr.Ctx, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), own: R.Ctx.own(cx, R.Cx.env(x)),
  +kn: Known(~limits, i, R.Cx.env(x), k), w: R.Fine(x, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +b: R.Is(D.Sym.den(R.Cx.defs(x), r, p), xs), +k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs) : Cd.Step},
  +m: R.Held(x, n, 2n, R.Hands(xs, gs)), tk: Ta.Took(f, Fc.Info.args(i), R.Cx.defs(x), r, xs)) -> R.Act.is(Dr.St.args.of(~limits, f, i, cx, Dr.St{Dr.Run.args{k, p}, fs, t, o}, k, p), x, env):
  match f i:
    case Dr.Take.all{+ss} Some{Fc.Info{+ds, +n0, +bd, +ar, +il}}:
      (+vs, q1) = tk
      Ki.p3.use(R.Is(D.Syms.den(R.Cx.defs(x), r, ss), vs), {xs == Ta.zip(ds, vs) : Cd.Val}, Ta.Same(ds, vs), R.Act.is(Dr.St.args.of(~limits, Dr.Take.all{ss}, Some{Fc.Info{ds, n0, bd, ar, il}}, cx, Dr.St{Dr.Run.args{k, p}, fs, t, o}, k, p), x, env), q1,
        dv => e => s => all.ok(~limits, cx, ss, Fc.Info{ds, n0, bd, ar, il}, bd, ar, k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m, w, kn, {==}, {==}, vs, dv, e, s))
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
        R.Act.is(Dr.St.args.some(~limits, d3 => Dr.Ctx.runs(cx, il, d3), Nat.is_lt(m0, n0), _, bd, Dr.St{Dr.Run.args{k, p}, fs, t, o}, k, p, d, p2, y), x, env)
      some.ok(~limits, cx, il, Nat.is_lt(m0, n0), e, bd, k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m, Fc.Info{ds, n0, bd, ar, il}, kn, {==}, d, p2, y, ys, v, b2, c2, q, pp, d0, pr, es, g, ft,
        (%Equal.sym(Nat, F.len(pr), m0, l) : {Nat.is_lt(_, n0) == Nat.is_lt(m0, n0) : Bool}; {==}))
    case Dr.Take.all{_} None{}:
      inline.ok(~limits, Dr.Ctx.code(cx, None{}, k), k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m, code.has(~limits, cx, None{}, R.Cx.env(x), k, own, kn))
    case Dr.Take.some{_, _, _, _} None{}:
      inline.ok(~limits, Dr.Ctx.code(cx, None{}, k), k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m, code.has(~limits, cx, None{}, R.Cx.env(x), k, own, kn))
    case Dr.Take.end{} +i0:
      inline.ok(~limits, Dr.Ctx.code(cx, i0, k), k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m, code.has(~limits, cx, i0, R.Cx.env(x), k, own, kn))
    case Dr.Take.no{} +i0:
      inline.ok(~limits, Dr.Ctx.code(cx, i0, k), k, p, fs, t, o, x, env, r, n, h, xs, gs, a, b, k0, m, code.has(~limits, cx, i0, R.Cx.env(x), k, own, kn))

def args.ok(~limits: Cfg.Limits, +cx: Dr.Ctx, +k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), own: R.Ctx.own(cx, R.Cx.env(x)),
  +kn: Known(~limits, Dr.Ctx.info(cx, k), R.Cx.env(x), k), w: R.Fine(x, n)) -> R.Act.is(Dr.St.args(~limits, cx, Dr.St{Dr.Run.args{k, p}, fs, t, o}, k, p), x, env):
  Cs.args.use(k, p, fs, t, o, x, env, r, n, R.Act.is(Dr.St.args(~limits, cx, Dr.St{Dr.Run.args{k, p}, fs, t, o}, k, p), x, env), h,
    xs => gs => a => b => k0 => m => of.ok(~limits, Dr.Args.take(Fc.Info.args(Dr.Ctx.info(cx, k)), p), Dr.Ctx.info(cx, k), cx, k, p, fs, t, o, x, env, r, n, h, own, kn, w, xs, gs, a, b, k0, m,
      Ta.take.ok(Fc.Info.args(Dr.Ctx.info(cx, k)), p, R.Cx.defs(x), r, xs, b)))

# LAW: what the optimizer does with a call of the def k is right
def A.args.ok(limits, x, cx, hc, k, p, fs, t, o, env, r, n, h, hn):
  (own, kn) = hc
  (w, _) = hn
  args.ok(~limits, cx, k, p, fs, t, o, x, env, r, n, h, own, kn(k), w)
