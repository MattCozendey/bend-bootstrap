# flat: the calls
# ===============
#
# A call goes to the first block of the def with its arguments, each one alone, when they
# are those that the def takes. Else it makes the list of them, and goes to the block of
# the code of the def (tree(k,0)).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../../Shared/proofs/lin.bend as L
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_spec.bend as S
import ../../Drive/proofs/run_kit.bend as Kt
import ../../Drive/proofs/run_known.bend as Kn
import ../../Drive/proofs/prog_homes.bend as H
import ../../Drive/proofs/code_run.bend as Ru
import ../../Drive/proofs/world_rounds.bend as Wr
import ../../Drive/proofs/code_sym.bend as Sy
import ../../Drive/proofs/tab_kit.bend as Tk
import ../../Drive/proofs/call_goes.bend as Cg
import ../../Drive/proofs/call_take.bend as Ta
import ../../Drive/proofs/call_defs.bend as Cf
import ../../Drive/proofs/drive_end.bend as De
import ../../Drive/proofs/drive_move.bend as Mo
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as Re
import ./run_code.bend as C
import ./run_spec.bend as Pr
import ./special_tree.bend as Tr
import ./run_step_env.bend as Se
import ./run_step_kit.bend as Sk
import ./run_step_op.bend as Op
import ./run_step_ends.bend as En
import ../../../Shared/proofs/split.bend as By

# Lists of terms
# --------------

# the atoms bs stand for the list vs of values of terms
def Ats.are(bs: List<&2, Fl.Atom>, -E: D.Env, -env: Fl.Val, vs: Cd.Val) -> Data:
  match bs vs:
    case Nil{} Cd.Val.nil{}:
      Unit
    case Con{b, rest} Cd.Val.con{v, ys}:
      R.P3(Re.At.is(b, E, env, v), R.True(Ks.Val.is_term(v)), Ats.are(rest, E, env, ys))
    case _ _:
      Empty

# the values of K at the atoms of a call
def Terms(-vs: Maybe<&2, Cd.Val>, -bs: List<&2, Fl.Atom>, -E: D.Env, -env: Fl.Val) -> Data:
  Sigma<&2, &2, Cd.Val, ys => R.P2({vs == Some{ys} : Maybe<&2, Cd.Val>}, Ats.are(bs, E, env, ys))>

def terms.con(-v: Maybe<&2, Cd.Val>, -vs: Maybe<&2, Cd.Val>, -b: Fl.Atom, -bs: List<&2, Fl.Atom>, -E: D.Env, -env: Fl.Val, h: Se.Term(v, b, E, env), g: Terms(vs, bs, E, env)) -> Terms(Cd.Atom.vals.con(v, vs), Con{b, bs}, E, env):
  match h g:
    case Tuple{+y, Tuple{e, Tuple{a, t}}} Tuple{+ys, Tuple{e2, r}}:
      (Cd.Val.con{y, ys}, ((%Equal.sym(Maybe<&2, Cd.Val>, v, Some{y}, e) : {Cd.Atom.vals.con(_, vs) == Some{Cd.Val.con{y, ys}} : Maybe<&2, Cd.Val>};
        (%Equal.sym(Maybe<&2, Cd.Val>, vs, Some{ys}, e2) : {Cd.Atom.vals.con(Some{y}, _) == Some{Cd.Val.con{y, ys}} : Maybe<&2, Cd.Val>}; {==})), (a, (t, r))))

def atoms.terms(as: List<&2, Cd.Atom>, +ls: List<&2, Ps.Lv>, +xs: Cd.Val, +E: D.Env, +env: Fl.Val, +i: Re.Lvs.are(ls, E, env, xs), +k: R.True(K.Atoms.are_terms(as, D.Env.defs(E), Re.Lvs.shs(ls)))) ->
  Terms(Cd.Atom.vals(D.Env.defs(E), xs, as), C.Atoms.at(ls, as), E, env):
  match as:
    case Nil{}:
      (Cd.Val.nil{}, ({==}, Unit{}))
    case Con{+a, +rest}:
      terms.con(Cd.Atom.val(D.Env.defs(E), xs, a), Cd.Atom.vals(D.Env.defs(E), xs, rest), C.Atom.at(ls, a), C.Atoms.at(ls, rest), E, env,
        Se.atom.term(a, ls, xs, E, env, i, Tk.and.l(K.Sh.is_term(K.Atom.sh(a, D.Env.defs(E), Re.Lvs.shs(ls))), K.Atoms.are_terms(rest, D.Env.defs(E), Re.Lvs.shs(ls)), k)),
        atoms.terms(rest, ls, xs, E, env, i, Tk.and.r(K.Sh.is_term(K.Atom.sh(a, D.Env.defs(E), Re.Lvs.shs(ls))), K.Atoms.are_terms(rest, D.Env.defs(E), Re.Lvs.shs(ls)), k)))

# Arguments that fit
# ------------------

# xs0 are the arguments ds of the def alone, with the values ws
def Fits(-ds: List<&2, Bool>, -xs0: List<&2, Fl.Atom>, -vs: Cd.Val, -E: D.Env, -env: Fl.Val) -> Data:
  Sigma<&2, &2, Cd.Val, ws => R.P3({vs == Ta.zip(ds, ws) : Cd.Val}, Ta.Same(ds, ws), Ats.are(xs0, E, env, ws))>

def fit.some(m: Maybe<&2, List<&2, Fl.Atom>>, ok: Bool, -b: Fl.Atom, -xs0: List<&2, Fl.Atom>, -G: Type, h: {Fa.Atoms.fit.con(ok, b, m) == Some{xs0} : Maybe<&2, List<&2, Fl.Atom>>},
  f: @+xs1: List<&2, Fl.Atom> -> @+e: {m == Some{xs1} : Maybe<&2, List<&2, Fl.Atom>>} -> @+o: {ok == True{} : Bool} -> @+q: {Con{b, xs1} == xs0 : List<&2, Fl.Atom>} -> G) -> G:
  match m ok:
    case Some{+xs1} True{}:
      f(xs1)({==})({==})(Tk.some.inj(List<&2, Fl.Atom>, Con{b, xs1}, xs0, h))
    case None{} True{}:
      Tk.none.some(List<&2, Fl.Atom>, G, xs0, h)
    case Some{_} False{}:
      Tk.none.some(List<&2, Fl.Atom>, G, xs0, h)
    case None{} False{}:
      Tk.none.some(List<&2, Fl.Atom>, G, xs0, h)

def ats.nil(vs: Cd.Val, -E: D.Env, -env: Fl.Val, h: Ats.are(Nil{}, E, env, vs)) -> {vs == Cd.Val.nil{} : Cd.Val}:
  match vs:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{_}:
      Empty.absurd({vs == Cd.Val.nil{} : Cd.Val}, h)
    case Cd.Val.rfl{}:
      Empty.absurd({vs == Cd.Val.nil{} : Cd.Val}, h)
    case Cd.Val.opq{}:
      Empty.absurd({vs == Cd.Val.nil{} : Cd.Val}, h)
    case Cd.Val.tup{_, _, _}:
      Empty.absurd({vs == Cd.Val.nil{} : Cd.Val}, h)
    case Cd.Val.fun{_, _, _}:
      Empty.absurd({vs == Cd.Val.nil{} : Cd.Val}, h)
    case Cd.Val.exp{_, _}:
      Empty.absurd({vs == Cd.Val.nil{} : Cd.Val}, h)
    case Cd.Val.pap{_, _, _}:
      Empty.absurd({vs == Cd.Val.nil{} : Cd.Val}, h)
    case Cd.Val.con{_, _}:
      Empty.absurd({vs == Cd.Val.nil{} : Cd.Val}, h)

def ats.con(vs: Cd.Val, -b: Fl.Atom, -bs: List<&2, Fl.Atom>, -E: D.Env, -env: Fl.Val, -G: Cd.Val -> Type, h: Ats.are(Con{b, bs}, E, env, vs),
  f: @+v: Cd.Val -> @+ys: Cd.Val -> @+i: Re.At.is(b, E, env, v) -> @+t: R.True(Ks.Val.is_term(v)) -> @+r: Ats.are(bs, E, env, ys) -> G(Cd.Val.con{v, ys})) -> G(vs):
  match vs h:
    case Cd.Val.con{+v, +ys} Tuple{i, Tuple{t, r}}:
      f(v)(ys)(i)(t)(r)
    case Cd.Val.lab{_} h0:
      Empty.absurd(G(vs), h0)
    case Cd.Val.rfl{} h0:
      Empty.absurd(G(vs), h0)
    case Cd.Val.opq{} h0:
      Empty.absurd(G(vs), h0)
    case Cd.Val.tup{_, _, _} h0:
      Empty.absurd(G(vs), h0)
    case Cd.Val.fun{_, _, _} h0:
      Empty.absurd(G(vs), h0)
    case Cd.Val.exp{_, _} h0:
      Empty.absurd(G(vs), h0)
    case Cd.Val.pap{_, _, _} h0:
      Empty.absurd(G(vs), h0)
    case Cd.Val.nil{} h0:
      Empty.absurd(G(vs), h0)

def fit.are(ds: List<&2, Bool>, bs: List<&2, Fl.Atom>, +xs0: List<&2, Fl.Atom>, +vs: Cd.Val, +E: D.Env, +env: Fl.Val, h: {Fa.Atoms.fit(ds, bs) == Some{xs0} : Maybe<&2, List<&2, Fl.Atom>>}, +a: Ats.are(bs, E, env, vs)) -> Fits(ds, xs0, vs, E, env):
  match ds bs:
    case Nil{} Nil{}:
      (Cd.Val.nil{}, (ats.nil(vs, E, env, a), (Unit{}, (%Tk.some.inj(List<&2, Fl.Atom>, ds, xs0, h) : Ats.are(_, E, env, Cd.Val.nil{}); Unit{}))))
    case Con{+d, +rest} Con{Fl.Atom.imm{Fl.Val.lab{+q}}, Con{+b, +bs2}}:
      ats.con(vs, Fl.Atom.imm{Fl.Val.lab{q}}, Con{b, bs2}, E, env, z => Fits(ds, xs0, z, E, env), a, v0 => ys0 => i0 => _ => r0 =>
        ats.con(ys0, b, bs2, E, env, z => Fits(ds, xs0, Cd.Val.con{v0, z}, E, env), r0, +v1 => ys => i => t => r =>
          fit.some(Fa.Atoms.fit(rest, bs2), Sd.Name.is_eq(q, Cd.Name.quan(d)), b, xs0, Fits(ds, xs0, Cd.Val.con{v0, Cd.Val.con{v1, ys}}, E, env), h, xs1 => e => o => q0 =>
            (%q0 : Fits(ds, _, Cd.Val.con{v0, Cd.Val.con{v1, ys}}, E, env);
              {\{Tuple: +ws => \{Tuple: e2 => \{Tuple: s => r2 => (Cd.Val.con{v1, ws}, ((%Tk.some.inj(Cd.Val, Cd.Val.lab{q}, v0, Tk.fst({Some{Cd.Val.lab{q}} == Some{v0} : Maybe<&2, Cd.Val>}, R.True(Re.Imm.is_plain(Fl.Val.lab{q})), i0)) : {Cd.Val.con{_, Cd.Val.con{v1, ys}} == Ta.zip(Con{d, rest}, Cd.Val.con{v1, ws}) : Cd.Val}; (%Equal.sym(List<&2, Word(8n)>, q, Cd.Name.quan(d), Np.name.eq(q, Cd.Name.quan(d), o)) : {Cd.Val.con{Cd.Val.lab{_}, Cd.Val.con{v1, ys}} == Ta.zip(Con{d, rest}, Cd.Val.con{v1, ws}) : Cd.Val}; Equal.cong(Cd.Val, Cd.Val, z2 => Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{v1, z2}}, ys, Ta.zip(rest, ws), e2))), (s, (i, (t, r2))))); \{}}; \{}}; \{}} : @h2: Fits(rest, xs1, ys, E, env) -> Fits(Con{d, rest}, Con{b, xs1}, Cd.Val.con{v0, Cd.Val.con{v1, ys}}, E, env)}(fit.are(rest, bs2, xs1, ys, E, env, e, r))))))
    case Nil{} Con{_, _}:
      Tk.none.some(List<&2, Fl.Atom>, Fits(ds, xs0, vs, E, env), xs0, h)
    case Con{+d, +rest} Nil{}:
      Tk.none.some(List<&2, Fl.Atom>, Fits(ds, xs0, vs, E, env), xs0, h)
    case Con{+d, +rest} Con{Fl.Atom.loc{_}, _}:
      Tk.none.some(List<&2, Fl.Atom>, Fits(ds, xs0, vs, E, env), xs0, h)
    case Con{+d, +rest} Con{Fl.Atom.imm{Fl.Val.lab{_}}, Nil{}}:
      Tk.none.some(List<&2, Fl.Atom>, Fits(ds, xs0, vs, E, env), xs0, h)
    case Con{+d, +rest} Con{Fl.Atom.imm{Fl.Val.rfl{}}, _}:
      Tk.none.some(List<&2, Fl.Atom>, Fits(ds, xs0, vs, E, env), xs0, h)
    case Con{+d, +rest} Con{Fl.Atom.imm{Fl.Val.opq{}}, _}:
      Tk.none.some(List<&2, Fl.Atom>, Fits(ds, xs0, vs, E, env), xs0, h)
    case Con{+d, +rest} Con{Fl.Atom.imm{Fl.Val.tup{_, _, _}}, _}:
      Tk.none.some(List<&2, Fl.Atom>, Fits(ds, xs0, vs, E, env), xs0, h)
    case Con{+d, +rest} Con{Fl.Atom.imm{Fl.Val.ctor{_, _}}, _}:
      Tk.none.some(List<&2, Fl.Atom>, Fits(ds, xs0, vs, E, env), xs0, h)
    case Con{+d, +rest} Con{Fl.Atom.imm{Fl.Val.nat{_}}, _}:
      Tk.none.some(List<&2, Fl.Atom>, Fits(ds, xs0, vs, E, env), xs0, h)
    case Con{+d, +rest} Con{Fl.Atom.imm{Fl.Val.u32{_}}, _}:
      Tk.none.some(List<&2, Fl.Atom>, Fits(ds, xs0, vs, E, env), xs0, h)
    case Con{+d, +rest} Con{Fl.Atom.imm{Fl.Val.word{_, _}}, _}:
      Tk.none.some(List<&2, Fl.Atom>, Fits(ds, xs0, vs, E, env), xs0, h)
    case Con{+d, +rest} Con{Fl.Atom.imm{Fl.Val.odd{_}}, _}:
      Tk.none.some(List<&2, Fl.Atom>, Fits(ds, xs0, vs, E, env), xs0, h)
    case Con{+d, +rest} Con{Fl.Atom.imm{Fl.Val.fun{_, _}}, _}:
      Tk.none.some(List<&2, Fl.Atom>, Fits(ds, xs0, vs, E, env), xs0, h)
    case Con{+d, +rest} Con{Fl.Atom.imm{Fl.Val.exp{_, _}}, _}:
      Tk.none.some(List<&2, Fl.Atom>, Fits(ds, xs0, vs, E, env), xs0, h)
    case Con{+d, +rest} Con{Fl.Atom.imm{Fl.Val.nil{}}, _}:
      Tk.none.some(List<&2, Fl.Atom>, Fits(ds, xs0, vs, E, env), xs0, h)
    case Con{+d, +rest} Con{Fl.Atom.imm{Fl.Val.con{_, _}}, _}:
      Tk.none.some(List<&2, Fl.Atom>, Fits(ds, xs0, vs, E, env), xs0, h)

# Values
# ------
#
# What the block hands on, and where K goes.

# the block has the values ws of these atoms in one list
def Vals(-m: Maybe<&2, Fl.Val>, -E: D.Env, -ws: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, us => R.P3({m == Some{us} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, us), ws), R.True(Ks.Val.are_terms(ws)))>

def ats.vals(bs: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val, ws: Cd.Val, h: Ats.are(bs, E, env, ws)) -> Vals(Fl.Atom.vals(env, bs), E, ws):
  match bs:
    case Nil{}:
      %Equal.sym(Cd.Val, ws, Cd.Val.nil{}, ats.nil(ws, E, env, h)) : Vals(Some{Fl.Val.nil{}}, E, _)
      (Fl.Val.nil{}, ({==}, ({==}, {==})))
    case Con{+b, +rest}:
      ats.con(ws, b, rest, E, env, z => Vals(Fl.Atom.vals(env, bs), E, z), h, +w => +ys => i => t => r =>
        {\{Tuple: +u => \{Tuple: e => d => \{Tuple: +us => \{Tuple: e2 => \{Tuple: d2 => ts => (Fl.Val.con{u, us}, ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, b), Some{u}, e) : {Fl.Atom.vals.con(_, Fl.Atom.vals(env, rest)) == Some{Fl.Val.con{u, us}} : Maybe<&2, Fl.Val>}; (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, rest), Some{us}, e2) : {Fl.Atom.vals.con(Some{u}, _) == Some{Fl.Val.con{u, us}} : Maybe<&2, Fl.Val>}; {==})), (Sy.con.mk(D.Val.den(E, u), D.Val.den(E, us), w, ys, d, d2), Tk.and.i(Ks.Val.is_term(w), Ks.Val.are_terms(ys), t, ts)))); \{}}; \{}}; \{}}; \{}}; \{}} : @h2: Sigma<&2, &2, Fl.Val, u2 => R.P2({Fl.Atom.val(env, b) == Some{u2} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, u2), w))> -> @g2: Vals(Fl.Atom.vals(env, rest), E, ys) -> Vals(Fl.Atom.vals.con(Fl.Atom.val(env, b), Fl.Atom.vals(env, rest)), E, Cd.Val.con{w, ys})}(Se.at.val(b, E, env, w, i), ats.vals(rest, E, env, ys, r)))

# the def that K calls is a function
def Calls(-d: Maybe<&2, Cd.Def>, -vs: Cd.Val, -kf: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, List<&2, Word(8n)>, j => Sigma<&2, &2, Bool, dead => Sigma<&2, &2, Cd.Code, c =>
    R.P2({d == Some{Cd.Def.fun{j, dead, c}} : Maybe<&2, Cd.Def>}, {Cd.Step.call(d, vs, kf) == Cd.Step.next{Cd.State{c, Cd.Val.con{vs, Cd.Val.nil{}}, kf}} : Cd.Step})>>>

# the def that K jumps to has no arguments
def Jumps(-d: Maybe<&2, Cd.Def>, -kf: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, List<&2, Word(8n)>, j => Sigma<&2, &2, Cd.Code, c =>
    R.P2({d == Some{Cd.Def.run{j, c}} : Maybe<&2, Cd.Def>}, {Cd.Step.jump(d, kf) == Cd.Step.next{Cd.State{c, Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}, kf}} : Cd.Step})>>

def jumps.fine(d: Maybe<&2, Cd.Def>, -kf: List<&2, Cd.Frame>, h: {R.Step.is_wrong(Cd.Step.jump(d, kf)) == False{} : Bool}) -> Jumps(d, kf):
  match d:
    case Some{Cd.Def.run{+j, +c}}:
      (j, (c, ({==}, {==})))
    case Some{Cd.Def.fun{_, _, _}}:
      Tk.ft(Jumps(d, kf), h)
    case None{}:
      Tk.ft(Jumps(d, kf), h)

# The first block of a def
# ------------------------

# the block has the arguments ds of the def k alone, as us, where K has their list
def call.near(x: R.Cx, +n0: Nat, +q: Nat, +k: List<&2, Word(8n)>, +d: Cd.Def, +ds: List<&2, Bool>, +xs0: List<&2, Fl.Atom>, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +us: Fl.Val, +vs: Cd.Val, +m: Nat, +l: R.True(Nat.is_lt(n0, m)),
  +fd: {Cd.Def.find(R.Cx.defs(x), k) == Some{d} : Maybe<&2, Cd.Def>}, +na: {Fc.Info.args(D.Info.of(D.Env.book(R.Cx.env(x)), k)) == ds : List<&2, Bool>}, +e: {Fl.Atom.vals(env, xs0) == Some{us} : Maybe<&2, Fl.Val>}, +du: R.Is(D.Val.den(R.Cx.env(x), us), vs), +s: Ta.Same(ds, vs),
  +w: R.True(Ks.Val.are_terms(vs)), +k0: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Dr.Def.code(d), Cd.Val.con{Ta.zip(ds, vs), Cd.Val.nil{}}, kf}} : Cd.Step}, +hd: R.Held(x, m, 2n, R.Hands(Ta.zip(ds, vs), kf)), calls: S.Entries(R.Cx.env(x)), +b: N.Below(R.Cx.env(x), False{}, fs, kf)) ->
  N.End.right(Fl.State{Fl.Code.jump{Nt.Fn.call(k), xs0}, env, fs}, x, n0, q):
  match x:
    case R.Cx{+E, +s0, +w0, +nb, +gf, +pl}:
      +y = {R.Cx{E, s0, w0, n0, gf, pl} : R.Cx}
      Mo.end.move(Fl.State{Fl.Code.jump{Nt.Fn.call(k), xs0}, env, fs}, E, s0, w0, n0, nb, gf, gf, pl, pl, n0, q,
        De.call.right(k, xs0, env, fs, y, kf, q, (us, (d, (e, (fd, (%Equal.sym(List<&2, Bool>, Fc.Info.args(D.Info.of(D.Env.book(E), k)), ds, na) : R.Calls(Dr.Def.entry(_, Dr.Def.code(d)), y, us, kf);
          Cg.calls.ok(ds, Dr.Def.code(d), y, m, us, vs, kf, du, s, w, l, k0, Mo.held.move(E, s0, w0, nb, n0, gf, gf, pl, pl, m, 2n, R.Hands(Ta.zip(ds, vs), kf), hd))))))), calls, b))

# The list of the arguments
# -------------------------

# what comes after the list vs, which the block made after it had the values env
def Then(-p: Fs.Prog, -x: R.Cx, -n: Nat, -q: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -go: Fl.Atom -> Nat -> Fl.Code, -vs: Cd.Val) -> Type:
  @+env2: Fl.Val -> @+a: Fl.Atom -> @+m: Nat -> @+mo: Tk.More(env, env2) -> @+l: {Fl.Val.length(env2) == m : Nat} -> @+i: Re.At.is(a, R.Cx.env(x), env2, vs) -> N.Runs(p, x, n, q, Fl.State{go(a)(m), env2, fs})

def list.runs(bs: List<&2, Fl.Atom>, +vs: Cd.Val, -p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +n1: Nat, +l: {Fl.Val.length(env) == n1 : Nat}, -go: Fl.Atom -> Nat -> Fl.Code, h: Ats.are(bs, R.Cx.env(x), env, vs), k: Then(p, x, n, q, env, fs, go, vs)) ->
  N.Runs(p, x, n, q, Fl.State{Fa.Atoms.list(bs, n1, go), env, fs}):
  match bs:
    case Nil{}:
      k(env)(Fl.Atom.imm{Fl.Val.nil{}})(n1)(Tk.more.refl(env))(l)(((%Equal.sym(Cd.Val, vs, Cd.Val.nil{}, ats.nil(vs, R.Cx.env(x), env, h)) : R.Is(Some{Cd.Val.nil{}}, _); {==}), {==}))
    case Con{+b, +rest}:
      ats.con(vs, b, rest, R.Cx.env(x), env, z => (@k: Then(p, x, n, q, env, fs, go, z) -> N.Runs(p, x, n, q, Fl.State{Fa.Atoms.list(bs, n1, go), env, fs})), h, +y => +ys => i => t => r => k0 =>
        list.runs(rest, ys, p, x, n, q, env, fs, n1, l, a => m => Fl.Code.op{Fl.Op.con{b, a}, go(Fl.Atom.loc{m})(1n+m)}, r, +env2 => +a => +m => mo => +l2 => j =>
          {\{Tuple: +u => \{Tuple: +e => \{Tuple: d => t2 => \{Tuple: +us => \{Tuple: e2 => d2 => Op.op.runs(p, x, n, q, Fl.Op.con{b, a}, go(Fl.Atom.loc{m})(1n+m), env2, fs, Fl.Val.con{u, us}, Op.atom.fine(b, env2, u, e, t2), Op.list.op(b, a, env2, u, us, e, e2), {==}, k0(Fl.Val.snoc(env2, Fl.Val.con{u, us}))(Fl.Atom.loc{m})(1n+m)(Op.more.trans(env, env2, Fl.Val.snoc(env2, Fl.Val.con{u, us}), mo, Tk.snoc.more(env2, Fl.Val.con{u, us})))(Op.last.length(env2, Fl.Val.con{u, us}, m, l2))( Op.last.is(env2, Fl.Val.con{u, us}, m, R.Cx.env(x), Cd.Val.con{y, ys}, l2, Sy.con.mk(D.Val.den(R.Cx.env(x), u), D.Val.den(R.Cx.env(x), us), y, ys, d, d2)))); \{}}; \{}}; \{}}; \{}}; \{}} : @h2: Sigma<&2, &2, Fl.Val, u2 => R.P3({Fl.Atom.val(env2, b) == Some{u2} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), u2), y), R.True(Fl.Val.is_term(u2)))> -> @g2: Sigma<&2, &2, Fl.Val, us2 => R.P2({Fl.Atom.val(env2, a) == Some{us2} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), us2), ys))> -> N.Runs(p, x, n, q, Fl.State{Fl.Code.op{Fl.Op.con{b, a}, go(Fl.Atom.loc{m})(1n+m)}, env2, fs})}(Op.term.val(b, R.Cx.env(x), env2, y, Se.at.more(b, R.Cx.env(x), env, env2, y, mo, i), t), Se.at.val(a, R.Cx.env(x), env2, ys, j))))(k)

# the program has the homes that the last code names
def list.in(bs: List<&2, Fl.Atom>, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, -G: Type, h: R.True(H.Code.in(Fa.Atoms.list(bs, n, go), bk, ps)), f: @+a: Fl.Atom -> @+m: Nat -> @h: R.True(H.Code.in(go(a)(m), bk, ps)) -> G) -> G:
  match bs:
    case Nil{}:
      f(Fl.Atom.imm{Fl.Val.nil{}})(n)(h)
    case Con{+b, +rest}:
      list.in(rest, n, a => m => Fl.Code.op{Fl.Op.con{b, a}, go(Fl.Atom.loc{m})(1n+m)}, bk, ps, G, h, a => m => h2 => f(Fl.Atom.loc{m})(1n+m)(Tk.and.r(H.Op.in(Fl.Op.con{b, a}, bk, ps), H.Code.in(go(Fl.Atom.loc{m})(1n+m), bk, ps), h2)))

# k is a function with the code c: the program has the blocks of its code
def fun.side(+p: Fs.Prog, +E: D.Env, trees: Pr.Trees(p, E), +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +e: {Cd.Def.find(D.Env.defs(E), k) == Some{Cd.Def.fun{j, dead, c}} : Maybe<&2, Cd.Def>},
  +h: R.True(H.Fn.in(Nt.Fn.tree(k), S.Env.names(E), S.Prog.parts(p)))) -> Pr.Has(Ps.Side.specs(Nt.Side.tree{}, Nm.Trie.empty{}, Nil{}, Cd.Def.fun{k, dead, c}), E):
  +has = {Kn.book.case(D.Env.book(E), k, R.True(Fs.Parts.has(S.Prog.parts(p), Nt.Home.def{Nt.Side.tree{}, k})),
    _ => f => Tk.none.some(Cd.Def, R.True(Fs.Parts.has(S.Prog.parts(p), Nt.Home.def{Nt.Side.tree{}, k})), Cd.Def.fun{j, dead, c}, (%f : {_ == Some{Cd.Def.fun{j, dead, c}} : Maybe<&2, Cd.Def>}; e)),
    d => at => By.bool(Bp.Home.is_known(Nt.Home.def{Nt.Side.tree{}, k}, S.Env.names(E)), b => @k2: {b == True{} : Bool} -> @h2: R.True(Bool.or(Bool.not(b), Fs.Parts.has(S.Prog.parts(p), Nt.Home.def{Nt.Side.tree{}, k}))) -> R.True(Fs.Parts.has(S.Prog.parts(p), Nt.Home.def{Nt.Side.tree{}, k})), k2 => h2 => h2, k2 => h2 => Tk.ff(R.True(Fs.Parts.has(S.Prog.parts(p), Nt.Home.def{Nt.Side.tree{}, k})), k2))(Equal.cong(Maybe<&2, Bk.Def>, Bool, z => Maybe.is_some(&2, Bk.Def, z), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(D.Env.book(E))), Some{d}, at))(h)) : R.True(Fs.Parts.has(S.Prog.parts(p), Nt.Home.def{Nt.Side.tree{}, k}))}
  +q = {Tk.fst({j == k : List<&2, Word(8n)>}, Cf.Starts(Fc.Info.args(D.Info.of(D.Env.book(E), k)), dead), Cf.fun.flags(D.Env.book(E), k, j, dead, c, e)) : {j == k : List<&2, Word(8n)>}}
  Tk.fst(Pr.Has(Ps.Side.specs(Nt.Side.tree{}, Nm.Trie.empty{}, Nil{}, Cd.Def.fun{k, dead, c}), E), Pr.Joined.in(p, k), trees(k)(dead)(c)((%q : {Cd.Def.find(D.Env.defs(E), k) == Some{Cd.Def.fun{_, dead, c}} : Maybe<&2, Cd.Def>}; e))(has))

# K's call
# --------

# K calls a function with the list vs, and is at its code c after the next step
def Calling(-x: R.Cx, -m: Nat, -k: List<&2, Word(8n)>, -vs: Cd.Val, -kf: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, List<&2, Word(8n)>, j => Sigma<&2, &2, Bool, dead => Sigma<&2, &2, Cd.Code, c =>
    R.P3({Cd.Def.find(R.Cx.defs(x), k) == Some{Cd.Def.fun{j, dead, c}} : Maybe<&2, Cd.Def>}, {R.Cx.at(x, 1n+m) == Cd.Step.next{Cd.State{c, Cd.Val.con{vs, Cd.Val.nil{}}, kf}} : Cd.Step}, R.Held(x, 1n+m, 0n, R.Hands(vs, kf)))>>>

# LEMMA: a call with one argument or more
def call.right(+k: List<&2, Word(8n)>, +a: Cd.Atom, +as: List<&2, Cd.Atom>, +p: Fs.Prog, +x: R.Cx, real: N.Real(x), +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, info: R.Info.part(Nm.Trie.get(Fc.Info, k, ns), D.Info.of(D.Env.book(R.Cx.env(x)), k)), calls: S.Entries(R.Cx.env(x)),
  trees: Pr.Trees(p, R.Cx.env(x)), +ls: List<&2, Ps.Lv>, +n: Nat, -u: Nat, +g: Bool, kd: K.Kd(Cd.Code.call{k, Con{a, as}}, R.Cx.defs(x), Re.Lvs.shs(ls), g), w: R.True(H.Code.in(C.Code.plain(Cd.Code.call{k, Con{a, as}}, Fa.Place{h, ns}, ls, n, u), S.Env.names(R.Cx.env(x)), S.Prog.parts(p))),
  +n0: Nat, +q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, hr: C.Here(Cd.Code.call{k, Con{a, as}}, ls, n, g, x, n0, env, fs)) -> N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.call{k, Con{a, as}}, Fa.Place{h, ns}, ls, n, u), env, fs}):
  match kd:
    case Tuple{+gf, kt}:
      En.here.use(Cd.Code.call{k, Con{a, as}}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.call{k, Con{a, as}}, Fa.Place{h, ns}, ls, n, u), env, fs}), hr, +m => +xs => +kf => +l => +e => i => s => +b =>
        {\{Tuple: +vs => \{Tuple: +ev => +ats => {\{Tuple: +j3 => \{Tuple: +dead3 => \{Tuple: +c3 => \{Tuple: +fd2 => \{Tuple: +k0 => +hd => By.maybe.of(List<&2, Fl.Atom>, Fa.Atoms.fit(Fc.Info.args(Nm.Trie.get(Fc.Info, k, ns)), Con{C.Atom.at(ls, a), C.Atoms.at(ls, as)}), f3 => @w2: R.True(H.Code.in(Fa.Call.code(f3, k, Con{C.Atom.at(ls, a), C.Atoms.at(ls, as)}, n), S.Env.names(R.Cx.env(x)), S.Prog.parts(p))) -> N.Runs(p, x, n0, q, Fl.State{Fa.Call.code(f3, k, Con{C.Atom.at(ls, a), C.Atoms.at(ls, as)}, n), env, fs}), +e3 => w2 => list.runs(Con{C.Atom.at(ls, a), C.Atoms.at(ls, as)}, vs, p, x, n0, q, env, fs, n, s, a3 => _ => Fl.Code.jump{Nt.Fn.tree(k), [a3]}, ats, +env2 => +a3 => _ => _ => _ => y => {\{Tuple: spec => \{Tuple: gets => gives => \{Tuple: +v4 => \{Tuple: at => d => Kt.end(p, x, n0, q, Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [a3]}, env2, fs}, (Fl.Val.con{v4, Fl.Val.nil{}}, ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env2, a3), Some{v4}, at) : {Fl.Atom.vals.con(_, Some{Fl.Val.nil{}}) == Some{Fl.Val.con{v4, Fl.Val.nil{}}} : Maybe<&2, Fl.Val>}; {==}), (Tr.Zero.tpl(c3), (1n+m, (kf, ({==}, (De.later.lt(n0, 1n+m, q, 0n, Wr.le.lt(n0, m, l)), (spec, ((%Equal.sym(Bool, N.Fn.gives(R.Cx.env(x), Nt.Fn.tree(k)), False{}, gives) : N.Below(R.Cx.env(x), _, fs, kf); En.below.term(g, x, fs, kf, gf, b)), ((%Equal.sym(D.Fit, D.Fn.gets(R.Cx.env(x), Nt.Fn.tree(k)), D.Fit.of{False{}, [1n]}, gets) : N.Place(_, Tr.Zero.tpl(c3), x, 1n+m, Fl.Val.con{v4, Fl.Val.nil{}}, kf); Tr.zero.place(c3, x, 1n+m, v4, vs, kf, d, ats.con(vs, C.Atom.at(ls, a), C.Atoms.at(ls, as), R.Cx.env(x), env, z22 => R.True(D.Val.is_long(1n, z22)), ats, v3 => ys => _ => t => r => Tk.and.i(Ks.Val.is_term(v3), Ks.Val.are_terms(ys), t, {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => t22 => t22; \{}}; \{}}; \{}} : @h23: Vals(Fl.Atom.vals(env, C.Atoms.at(ls, as)), R.Cx.env(x), ys) -> R.True(Ks.Val.are_terms(ys))}(ats.vals(C.Atoms.at(ls, as), R.Cx.env(x), env, ys, r)))), k0, {\{Tuple: +first => \{Tuple: +u2 => \{Tuple: a2 => b2 => (first, (u2, (a2, L.le([Sp.Val.words(vs, False{}), Sp.Frames.words(kf), R.Gives(Tr.list(vs), kf), u2], [L.F{L.V{2n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.V{3n}}], L.V{2n}, L.P{L.C{4n}, L.V{3n}}, (Tr.list.le(vs, kf), (b2, {==})))))); \{}}; \{}}; \{}} : @h22: R.Held(x, 1n+m, 0n, R.Hands(vs, kf)) -> R.Held(x, 1n+m, 4n, R.Gives(Tr.list(vs), kf))}(hd))), Unit{}))))))))))); \{}}; \{}}; \{}}; \{}} : @t2: Tr.Zero(R.Cx.env(x), k, c3) -> @h4: Sigma<&2, &2, Fl.Val, v2 => R.P2({Fl.Atom.val(env2, a3) == Some{v2} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), v2), vs))> -> N.Runs(p, x, n0, q, Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [a3]}, env2, fs})}(Tr.zero.of(R.Cx.env(x), k, dead3, c3, fun.side(p, R.Cx.env(x), trees, k, j3, dead3, c3, fd2, list.in(Con{C.Atom.at(ls, a), C.Atoms.at(ls, as)}, n, a3 => _ => Fl.Code.jump{Nt.Fn.tree(k), [a3]}, S.Env.names(R.Cx.env(x)), S.Prog.parts(p), R.True(H.Fn.in(Nt.Fn.tree(k), S.Env.names(R.Cx.env(x)), S.Prog.parts(p))), w2, a3 => _ => h32 => Tk.and.l(H.Fn.in(Nt.Fn.tree(k), S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Atoms.in([a3], S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), h32)))), Se.at.val(a3, R.Cx.env(x), env2, vs, y))), +xs0 => +e3 => w2 => {\{Tuple: +ws => \{Tuple: +z3 => \{Tuple: s3 => r2 => {\{Tuple: +us => \{Tuple: e2 => \{Tuple: du => w3 => Kt.end(p, x, n0, q, Fl.State{Fl.Code.jump{Nt.Fn.call(k), xs0}, env, fs}, call.near(x, n0, q, k, Cd.Def.fun{j3, dead3, c3}, Fc.Info.args(Nm.Trie.get(Fc.Info, k, ns)), xs0, env, fs, kf, us, ws, 1n+m, Wr.le.lt(n0, m, l), fd2, By.maybe(Fc.Info, Nm.Trie.get(Fc.Info, k, ns), i2 => @h25: R.Info.part(i2, D.Info.of(D.Env.book(R.Cx.env(x)), k)) -> @f2: {Fa.Atoms.fit(Fc.Info.args(i2), Con{C.Atom.at(ls, a), C.Atoms.at(ls, as)}) == Some{xs0} : Maybe<&2, List<&2, Fl.Atom>>} -> {Fc.Info.args(D.Info.of(D.Env.book(R.Cx.env(x)), k)) == Fc.Info.args(i2) : List<&2, Bool>}, h25 => f2 => Tk.none.some(List<&2, Fl.Atom>, {Fc.Info.args(D.Info.of(D.Env.book(R.Cx.env(x)), k)) == Nil{} : List<&2, Bool>}, xs0, f2), +i0 => h25 => f2 => Equal.cong(Maybe<&2, Fc.Info>, List<&2, Bool>, z4 => Fc.Info.args(z4), D.Info.of(D.Env.book(R.Cx.env(x)), k), Some{i0}, h25))(info)(e3), e2, du, s3, w3, (%z3 : {R.Cx.at(x, 1n+m) == Cd.Step.next{Cd.State{Dr.Def.code(Cd.Def.fun{j3, dead3, c3}), Cd.Val.con{_, Cd.Val.nil{}}, kf}} : Cd.Step}; k0), (%z3 : R.Held(x, 1n+m, 2n, R.Hands(_, kf)); Kt.held.more(x, 1n+m, 0n, 2n, R.Hands(vs, kf), {==}, hd)), calls, En.below.term(g, x, fs, kf, gf, b))); \{}}; \{}}; \{}} : @h24: Vals(Fl.Atom.vals(env, xs0), R.Cx.env(x), ws) -> N.Runs(p, x, n0, q, Fl.State{Fl.Code.jump{Nt.Fn.call(k), xs0}, env, fs})}(ats.vals(xs0, R.Cx.env(x), env, ws, r2)); \{}}; \{}}; \{}} : @h5: Fits(Fc.Info.args(Nm.Trie.get(Fc.Info, k, ns)), xs0, vs, R.Cx.env(x), env) -> N.Runs(p, x, n0, q, Fl.State{Fl.Code.jump{Nt.Fn.call(k), xs0}, env, fs})}(fit.are(Fc.Info.args(Nm.Trie.get(Fc.Info, k, ns)), Con{C.Atom.at(ls, a), C.Atoms.at(ls, as)}, xs0, vs, R.Cx.env(x), env, e3, ats)))(w); \{}}; \{}}; \{}}; \{}}; \{}} : @h6: Calling(x, m, k, vs, kf) -> N.Runs(p, x, n0, q, Fl.State{Fa.Call.code(Fa.Atoms.fit(Fc.Info.args(Nm.Trie.get(Fc.Info, k, ns)), Con{C.Atom.at(ls, a), C.Atoms.at(ls, as)}), k, Con{C.Atom.at(ls, a), C.Atoms.at(ls, as)}, n), env, fs})}((+f = {Cd.Def.find(R.Cx.defs(x), k) : Maybe<&2, Cd.Def>}; +s4 = {Cd.State{Cd.Code.call{k, Con{a, as}}, xs, kf} : Cd.State}; +st = {Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z => Cd.Step.with(z, v => Cd.Step.call(f, v, kf)), Cd.Atom.vals(R.Cx.defs(x), xs, Con{a, as}), Some{vs}, ev) : {Cd.State.step(R.Cx.defs(x), s4) == Cd.Step.call(f, vs, kf) : Cd.Step}}; {\{Tuple: +j2 => \{Tuple: +dead2 => \{Tuple: +c2 => \{Tuple: fd => q2 => (+s2 = {Cd.State{Cd.Code.call{k, Con{a, as}}, xs, kf} : Cd.State}; (j2, (dead2, (c2, (fd, (Equal.trans(Cd.Step, R.Cx.at(x, 1n+m), Cd.State.step(R.Cx.defs(x), s2), Cd.Step.next{Cd.State{c2, Cd.Val.con{vs, Cd.Val.nil{}}, kf}}, Ru.at.next(x, m, s2, e), Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), s2), Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), vs, kf), Cd.Step.next{Cd.State{c2, Cd.Val.con{vs, Cd.Val.nil{}}, kf}}, st, q2)), Ru.held.now(x, m, s2, e, R.Hands(vs, kf), Equal.cong(Maybe<&2, Cd.Val>, Maybe<&2, Nat>, z2 => Some{Nat.add(Sp.Maybe.words(z2), Sp.Frames.words(kf))}, Cd.Atom.vals(R.Cx.defs(x), xs, Con{a, as}), Some{vs}, ev)))))))); \{}}; \{}}; \{}}; \{}} : @h3: Calls(Cd.Def.find(R.Cx.defs(x), k), vs, kf) -> Calling(x, m, k, vs, kf)}({\{Some: \{Cd.Def.fun: +j => +dead => +c => h2 => (j, (dead, (c, ({==}, {==})))); \{Cd.Def.run: +w1074 => +w1075 => h2 => Tk.ft(Calls(Some{Cd.Def.run{w1074, w1075}}, vs, kf), h2); \{}}}; \{None: h2 => Tk.ft(Calls(None{}, vs, kf), h2); \{}}} : @d2: Maybe<&2, Cd.Def> -> @h2: {R.Step.is_wrong(Cd.Step.call(d2, vs, kf)) == False{} : Bool} -> Calls(d2, vs, kf)}(f, (%st : {R.Step.is_wrong(_) == False{} : Bool}; Sk.step.fine(x, real, m, s4, e)))))); \{}}; \{}} : @h7: Terms(Cd.Atom.vals(R.Cx.defs(x), xs, Con{a, as}), Con{C.Atom.at(ls, a), C.Atoms.at(ls, as)}, R.Cx.env(x), env) -> N.Runs(p, x, n0, q, Fl.State{Fa.Call.code(Fa.Atoms.fit(Fc.Info.args(Nm.Trie.get(Fc.Info, k, ns)), Con{C.Atom.at(ls, a), C.Atoms.at(ls, as)}), k, Con{C.Atom.at(ls, a), C.Atoms.at(ls, as)}, n), env, fs})}(atoms.terms(Con{a, as}, ls, xs, R.Cx.env(x), env, i, kt)))

# LEMMA: a def without arguments
def jump.right(+k: List<&2, Word(8n)>, +p: Fs.Prog, +x: R.Cx, real: N.Real(x), calls: S.Entries(R.Cx.env(x)), +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, kd: K.False(g), +n0: Nat, +q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  hr: C.Here(Cd.Code.jump{k}, ls, n, g, x, n0, env, fs)) -> N.Runs(p, x, n0, q, Fl.State{Fl.Code.jump{Nt.Fn.call(k), Nil{}}, env, fs}):
  En.here.use(Cd.Code.jump{k}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{Fl.Code.jump{Nt.Fn.call(k), Nil{}}, env, fs}), hr, +m => +xs => +kf => l => +e => i => s => b =>
    {\{Tuple: +j => \{Tuple: +c => \{Tuple: +fd => st => Kt.end(p, x, n0, q, Fl.State{Fl.Code.jump{Nt.Fn.call(k), Nil{}}, env, fs}, call.near(x, n0, q, k, Cd.Def.run{j, c}, Nil{}, Nil{}, env, fs, kf, Fl.Val.nil{}, Cd.Val.nil{}, 1n+m, Wr.le.lt(n0, m, l), fd, Cf.run.flags(D.Env.book(R.Cx.env(x)), k, j, c, fd), {==}, {==}, Unit{}, {==}, Equal.trans(Cd.Step, R.Cx.at(x, 1n+m), Cd.Step.jump(Cd.Def.find(R.Cx.defs(x), k), kf), Cd.Step.next{Cd.State{c, Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}, kf}}, Ru.at.next(x, m, Cd.State{Cd.Code.jump{k}, xs, kf}, e), st), Kt.held.more(x, 1n+m, 0n, 2n, R.Hands(Cd.Val.nil{}, kf), {==}, Ru.held.now(x, m, Cd.State{Cd.Code.jump{k}, xs, kf}, e, R.Hands(Cd.Val.nil{}, kf), {==})), calls, En.below.term(g, x, fs, kf, kd, b))); \{}}; \{}}; \{}} : @h2: Jumps(Cd.Def.find(R.Cx.defs(x), k), kf) -> N.Runs(p, x, n0, q, Fl.State{Fl.Code.jump{Nt.Fn.call(k), Nil{}}, env, fs})}(jumps.fine(Cd.Def.find(R.Cx.defs(x), k), kf, Sk.step.fine(x, real, m, Cd.State{Cd.Code.jump{k}, xs, kf}, e))))
