# Drive, codes: instructions on a name that is built
# ==================================================
#
# The value of a name is at an atom, where it stands for the value of K. So Flow's
# instruction does there what the instruction of K does.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_spec.bend as V
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_act.bend as Ac
import ./test_ent.bend as En
# the laws of other packages that the proofs use are filled in these files
import ./val_imm.bend as Vi
import ./val_den.bend as Vd

# Places
# ------

def clean.term(v: Cd.Val, h: R.True(Ks.Val.is_clean(v))) -> R.True(Ks.Val.is_term(v)):
  match v:
    case Cd.Val.nil{}:
      h
    case Cd.Val.con{_, _}:
      h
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
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}

# the value v of K is at the atom a, as u
def At(-a: Fl.Atom, -E: D.Env, -env: Fl.Val, -v: Cd.Val, -u: Fl.Val) -> Data:
  R.P2({Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, V.Is(E, u, v))

def loc.at(m: Maybe<&2, Fl.Val>, -E: D.Env, -v: Cd.Val, h: R.Is(D.Vals.den(m, E), v)) -> Sigma<&2, &2, Fl.Val, u => R.P2({m == Some{u} : Maybe<&2, Fl.Val>}, V.Is(E, u, v))>:
  match m:
    case Some{+u}:
      (u, ({==}, h))
    case None{}:
      Sy.no.use(Sigma<&2, &2, Fl.Val, u => R.P2({None{} == Some{u} : Maybe<&2, Fl.Val>}, V.Is(E, u, v))>, v, h)

def imm.at(clo: Bool, +E: D.Env, +u: Fl.Val, +v: Cd.Val, h: R.Imm.is(clo, E, u, v)) -> V.Is(E, u, v):
  match clo:
    case True{}:
      h
    case False{}:
      V.val.imm(E, u, v, h)

def built.at(a: Fl.Atom, +nd: Dr.Node, +E: D.Env, +env: Fl.Val, +v: Cd.Val, h: R.Built(Some{a}, nd, E, env, v)) -> Sigma<&2, &2, Fl.Val, u => At(a, E, env, v, u)>:
  match a:
    case Fl.Atom.loc{+j}:
      loc.at(Fl.Val.at(env, j), E, v, h)
    case Fl.Atom.imm{+u}:
      (u, ({==}, imm.at(R.Node.is_closure(nd), E, u, v, h)))

# the value of a name whose entry e has the place a
def place.use(+e: Dr.Ent, +a: Fl.Atom, +x: R.Cx, -i: Nat, +env: Fl.Val, -r: D.Rho(), +v: Cd.Val, -G: Type, +h: R.EntOk(e, x, i, env, r, v), q: {Ac.Ent.at(e) == Some{a} : Maybe<&2, Fl.Atom>},
  f: @+u: Fl.Val -> @+p: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>} -> @+d: V.Is(R.Cx.env(x), u, v) -> @+t: R.True(Fl.Val.is_term(u)) -> G) -> G:
  Ki.sig.use(Fl.Val, u => At(a, R.Cx.env(x), env, v, u), G,
    built.at(a, Dr.Ent.node(e), R.Cx.env(x), env, v, (%q : R.Built(_, Dr.Ent.node(e), R.Cx.env(x), env, v); En.ent.built(e, x, i, env, r, v, h) : R.Built(Some{a}, Dr.Ent.node(e), R.Cx.env(x), env, v))),
    u => w => Ki.p2.use({Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, V.Is(R.Cx.env(x), u, v), G, w,
      p => d => f(u, p, d, Equal.trans(Bool, Fl.Val.is_term(u), Ks.Val.is_term(v), True{}, V.val.term(R.Cx.env(x), u, v, d), clean.term(v, En.ent.clean(e, x, i, env, r, v, h))))))

# Instructions of Flow
# --------------------

def atom.fine(-env: Fl.Val, -a: Fl.Atom, -u: Fl.Val, p: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, t: R.True(Fl.Val.is_term(u))) -> {Fl.Atom.is_term(env, a) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, p) : {Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{})) == True{} : Bool}
  t

def ran.data(+a: Fl.Atom, +env: Fl.Val, +u: Fl.Val, +p: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, t: R.True(Fl.Val.is_term(u))) ->
  {R.Ran.step(Fl.Step.if(Fl.Val.is_data(u), Fl.State{Fl.Code.stuck{}, env, Nil{}})) == R.Bind.ran(Dr.Bind.data{a}, env) : R.Ran}:
  %Equal.sym(Bool, Fl.Atom.is_term(env, a), True{}, atom.fine(env, a, u, p, t)) : {R.Ran.step(Fl.Step.if(Fl.Val.is_data(u), Fl.State{Fl.Code.stuck{}, env, Nil{}})) == R.Ran.step(Fl.State.step.if(_, Nil{}, Fl.State{Fl.Code.data{a, Fl.Code.stuck{}}, env, Nil{}})) : R.Ran}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, p) :
    {R.Ran.step(Fl.Step.if(Fl.Val.is_data(u), Fl.State{Fl.Code.stuck{}, env, Nil{}})) == R.Ran.step(Fl.Step.with(_, v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{Fl.Code.stuck{}, env, Nil{}}))) : R.Ran}
  {==}

def ran.rfl(+a: Fl.Atom, +env: Fl.Val, +u: Fl.Val, +p: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, t: R.True(Fl.Val.is_term(u))) ->
  {R.Ran.step(Fl.Step.rfl(u, Fl.State{Fl.Code.stuck{}, env, Nil{}})) == R.Bind.ran(Dr.Bind.rfl{a}, env) : R.Ran}:
  %Equal.sym(Bool, Fl.Atom.is_term(env, a), True{}, atom.fine(env, a, u, p, t)) : {R.Ran.step(Fl.Step.rfl(u, Fl.State{Fl.Code.stuck{}, env, Nil{}})) == R.Ran.step(Fl.State.step.if(_, Nil{}, Fl.State{Fl.Code.rfl{a, Fl.Code.stuck{}}, env, Nil{}})) : R.Ran}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, p) :
    {R.Ran.step(Fl.Step.rfl(u, Fl.State{Fl.Code.stuck{}, env, Nil{}})) == R.Ran.step(Fl.Step.with(_, v => Fl.Step.rfl(v, Fl.State{Fl.Code.stuck{}, env, Nil{}}))) : R.Ran}
  {==}

def ran.split(+d: Bool, +a: Fl.Atom, +env: Fl.Val, +u: Fl.Val, +p: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, t: R.True(Fl.Val.is_term(u))) ->
  {R.Ran.step(Fl.Step.split(d, Fl.Val.two(u), Fl.Code.stuck{}, env, Nil{})) == R.Bind.ran(Dr.Bind.split{d, a}, env) : R.Ran}:
  %Equal.sym(Bool, Fl.Atom.is_term(env, a), True{}, atom.fine(env, a, u, p, t)) : {R.Ran.step(Fl.Step.split(d, Fl.Val.two(u), Fl.Code.stuck{}, env, Nil{})) == R.Ran.step(Fl.State.step.if(_, Nil{}, Fl.State{Fl.Code.split{d, a, Fl.Code.stuck{}}, env, Nil{}})) : R.Ran}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, p) :
    {R.Ran.step(Fl.Step.split(d, Fl.Val.two(u), Fl.Code.stuck{}, env, Nil{})) == R.Ran.step(Fl.Step.with(_, v => Fl.Step.split(d, Fl.Val.two(v), Fl.Code.stuck{}, env, Nil{}))) : R.Ran}
  {==}

def ran.unpair(+a: Fl.Atom, +env: Fl.Val, +u: Fl.Val, +p: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, t: R.True(Fl.Val.is_term(u))) ->
  {R.Ran.step(Fl.Step.unpair(Fl.Val.two(u), Fl.Code.stuck{}, env, Nil{})) == R.Bind.ran(Dr.Bind.unpair{a}, env) : R.Ran}:
  %Equal.sym(Bool, Fl.Atom.is_term(env, a), True{}, atom.fine(env, a, u, p, t)) : {R.Ran.step(Fl.Step.unpair(Fl.Val.two(u), Fl.Code.stuck{}, env, Nil{})) == R.Ran.step(Fl.State.step.if(_, Nil{}, Fl.State{Fl.Code.unpair{a, Fl.Code.stuck{}}, env, Nil{}})) : R.Ran}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, p) :
    {R.Ran.step(Fl.Step.unpair(Fl.Val.two(u), Fl.Code.stuck{}, env, Nil{})) == R.Ran.step(Fl.Step.with(_, v => Fl.Step.unpair(Fl.Val.two(v), Fl.Code.stuck{}, env, Nil{}))) : R.Ran}
  {==}

def ran.norm(+a: Fl.Atom, +env: Fl.Val, +u: Fl.Val, +p: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, t: R.True(Fl.Val.is_term(u))) ->
  {R.Ran.step(Fl.Step.bind(Fl.Val.norm(u), Fl.Code.stuck{}, env, Nil{})) == R.Bind.ran(Dr.Bind.norm{a}, env) : R.Ran}:
  %Equal.sym(Bool, Fl.Atom.is_term(env, a), True{}, atom.fine(env, a, u, p, t)) : {R.Ran.step(Fl.Step.bind(Fl.Val.norm(u), Fl.Code.stuck{}, env, Nil{})) == R.Ran.step(Fl.State.step.if(_, Nil{}, Fl.State{Fl.Code.norm{a, Fl.Code.stuck{}}, env, Nil{}})) : R.Ran}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, p) :
    {R.Ran.step(Fl.Step.bind(Fl.Val.norm(u), Fl.Code.stuck{}, env, Nil{})) == R.Ran.step(Fl.Step.with(_, v => Fl.Step.bind(Fl.Val.norm(v), Fl.Code.stuck{}, env, Nil{}))) : R.Ran}
  {==}
