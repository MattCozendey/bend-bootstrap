# Drive, codes: instructions on a name that is built
# ==================================================
#
# The value of a name is at an atom, where it stands for the value of K. So Flow's
# instruction does there what the instruction of K does.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_spec.bend as V
import ./code_kit.bend as Ki
import ./code_sym.bend as Sy
import ./code_act.bend as Ac
import ./test_ent.bend as En
# the laws of other packages that the proofs use are filled in these files
import ./val_imm.bend as Vi
import ./val_den.bend as Vd
import ../../../Shared/proofs/split.bend as By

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

# the value of a name whose entry e has the place a
def place.use(+e: Dr.Ent, +a: Fl.Atom, +x: R.Cx, -i: Nat, +env: Fl.Val, -r: D.Rho(), +v: Cd.Val, -G: Type, +h: R.EntOk(e, x, i, env, r, v), q: {Ac.Ent.at(e) == Some{a} : Maybe<&2, Fl.Atom>},
  f: @+u: Fl.Val -> @+p: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>} -> @+d: V.Is(R.Cx.env(x), u, v) -> @+t: R.True(Fl.Val.is_term(u)) -> G) -> G:
  Ki.sig.use(Fl.Val, u => At(a, R.Cx.env(x), env, v, u), G,
    {\{Fl.Atom.loc: +j => h4 => By.maybe(Fl.Val, Fl.Val.at(env, j), m => @h2: R.Is(D.Vals.den(m, R.Cx.env(x)), v) -> Sigma<&2, &2, Fl.Val, u2 => R.P2({m == Some{u2} : Maybe<&2, Fl.Val>}, V.Is(R.Cx.env(x), u2, v))>, h2 => Sy.no.use(Sigma<&2, &2, Fl.Val, u2 => R.P2({None{} == Some{u2} : Maybe<&2, Fl.Val>}, V.Is(R.Cx.env(x), u2, v))>, v, h2), +u2 => h2 => (u2, ({==}, h2)))(h4); \{Fl.Atom.imm: +u3 => h4 => (u3, ({==}, By.bool(R.Node.is_closure(Dr.Ent.node(e)), clo => @h3: R.Imm.is(clo, R.Cx.env(x), u3, v) -> V.Is(R.Cx.env(x), u3, v), h3 => h3, h3 => V.val.imm(R.Cx.env(x), u3, v, h3))(h4))); \{}}} : @a2: Fl.Atom -> @h4: R.Built(Some{a2}, Dr.Ent.node(e), R.Cx.env(x), env, v) -> Sigma<&2, &2, Fl.Val, u4 => At(a2, R.Cx.env(x), env, v, u4)>}(a, (%q : R.Built(_, Dr.Ent.node(e), R.Cx.env(x), env, v); En.ent.built(e, x, i, env, r, v, h) : R.Built(Some{a}, Dr.Ent.node(e), R.Cx.env(x), env, v))),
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
