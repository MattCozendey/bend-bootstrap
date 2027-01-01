# Flow: extending value sequences
# ==============================
#
# A sequence is a chain of Val.con. Every other value ends the chain.
# The same laws serve the level tables in Drive and the environments in Select.

import Base
import ../impl.bend as Fl
import ./view.bend as V

def length.snoc(env: Fl.Val, u: Fl.Val) -> {Fl.Val.length(Fl.Val.snoc(env, u)) == 1n+Fl.Val.length(env) : Nat}:
  V.val.con.ind(~Fl.Val, ~(x => e => {Fl.Val.length(Fl.Val.snoc(e, x)) == 1n+Fl.Val.length(e) : Nat}),
    ~(_ => {1n == 1n : Nat}), ~(+_ => {==}),
    ~(+x => +_ => +e => ih => Equal.cong(Nat, Nat, n => 1n+n, Fl.Val.length(Fl.Val.snoc(e, x)), 1n+Fl.Val.length(e), ih)),
    ~(+_ => {==}), u, env)

def length.append(env: Fl.Val, +vs: Fl.Val) ->
    {Fl.Val.length(Fl.Val.append(env, vs)) == Nat.add(Fl.Val.length(env), Fl.Val.length(vs)) : Nat}:
  V.val.con.ind(~Fl.Val,
    ~(xs => e => {Fl.Val.length(Fl.Val.append(e, xs)) == Nat.add(Fl.Val.length(e), Fl.Val.length(xs)) : Nat}),
    ~(xs => {Fl.Val.length(xs) == Fl.Val.length(xs) : Nat}), ~(+_ => {==}),
    ~(+xs => +_ => +e => ih => Equal.cong(Nat, Nat, n => 1n+n,
      Fl.Val.length(Fl.Val.append(e, xs)), Nat.add(Fl.Val.length(e), Fl.Val.length(xs)), ih)),
    ~(+_ => {==}), vs, env)

# The first new level is the old length, regardless of the rest of the suffix.
def at.append(env: Fl.Val, -u: Fl.Val, -vs: Fl.Val) ->
    {Fl.Val.at(Fl.Val.append(env, Fl.Val.con{u, vs}), Fl.Val.length(env)) == Some{u} : Maybe<&2, Fl.Val>}:
  V.val.con.rec(~Unit, ~Type,
    ~(_ => e => @-x: Fl.Val -> @-xs: Fl.Val ->
      {Fl.Val.at(Fl.Val.append(e, Fl.Val.con{x, xs}), Fl.Val.length(e)) == Some{x} : Maybe<&2, Fl.Val>}),
    ~(_ => _ => @-x: Fl.Val -> @-xs: Fl.Val -> {Some{x} == Some{x} : Maybe<&2, Fl.Val>}),
    ~(_ => _ => result => result), ~(+_ => +_ => x => xs => {==}), ~(+_ => +_ => +_ => ih => ih), ~(+_ => {==}), Unit{}, env)(u, vs)

def at.snoc(env: Fl.Val, -u: Fl.Val) ->
    {Fl.Val.at(Fl.Val.snoc(env, u), Fl.Val.length(env)) == Some{u} : Maybe<&2, Fl.Val>}:
  V.val.con.rec(~Unit, ~Type,
    ~(_ => e => @-x: Fl.Val -> {Fl.Val.at(Fl.Val.snoc(e, x), Fl.Val.length(e)) == Some{x} : Maybe<&2, Fl.Val>}),
    ~(_ => _ => @-x: Fl.Val -> {Some{x} == Some{x} : Maybe<&2, Fl.Val>}),
    ~(_ => _ => result => result), ~(+_ => +_ => x => {==}), ~(+_ => +_ => +_ => ih => ih), ~(+_ => {==}), Unit{}, env)(u)

def append.one(env: Fl.Val, +u: Fl.Val) -> {Fl.Val.append(env, Fl.Val.con{u, Fl.Val.nil{}}) == Fl.Val.snoc(env, u) : Fl.Val}:
  V.val.con.ind(~Fl.Val,
    ~(x => e => {Fl.Val.append(e, Fl.Val.con{x, Fl.Val.nil{}}) == Fl.Val.snoc(e, x) : Fl.Val}),
    ~(x => {Fl.Val.con{x, Fl.Val.nil{}} == Fl.Val.con{x, Fl.Val.nil{}} : Fl.Val}), ~(+_ => {==}),
    ~(+x => +a => +e => ih => Equal.cong(Fl.Val, Fl.Val, z => Fl.Val.con{a, z},
      Fl.Val.append(e, Fl.Val.con{x, Fl.Val.nil{}}), Fl.Val.snoc(e, x), ih)), ~(+_ => {==}), u, env)

def Assoc(-xs: Fl.Val, -e: Fl.Val) -> Type:
  @+ys: Fl.Val -> {Fl.Val.append(Fl.Val.append(e, xs), ys) == Fl.Val.append(e, Fl.Val.append(xs, ys)) : Fl.Val}

def assoc.step(+xs: Fl.Val, +a: Fl.Val, +e: Fl.Val, ih: Assoc(xs, e)) -> Assoc(xs, Fl.Val.con{a, e}):
  +ys => Equal.cong(Fl.Val, Fl.Val, z => Fl.Val.con{a, z},
    Fl.Val.append(Fl.Val.append(e, xs), ys), Fl.Val.append(e, Fl.Val.append(xs, ys)), ih(ys))

def append.assoc(e: Fl.Val, +xs: Fl.Val, +ys: Fl.Val) ->
    {Fl.Val.append(Fl.Val.append(e, xs), ys) == Fl.Val.append(e, Fl.Val.append(xs, ys)) : Fl.Val}:
  V.val.con.rec(~Fl.Val, ~Type, ~(vs => env => Assoc(vs, env)),
    ~(vs => _ => @+ws: Fl.Val -> {Fl.Val.append(vs, ws) == Fl.Val.append(vs, ws) : Fl.Val}),
    ~(_ => _ => result => result), ~(+_ => +_ => +_ => {==}), ~assoc.step, ~(+_ => {==}), xs, e)(ys)

# Two consequences of associativity and the singleton law.
def append.snoc(+env: Fl.Val, +u: Fl.Val, +vs: Fl.Val) ->
    {Fl.Val.append(Fl.Val.snoc(env, u), vs) == Fl.Val.append(env, Fl.Val.con{u, vs}) : Fl.Val}:
  %append.one(env, u) : {Fl.Val.append(_, vs) == Fl.Val.append(env, Fl.Val.con{u, vs}) : Fl.Val}
  append.assoc(env, Fl.Val.con{u, Fl.Val.nil{}}, vs)

def snoc.append(+env: Fl.Val, +vs: Fl.Val, +u: Fl.Val) ->
    {Fl.Val.snoc(Fl.Val.append(env, vs), u) == Fl.Val.append(env, Fl.Val.snoc(vs, u)) : Fl.Val}:
  %append.one(Fl.Val.append(env, vs), u) : {_ == Fl.Val.append(env, Fl.Val.snoc(vs, u)) : Fl.Val}
  %append.one(vs, u) : {Fl.Val.append(Fl.Val.append(env, vs), Fl.Val.con{u, Fl.Val.nil{}}) == Fl.Val.append(env, _) : Fl.Val}
  append.assoc(env, vs, Fl.Val.con{u, Fl.Val.nil{}})
