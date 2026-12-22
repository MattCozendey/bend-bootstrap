# flat: operations
# ================
#
# An operation adds a value to those of the block.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/tab_kit.bend as Tk
import ../../Drive/proofs/code_sym.bend as Sy
import ../../Drive/proofs/code_two.bend as Two
# the law val.term is filled in this file
import ../../Drive/proofs/val_den.bend as Vd
import ../../Drive/proofs/val_spec.bend as V
import ./run_env.bend as Re
import ./run_step_env.bend as Se
import ./run_step_kit.bend as Sk

# a block with more values has the first one of these too
def con.more(b: Fl.Val, -a1: Fl.Val, -b1: Fl.Val, -G: Fl.Val -> Type, h: Tk.More(Fl.Val.con{a1, b1}, b), f: @+b2: Fl.Val -> @+r: Tk.More(b1, b2) -> G(Fl.Val.con{a1, b2})) -> G(b):
  match b h:
    case Fl.Val.con{+a2, +b2} Tuple{e, r}:
      %Equal.sym(Fl.Val, a2, a1, e) : G(Fl.Val.con{_, b2})
      f(b2)(r)
    case Fl.Val.lab{+k} h0:
      Empty.absurd(G(Fl.Val.lab{k}), h0)
    case Fl.Val.rfl{} h0:
      Empty.absurd(G(Fl.Val.rfl{}), h0)
    case Fl.Val.opq{} h0:
      Empty.absurd(G(Fl.Val.opq{}), h0)
    case Fl.Val.tup{+q, +a, +b} h0:
      Empty.absurd(G(Fl.Val.tup{q, a, b}), h0)
    case Fl.Val.ctor{+k, +vs} h0:
      Empty.absurd(G(Fl.Val.ctor{k, vs}), h0)
    case Fl.Val.nat{+n} h0:
      Empty.absurd(G(Fl.Val.nat{n}), h0)
    case Fl.Val.u32{+y} h0:
      Empty.absurd(G(Fl.Val.u32{y}), h0)
    case Fl.Val.word{+n, +w} h0:
      Empty.absurd(G(Fl.Val.word{n, w}), h0)
    case Fl.Val.odd{+k} h0:
      Empty.absurd(G(Fl.Val.odd{k}), h0)
    case Fl.Val.fun{+f0, +vs} h0:
      Empty.absurd(G(Fl.Val.fun{f0, vs}), h0)
    case Fl.Val.exp{+f0, +vs} h0:
      Empty.absurd(G(Fl.Val.exp{f0, vs}), h0)
    case Fl.Val.nil{} h0:
      Empty.absurd(G(Fl.Val.nil{}), h0)

def more.trans(a: Fl.Val, +b: Fl.Val, +c: Fl.Val, h: Tk.More(a, b), g: Tk.More(b, c)) -> Tk.More(a, c):
  match a:
    case Fl.Val.con{+a1, +b1}:
      con.more(b, a1, b1, z => (@g: Tk.More(z, c) -> Tk.More(Fl.Val.con{a1, b1}, c)), h, b2 => r => g2 =>
        con.more(c, a1, b2, z => Tk.More(Fl.Val.con{a1, b1}, z), g2, b3 => r2 => ({==}, more.trans(b1, b2, b3, r, r2))))(g)
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}

def op.then(+o: Fl.Op, -c: Fl.Code, +env: Fl.Val, -fs: List<&2, Fl.Frame>, -bs: List<&2, Fl.Block>, +v: Fl.Val, f: {Fl.Op.is_fine(o, env) == True{} : Bool}, r: {Fl.Op.run(o, env) == Some{v} : Maybe<&2, Fl.Val>}) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.op{o, c}, env, fs}) == Fl.Step.next{Fl.State{c, Fl.Val.snoc(env, v), fs}} : Fl.Step}:
  %Equal.sym(Bool, Fl.Op.is_fine(o, env), True{}, f) :
    {Fl.State.step.if(_, bs, Fl.State{Fl.Code.op{o, c}, env, fs}) == Fl.Step.next{Fl.State{c, Fl.Val.snoc(env, v), fs}} : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Op.run(o, env), Some{v}, r) :
    {Fl.Step.with(_, v1 => Fl.Step.next{Fl.State{c, Fl.Val.snoc(env, v1), fs}}) == Fl.Step.next{Fl.State{c, Fl.Val.snoc(env, v), fs}} : Fl.Step}
  {==}

# Runs
# ----

# the program does the operation o, and goes on with its value
def op.runs(-p: Fs.Prog, -x: R.Cx, -n: Nat, -q: Nat, +o: Fl.Op, -c: Fl.Code, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +v: Fl.Val, f: {Fl.Op.is_fine(o, env) == True{} : Bool}, r: {Fl.Op.run(o, env) == Some{v} : Maybe<&2, Fl.Val>},
  w: {0n == Fs.State.words(Fl.State{Fl.Code.op{o, c}, env, fs}) : Nat}, h: N.Runs(p, x, n, q, Fl.State{c, Fl.Val.snoc(env, v), fs})) -> N.Runs(p, x, n, q, Fl.State{Fl.Code.op{o, c}, env, fs}):
  Sk.quiet(p, x, n, q, Fl.State{Fl.Code.op{o, c}, env, fs}, Fl.State{c, Fl.Val.snoc(env, v), fs}, op.then(o, c, env, fs, Fs.Prog.blocks(p), v, f, r), w, h)

# what a value is that an atom has, and that this is one of a term
def term.val.at(-m: Maybe<&2, Fl.Val>, +E: D.Env, +y: Cd.Val, t: R.True(Ks.Val.is_term(y)), +u: Fl.Val, e: {m == Some{u} : Maybe<&2, Fl.Val>}, +d: R.Is(D.Val.den(E, u), y)) -> Sigma<&2, &2, Fl.Val, u => R.P3({m == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, u), y), R.True(Fl.Val.is_term(u)))>:
  (u, (e, (d, Equal.trans(Bool, Fl.Val.is_term(u), Ks.Val.is_term(y), True{}, V.val.term(E, u, y, d), t))))

def term.val.of(-m: Maybe<&2, Fl.Val>, +E: D.Env, +y: Cd.Val, t: R.True(Ks.Val.is_term(y)), h: Sigma<&2, &2, Fl.Val, u => R.P2({m == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, u), y))>) -> Sigma<&2, &2, Fl.Val, u => R.P3({m == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, u), y), R.True(Fl.Val.is_term(u)))>:
  match h:
    case Tuple{+u, Tuple{e, d}}:
      term.val.at(m, E, y, t, u, e, d)

def term.val(+a: Fl.Atom, +E: D.Env, +env: Fl.Val, +y: Cd.Val, i: Re.At.is(a, E, env, y), t: R.True(Ks.Val.is_term(y))) -> Sigma<&2, &2, Fl.Val, u => R.P3({Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, u), y), R.True(Fl.Val.is_term(u)))>:
  term.val.of(Fl.Atom.val(env, a), E, y, t, Se.at.val(a, E, env, y, i))

# the new value is the last one
def last.is(+env: Fl.Val, +v: Fl.Val, +m: Nat, -E: D.Env, -y: Cd.Val, l: {Fl.Val.length(env) == m : Nat}, d: R.Is(D.Val.den(E, v), y)) -> Re.At.is(Fl.Atom.loc{m}, E, Fl.Val.snoc(env, v), y):
  Two.last.den(env, v, m, E, y, Equal.sym(Nat, Fl.Val.length(env), m, l), d)

def last.length(+env: Fl.Val, +v: Fl.Val, -m: Nat, l: {Fl.Val.length(env) == m : Nat}) -> {Fl.Val.length(Fl.Val.snoc(env, v)) == 1n+m : Nat}:
  Equal.trans(Nat, Fl.Val.length(Fl.Val.snoc(env, v)), 1n+Fl.Val.length(env), 1n+m, Tk.snoc.length(env, v), Equal.cong(Nat, Nat, z => 1n+z, Fl.Val.length(env), m, l))

# a list of the values y and ys, of a term and of terms
def list.op(+a: Fl.Atom, +b: Fl.Atom, -env: Fl.Val, +u: Fl.Val, +us: Fl.Val, e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, e2: {Fl.Atom.val(env, b) == Some{us} : Maybe<&2, Fl.Val>}) -> {Fl.Op.run(Fl.Op.con{a, b}, env) == Some{Fl.Val.con{u, us}} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, e) :
    {Maybe.bind(&2, Fl.Val, Fl.Val, _, x => Maybe.bind(&2, Fl.Val, Fl.Val, Fl.Atom.val(env, b), y => (x => y => Some{Fl.Val.con{x, y}})(x, y))) == Some{Fl.Val.con{u, us}} : Maybe<&2, Fl.Val>}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, b), Some{us}, e2) :
    {Maybe.bind(&2, Fl.Val, Fl.Val, _, y => Some{Fl.Val.con{u, y}}) == Some{Fl.Val.con{u, us}} : Maybe<&2, Fl.Val>}
  {==}

def tup.op(+q: Bk.Quan, +a: Fl.Atom, +b: Fl.Atom, -env: Fl.Val, +u: Fl.Val, +us: Fl.Val, e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, e2: {Fl.Atom.val(env, b) == Some{us} : Maybe<&2, Fl.Val>}) -> {Fl.Op.run(Fl.Op.tup{q, a, b}, env) == Some{Fl.Val.tup{q, u, us}} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, e) :
    {Maybe.bind(&2, Fl.Val, Fl.Val, _, x => Maybe.bind(&2, Fl.Val, Fl.Val, Fl.Atom.val(env, b), y => (x => y => Some{Fl.Val.tup{q, x, y}})(x, y))) == Some{Fl.Val.tup{q, u, us}} : Maybe<&2, Fl.Val>}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, b), Some{us}, e2) :
    {Maybe.bind(&2, Fl.Val, Fl.Val, _, y => Some{Fl.Val.tup{q, u, y}}) == Some{Fl.Val.tup{q, u, us}} : Maybe<&2, Fl.Val>}
  {==}

def atom.fine(+a: Fl.Atom, -env: Fl.Val, -u: Fl.Val, e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, t: R.True(Fl.Val.is_term(u))) -> {Fl.Atom.is_term(env, a) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, e) :
    {Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{})) == True{} : Bool}
  t

def both.fine(+a: Fl.Atom, +b: Fl.Atom, -env: Fl.Val, h: {Fl.Atom.is_term(env, a) == True{} : Bool}, g: {Fl.Atom.is_term(env, b) == True{} : Bool}) -> {Bool.and(Fl.Atom.is_term(env, a), Fl.Atom.is_term(env, b)) == True{} : Bool}:
  %Equal.sym(Bool, Fl.Val.is_term(Maybe.default(&2, Fl.Val, Fl.Atom.val(env, a), Fl.Val.nil{})), True{}, h) :
    {Bool.and(_, Fl.Atom.is_term(env, b)) == True{} : Bool}
  g
