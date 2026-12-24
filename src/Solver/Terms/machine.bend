import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Theory/impl.bend as Th
import ./impl.bend as T
import ./live.bend as L

# Machine
# =======
#
# Reduces a term of the solver to a value: its weak head, with each live argument and each
# live field reduced before it is bound, and each dead one kept as it is until something reads
# it. It is one loop with its own stack, so that it needs no stack of the host, and each step
# takes one unit of fuel. A call of a def unfolds only when its arguments walk the whole of
# its case tree, as in the kernel: else the call stays, and compares by its spine.

# Types
# -----

# what a term reduces to
type Val is Data:
  # a head that cannot reduce, on its arguments, the last one first
  Val.Rigid{h: Head, sp: List<&2, Arg>}
  Val.Lam{q: Bk.Quan, f: T.Tm, env: List<&2, Val>}
  Val.Prj{h: T.Tm, env: List<&2, Val>}
  Val.Mat{k: T.Label, h: T.Tm, m: T.Tm, env: List<&2, Val>}
  Val.Efq{}
  Val.Typ{q: Val}
  Val.Min{a: Val, b: Val}
  Val.All{q: Bk.Quan, A: Val, B: T.Tm, env: List<&2, Val>}
  Val.Sig{q: Bk.Quan, A: Val, B: T.Tm, env: List<&2, Val>}
  Val.Tup{q: Bk.Quan, a: Val, b: Val}
  Val.Enu{ks: List<&2, T.Label>}
  Val.Lab{k: T.Label}
  Val.Eql{a: Val, b: Val, T: Val}
  Val.Rfl{}
  # a term that nothing has read yet, with the values of its variables
  Val.Lazy{t: T.Tm, env: List<&2, Val>}
  # the fuel ended
  Val.Stop{}

type Head is Data:
  # a variable that no value stands for: the l-th binder from the outside
  Head.Var{l: Nat}
  Head.Def{d: Nat}
  Head.Out{k: List<&2, Word(8n)>}
  # a value that cannot take its first argument: a λ-match on what is no constructor
  Head.Cut{f: Val}
  # a rewrite whose equation is not {==}
  Head.Rwt{e: Val, P: T.Tm, f: T.Tm, env: List<&2, Val>}

type Arg is Data:
  Arg{q: Bk.Quan, x: Val}

# what the machine goes on with when a value comes back
type Frame is Data:
  # the value is a function: its argument x is next
  Frame.arg{q: Bk.Quan, x: T.Tm, env: List<&2, Val>}
  # the value is a function: it takes x
  Frame.app{q: Bk.Quan, x: Val}
  # the value is an argument: f takes it
  Frame.fun{q: Bk.Quan, f: Val}
  Frame.let{f: T.Tm, env: List<&2, Val>}
  Frame.rwt{P: T.Tm, f: T.Tm, env: List<&2, Val>}
  Frame.min_a{b: T.Tm, env: List<&2, Val>}
  Frame.min_b{a: Val}
  Frame.tup_a{q: Bk.Quan, b: T.Tm, env: List<&2, Val>}
  Frame.tup_b{q: Bk.Quan, a: Val}
  # the value is the next argument of the walk of the def d
  Frame.walk{d: Nat, sp: List<&2, Arg>, tree: T.Tm, env: List<&2, Val>, q: Bk.Quan, args: List<&2, Arg>}

# what the machine does next
type Mode is Data:
  Mode.eval{t: T.Tm, env: List<&2, Val>}
  Mode.ret{v: Val}
  # f takes x
  Mode.call{f: Val, q: Bk.Quan, x: Val}
  # the case tree of the def d, whose whole spine is sp, on the arguments args
  Mode.walk{d: Nat, sp: List<&2, Arg>, tree: T.Tm, env: List<&2, Val>, args: List<&2, Arg>}
  # the frame, and then the mode
  Mode.push{frame: Frame, then: Mode}

# values by the indexes of defs: the index 0 is at the root, and the index i + 1 is in the
# part of the number i mod 4, at the index i / 4
type Table<-V: Data> is Data:
  Table.none{}
  Table.node{v: Maybe<&2, V>, a: Table<V>, b: Table<V>, c: Table<V>, d: Table<V>}

# what a run gives: the value, and the log of the defs that it read
type Ran is Data:
  Ran{v: Val, log: List<&2, Nat>}

# The table
# ---------

# where the index i is from a node: 0 for the node itself, else 1 + the number of its part
def Table.code(i: Nat) -> Nat:
  match i:
    case 0n:
      0n
    case 1n+j:
      1n+Nat.mod(j, 4n)

# the index of i in its part
def Table.rest(i: Nat) -> Nat:
  match i:
    case 0n:
      0n
    case 1n+j:
      Nat.div(j, 4n)

# the value at the place that the code c and the index r in the part say
def Table.at(-V: Data, t: Table<V>, c: Nat, +r: Nat) -> Maybe<&2, V>:
  match t c:
    case Table.none{} _:
      None{}
    case Table.node{v, _, _, _, _} 0n:
      v
    case Table.node{_, a, _, _, _} 1n:
      Table.at(V, a, Table.code(r), Table.rest(r))
    case Table.node{_, _, b, _, _} 2n:
      Table.at(V, b, Table.code(r), Table.rest(r))
    case Table.node{_, _, _, x, _} 3n:
      Table.at(V, x, Table.code(r), Table.rest(r))
    case Table.node{_, _, _, _, y} _:
      Table.at(V, y, Table.code(r), Table.rest(r))

def Table.get(-V: Data, t: Table<V>, i: Nat) -> Maybe<&2, V>:
  +j = i
  Table.at(V, t, Table.code(j), Table.rest(j))

# the table with the value v at the place that the code c and the index r in the part say. n:
# at most how many steps down
def Table.put(-V: Data, n: Nat, t: Table<V>, c: Nat, +r: Nat, v: Maybe<&2, V>) -> Table<V>:
  match n t c:
    case 0n u _:
      u
    case 1n+_ Table.none{} 0n:
      Table.node{v, Table.none{}, Table.none{}, Table.none{}, Table.none{}}
    case 1n+m Table.none{} 1n:
      Table.node{None{}, Table.put(V, m, Table.none{}, Table.code(r), Table.rest(r), v), Table.none{}, Table.none{}, Table.none{}}
    case 1n+m Table.none{} 2n:
      Table.node{None{}, Table.none{}, Table.put(V, m, Table.none{}, Table.code(r), Table.rest(r), v), Table.none{}, Table.none{}}
    case 1n+m Table.none{} 3n:
      Table.node{None{}, Table.none{}, Table.none{}, Table.put(V, m, Table.none{}, Table.code(r), Table.rest(r), v), Table.none{}}
    case 1n+m Table.none{} _:
      Table.node{None{}, Table.none{}, Table.none{}, Table.none{}, Table.put(V, m, Table.none{}, Table.code(r), Table.rest(r), v)}
    case 1n+_ Table.node{_, a, b, x, y} 0n:
      Table.node{v, a, b, x, y}
    case 1n+m Table.node{w, a, b, x, y} 1n:
      Table.node{w, Table.put(V, m, a, Table.code(r), Table.rest(r), v), b, x, y}
    case 1n+m Table.node{w, a, b, x, y} 2n:
      Table.node{w, a, Table.put(V, m, b, Table.code(r), Table.rest(r), v), x, y}
    case 1n+m Table.node{w, a, b, x, y} 3n:
      Table.node{w, a, b, Table.put(V, m, x, Table.code(r), Table.rest(r), v), y}
    case 1n+m Table.node{w, a, b, x, y} _:
      Table.node{w, a, b, x, Table.put(V, m, y, Table.code(r), Table.rest(r), v)}

# the table with the value v at the index i. A put with 1 + i steps reaches each index i
def Table.set(-V: Data, i: Nat, t: Table<V>, v: Maybe<&2, V>) -> Table<V>:
  +j = i
  Table.put(V, 1n+j, t, Table.code(j), Table.rest(j), v)

# the body of a def that unfolds: an opaque def has none
def Df.body(o: Bool, v: T.Tm) -> Maybe<&2, T.Tm>:
  match o:
    case True{}:
      None{}
    case False{}:
      Some{v}

def Table.go(dfs: List<&2, T.Df>, +i: Nat, t: Table<T.Tm>) -> Table<T.Tm>:
  match dfs:
    case Nil{}:
      t
    case Con{T.Df{_, _, v, o}, rest}:
      Table.go(rest, 1n+i, Table.set(T.Tm, i, t, Df.body(o, v)))

def Table.of(dfs: List<&2, T.Df>) -> Table<T.Tm>:
  Table.go(dfs, 0n, Table.none{})

# Values
# ------

# the value of the variable i
def Env.at(env: List<&2, Val>, i: Nat) -> Val:
  match env i:
    case Nil{} _:
      Val.Stop{}
    case Con{v, _} 0n:
      v
    case Con{_, rest} 1n+j:
      Env.at(rest, j)

# the value is the label of q
def Val.is_quan(v: Val, q: Bk.Quan) -> Bool:
  match v:
    case Val.Lab{k}:
      T.Label.is_eq(k, T.Label.quan(q))
    case _:
      False{}

def Val.qmin.pick(a2: Bool, b2: Bool, a0: Bool, b0: Bool, both1: Bool, a: Val, b: Val) -> Val:
  match a2 b2 a0 b0 both1:
    case True{} _ _ _ _:
      b
    case False{} True{} _ _ _:
      a
    case False{} False{} True{} _ _:
      Val.Lab{T.Label.quan(Bk.Quan.Q0{})}
    case False{} False{} False{} True{} _:
      Val.Lab{T.Label.quan(Bk.Quan.Q0{})}
    case False{} False{} False{} False{} True{}:
      Val.Lab{T.Label.quan(Bk.Quan.Q1{})}
    case False{} False{} False{} False{} False{}:
      Val.Min{a, b}

# the meet of two quantities, as far as they are known
def Val.qmin(+a: Val, +b: Val) -> Val:
  Val.qmin.pick(
    Val.is_quan(a, Bk.Quan.Q2{}),
    Val.is_quan(b, Bk.Quan.Q2{}),
    Val.is_quan(a, Bk.Quan.Q0{}),
    Val.is_quan(b, Bk.Quan.Q0{}),
    Val.is_quan(a, Bk.Quan.Q1{}) && Val.is_quan(b, Bk.Quan.Q1{}),
    a,
    b
  )

# the arguments of a spine, the first one first, in front of acc
def Args.of(sp: List<&2, Arg>, acc: List<&2, Arg>) -> List<&2, Arg>:
  match sp:
    case Nil{}:
      acc
    case Con{a, rest}:
      Args.of(rest, Con{a, acc})

# The log
# -------

# a read of the type of the def d, in the log: an even number
def Log.type(d: Nat) -> Nat:
  Nat.mul(2n, d)

# a read of the body of the def d, in the log: an odd number
def Log.body(d: Nat) -> Nat:
  1n+Nat.mul(2n, d)

def Log.put.if(same: Bool, r: Nat, log: List<&2, Nat>) -> List<&2, Nat>:
  match same:
    case True{}:
      log
    case False{}:
      Con{r, log}

# the log with the read r in front, when r is not in front already
def Log.put(log: List<&2, Nat>, +r: Nat) -> List<&2, Nat>:
  match log:
    case Nil{}:
      Con{r, Nil{}}
    case Con{+s, rest}:
      Log.put.if(Nat.is_eq(s, r), r, Con{s, rest})

# Steps
# -----

# the def d on the spine sp: the walk of its body, or the call as it is when d does not unfold
def Mode.of_def(body: Maybe<&2, T.Tm>, d: Nat, +sp: List<&2, Arg>) -> Mode:
  match body:
    case Some{v}:
      Mode.walk{d, sp, v, Nil{}, Args.of(sp, Nil{})}
    case None{}:
      Mode.ret{Val.Rigid{Head.Def{d}, sp}}

# the mode, after a frame for each argument: the value of the mode takes the first argument
# first
def Mode.on(args: List<&2, Arg>, mode: Mode) -> Mode:
  match args:
    case Nil{}:
      mode
    case Con{Arg{q, x}, rest}:
      Mode.on(rest, Mode.push{Frame.app{q, x}, mode})

# a let or an argument at the quantity q: a live one is reduced first
def Mode.bind(live: Bool, v: T.Tm, env: List<&2, Val>, frame: Frame, dead: Mode) -> Mode:
  match live:
    case True{}:
      Mode.push{frame, Mode.eval{v, env}}
    case False{}:
      dead

# a λ-match on a label
def Mode.mat(same: Bool, +q: Bk.Quan, j: T.Label, h: T.Tm, m: T.Tm, env: List<&2, Val>) -> Mode:
  match same:
    case True{}:
      Mode.eval{h, env}
    case False{}:
      Mode.push{Frame.app{q, Val.Lab{j}}, Mode.eval{m, env}}

# the walk of a λ-match of the tree on a label
def Mode.walk_mat(
  same: Bool,
  d: Nat,
  sp: List<&2, Arg>,
  q: Bk.Quan,
  j: T.Label,
  h: T.Tm,
  m: T.Tm,
  env: List<&2, Val>,
  args: List<&2, Arg>
) -> Mode:
  match same:
    case True{}:
      Mode.walk{d, sp, h, env, args}
    case False{}:
      Mode.walk{d, sp, m, env, Con{Arg{q, Val.Lab{j}}, args}}

# a spine on a variable of the tree: a node of the tree, or a leaf
def Mode.walk_app(
  node: Bool,
  d: Nat,
  sp: List<&2, Arg>,
  q: Bk.Quan,
  f: T.Tm,
  v: Nat,
  +env: List<&2, Val>,
  args: List<&2, Arg>
) -> Mode:
  match node:
    case True{}:
      Mode.walk{d, sp, f, env, Con{Arg{q, Env.at(env, v)}, args}}
    case False{}:
      Mode.on(args, Mode.eval{T.Tm.App{q, f, T.Tm.Var{v}}, env})

# The machine
# -----------

# the value that the mode gives, with the frames k, in at most n steps, and the log with each
# def whose body the run read
def Machine.run(n: Nat, +tb: Table<T.Tm>, mode: Mode, k: List<&2, Frame>, log: List<&2, Nat>) -> Ran:
  match n mode k:
    case 0n _ _:
      Ran{Val.Stop{}, log}
    case 1n+p Mode.push{frame, then} k:
      Machine.run(p, tb, then, Con{frame, k}, log)
    case 1n+p Mode.eval{T.Tm.Var{i}, env} k:
      Machine.run(p, tb, Mode.ret{Env.at(env, i)}, k, log)
    case 1n+p Mode.eval{T.Tm.Ref{+d}, _} k:
      Machine.run(p, tb, Mode.of_def(Table.get(T.Tm, tb, d), d, Nil{}), k, Log.put(log, Log.body(d)))
    case 1n+p Mode.eval{T.Tm.Out{j}, _} k:
      Machine.run(p, tb, Mode.ret{Val.Rigid{Head.Out{j}, Nil{}}}, k, log)
    case 1n+p Mode.eval{T.Tm.Ann{x, _}, env} k:
      Machine.run(p, tb, Mode.eval{x, env}, k, log)
    case 1n+p Mode.eval{T.Tm.Let{q, +v, +f}, +env} k:
      Machine.run(
        p,
        tb,
        Mode.bind(Ev.Quan.live(q), v, env, Frame.let{f, env}, Mode.eval{f, Con{Val.Lazy{v, env}, env}}),
        k,
        log
      )
    case 1n+p Mode.eval{T.Tm.Typ{q}, env} k:
      Machine.run(p, tb, Mode.ret{Val.Typ{Val.Lazy{q, env}}}, k, log)
    case 1n+p Mode.eval{T.Tm.Min{a, b}, +env} k:
      Machine.run(p, tb, Mode.eval{a, env}, Con{Frame.min_a{b, env}, k}, log)
    case 1n+p Mode.eval{T.Tm.All{q, A, B}, +env} k:
      Machine.run(p, tb, Mode.ret{Val.All{q, Val.Lazy{A, env}, B, env}}, k, log)
    case 1n+p Mode.eval{T.Tm.Lam{q, f}, env} k:
      Machine.run(p, tb, Mode.ret{Val.Lam{q, f, env}}, k, log)
    case 1n+p Mode.eval{T.Tm.App{q, f, x}, +env} k:
      Machine.run(p, tb, Mode.eval{f, env}, Con{Frame.arg{q, x, env}, k}, log)
    case 1n+p Mode.eval{T.Tm.Sig{q, A, B}, +env} k:
      Machine.run(p, tb, Mode.ret{Val.Sig{q, Val.Lazy{A, env}, B, env}}, k, log)
    case 1n+p Mode.eval{T.Tm.Tup{+q, +a, +b}, +env} k:
      Machine.run(
        p,
        tb,
        Mode.bind(
          Ev.Quan.live(q),
          a,
          env,
          Frame.tup_a{q, b, env},
          Mode.push{Frame.tup_b{q, Val.Lazy{a, env}}, Mode.eval{b, env}}
        ),
        k,
        log
      )
    case 1n+p Mode.eval{T.Tm.Prj{h}, env} k:
      Machine.run(p, tb, Mode.ret{Val.Prj{h, env}}, k, log)
    case 1n+p Mode.eval{T.Tm.Enu{ks}, _} k:
      Machine.run(p, tb, Mode.ret{Val.Enu{ks}}, k, log)
    case 1n+p Mode.eval{T.Tm.Lab{j}, _} k:
      Machine.run(p, tb, Mode.ret{Val.Lab{j}}, k, log)
    case 1n+p Mode.eval{T.Tm.Mat{j, h, m}, env} k:
      Machine.run(p, tb, Mode.ret{Val.Mat{j, h, m, env}}, k, log)
    case 1n+p Mode.eval{T.Tm.Efq{}, _} k:
      Machine.run(p, tb, Mode.ret{Val.Efq{}}, k, log)
    case 1n+p Mode.eval{T.Tm.Eql{a, b, A}, +env} k:
      Machine.run(p, tb, Mode.ret{Val.Eql{Val.Lazy{a, env}, Val.Lazy{b, env}, Val.Lazy{A, env}}}, k, log)
    case 1n+p Mode.eval{T.Tm.Rfl{}, _} k:
      Machine.run(p, tb, Mode.ret{Val.Rfl{}}, k, log)
    case 1n+p Mode.eval{T.Tm.Rwt{e, P, f}, +env} k:
      Machine.run(p, tb, Mode.eval{e, env}, Con{Frame.rwt{P, f, env}, k}, log)
    # a value comes back
    case 1n+_ Mode.ret{Val.Stop{}} _:
      Ran{Val.Stop{}, log}
    case 1n+p Mode.ret{Val.Lazy{t, env}} k:
      Machine.run(p, tb, Mode.eval{t, env}, k, log)
    case 1n+_ Mode.ret{v} Nil{}:
      Ran{v, log}
    case 1n+p Mode.ret{+v} Con{Frame.arg{+q, +x, +env}, k}:
      Machine.run(
        p,
        tb,
        Mode.bind(Ev.Quan.live(q), x, env, Frame.fun{q, v}, Mode.call{v, q, Val.Lazy{x, env}}),
        k,
        log
      )
    case 1n+p Mode.ret{v} Con{Frame.app{q, x}, k}:
      Machine.run(p, tb, Mode.call{v, q, x}, k, log)
    case 1n+p Mode.ret{v} Con{Frame.fun{q, f}, k}:
      Machine.run(p, tb, Mode.call{f, q, v}, k, log)
    case 1n+p Mode.ret{v} Con{Frame.let{f, env}, k}:
      Machine.run(p, tb, Mode.eval{f, Con{v, env}}, k, log)
    case 1n+p Mode.ret{Val.Rfl{}} Con{Frame.rwt{_, f, env}, k}:
      Machine.run(p, tb, Mode.eval{f, env}, k, log)
    case 1n+p Mode.ret{v} Con{Frame.rwt{P, f, env}, k}:
      Machine.run(p, tb, Mode.ret{Val.Rigid{Head.Rwt{v, P, f, env}, Nil{}}}, k, log)
    case 1n+p Mode.ret{v} Con{Frame.min_a{b, env}, k}:
      Machine.run(p, tb, Mode.eval{b, env}, Con{Frame.min_b{v}, k}, log)
    case 1n+p Mode.ret{v} Con{Frame.min_b{a}, k}:
      Machine.run(p, tb, Mode.ret{Val.qmin(a, v)}, k, log)
    case 1n+p Mode.ret{v} Con{Frame.tup_a{q, b, env}, k}:
      Machine.run(p, tb, Mode.eval{b, env}, Con{Frame.tup_b{q, v}, k}, log)
    case 1n+p Mode.ret{v} Con{Frame.tup_b{q, a}, k}:
      Machine.run(p, tb, Mode.ret{Val.Tup{q, a, v}}, k, log)
    case 1n+p Mode.ret{v} Con{Frame.walk{d, sp, tree, env, q, args}, k}:
      Machine.run(p, tb, Mode.walk{d, sp, tree, env, Con{Arg{q, v}, args}}, k, log)
    # a function takes an argument
    case 1n+_ Mode.call{Val.Stop{}, _, _} _:
      Ran{Val.Stop{}, log}
    case 1n+p Mode.call{Val.Lazy{t, env}, q, x} k:
      Machine.run(p, tb, Mode.eval{t, env}, Con{Frame.app{q, x}, k}, log)
    case 1n+p Mode.call{Val.Lam{_, f, env}, _, x} k:
      Machine.run(p, tb, Mode.eval{f, Con{x, env}}, k, log)
    case 1n+p Mode.call{Val.Prj{h, env}, q, Val.Lazy{t, e}} k:
      Machine.run(p, tb, Mode.eval{t, e}, Con{Frame.fun{q, Val.Prj{h, env}}, k}, log)
    case 1n+p Mode.call{Val.Prj{h, env}, +q, Val.Tup{r, a, b}} k:
      Machine.run(p, tb, Mode.eval{h, env}, Con{Frame.app{Ev.Quan.fld(r, q), a}, Con{Frame.app{q, b}, k}}, log)
    case 1n+p Mode.call{Val.Mat{j, h, m, env}, q, Val.Lazy{t, e}} k:
      Machine.run(p, tb, Mode.eval{t, e}, Con{Frame.fun{q, Val.Mat{j, h, m, env}}, k}, log)
    case 1n+p Mode.call{Val.Mat{+j, h, m, env}, q, Val.Lab{+i}} k:
      Machine.run(p, tb, Mode.mat(T.Label.is_eq(i, j), q, i, h, m, env), k, log)
    case 1n+p Mode.call{Val.Rigid{Head.Def{+d}, sp}, q, x} k:
      Machine.run(p, tb, Mode.of_def(Table.get(T.Tm, tb, d), d, Con{Arg{q, x}, sp}), k, Log.put(log, Log.body(d)))
    case 1n+p Mode.call{Val.Rigid{h, sp}, q, x} k:
      Machine.run(p, tb, Mode.ret{Val.Rigid{h, Con{Arg{q, x}, sp}}}, k, log)
    case 1n+p Mode.call{f, q, x} k:
      Machine.run(p, tb, Mode.ret{Val.Rigid{Head.Cut{f}, Con{Arg{q, x}, Nil{}}}}, k, log)
    # the case tree of a def
    case 1n+p Mode.walk{d, sp, T.Tm.Lam{_, f}, env, Con{Arg{_, x}, args}} k:
      Machine.run(p, tb, Mode.walk{d, sp, f, Con{x, env}, args}, k, log)
    case 1n+p Mode.walk{d, sp, T.Tm.Prj{h}, env, Con{Arg{q, Val.Lazy{t, e}}, args}} k:
      Machine.run(p, tb, Mode.eval{t, e}, Con{Frame.walk{d, sp, T.Tm.Prj{h}, env, q, args}, k}, log)
    case 1n+p Mode.walk{d, sp, T.Tm.Prj{h}, env, Con{Arg{+q, Val.Tup{r, a, b}}, args}} k:
      Machine.run(p, tb, Mode.walk{d, sp, h, env, Con{Arg{Ev.Quan.fld(r, q), a}, Con{Arg{q, b}, args}}}, k, log)
    case 1n+p Mode.walk{d, sp, T.Tm.Mat{j, h, m}, env, Con{Arg{q, Val.Lazy{t, e}}, args}} k:
      Machine.run(p, tb, Mode.eval{t, e}, Con{Frame.walk{d, sp, T.Tm.Mat{j, h, m}, env, q, args}, k}, log)
    case 1n+p Mode.walk{d, sp, T.Tm.Mat{+j, h, m}, env, Con{Arg{q, Val.Lab{+i}}, args}} k:
      Machine.run(p, tb, Mode.walk_mat(T.Label.is_eq(i, j), d, sp, q, i, h, m, env, args), k, log)
    case 1n+p Mode.walk{d, sp, T.Tm.App{q, +f, T.Tm.Var{v}}, env, args} k:
      Machine.run(p, tb, Mode.walk_app(L.Term.takes(L.Term.head(f)), d, sp, q, f, v, env, args), k, log)
    # a node of the tree that cannot take its argument, or has none: the call stays
    case 1n+p Mode.walk{d, sp, T.Tm.Lam{_, _}, _, _} k:
      Machine.run(p, tb, Mode.ret{Val.Rigid{Head.Def{d}, sp}}, k, log)
    case 1n+p Mode.walk{d, sp, T.Tm.Prj{_}, _, _} k:
      Machine.run(p, tb, Mode.ret{Val.Rigid{Head.Def{d}, sp}}, k, log)
    case 1n+p Mode.walk{d, sp, T.Tm.Mat{_, _, _}, _, _} k:
      Machine.run(p, tb, Mode.ret{Val.Rigid{Head.Def{d}, sp}}, k, log)
    case 1n+p Mode.walk{d, sp, T.Tm.Efq{}, _, _} k:
      Machine.run(p, tb, Mode.ret{Val.Rigid{Head.Def{d}, sp}}, k, log)
    # a leaf of the tree, on the arguments that are left
    case 1n+p Mode.walk{_, _, leaf, env, args} k:
      Machine.run(p, tb, Mode.on(args, Mode.eval{leaf, env}), k, log)

# the weak head of a value, in at most n steps
def Val.force(n: Nat, tb: Table<T.Tm>, v: Val, log: List<&2, Nat>) -> Ran:
  Machine.run(n, tb, Mode.ret{v}, Nil{}, log)

def Ran.val(r: Ran) -> Val:
  match r:
    case Ran{v, _}:
      v

def Ran.log(r: Ran) -> List<&2, Nat>:
  match r:
    case Ran{_, log}:
      log
