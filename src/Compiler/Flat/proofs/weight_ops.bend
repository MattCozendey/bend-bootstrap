# flat: what the steps on a list cost
# ===================================
#
# A code often takes lists apart and builds them again before its main step (Nv.Op). Here such
# steps run one by one: a state has the bytes so far, the environment, and whether there are new
# cells.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as Li
import ./bytes.bend as By
import ./weight_spec.bend as Ws
import ../../../Shared/proofs/nums.bend as Nu

def Env() -> Data:
  List<&2, By.Know>

def with(env: Env(), more: Env()) -> Env():
  List.append(&2, By.Know, env, more)

# States
# ------

type St is Data:
  St{x: Nat, env: Env(), l: Bool}

# the head and the tail of a list y: free when the code made it
def St.open(y: By.Know, +r: Nat, +o: Nat, s: St) -> St:
  match y s:
    case By.Know.list{u, v} St{x, env, l}:
      St{x, By.Env.with(env, [u, v]), l}
    case +y0 St{x, env, l}:
      St{Nat.add(x, Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(By.Late(l, r, o), Nat.mul(2n, By.Price(y0, r))))), By.Env.with(env, [By.Know.loc(r), By.Know.loc(r)]), False{}}

def Op.st(op: Nv.Op, +r: Nat, +o: Nat, s: St) -> St:
  match op s:
    case Nv.Op.open{+a} St{x, +env, l}:
      St.open(By.Atom.know(a, env), r, o, St{x, env, l})
    case Nv.Op.con{+a, +b} St{x, +env, l}:
      St{Nat.add(x, Nat.add(Nat.add(6n, Nat.mul(2n, r)), Nat.add(By.Late(l, r, o), Nat.add(By.Atom.price(a, env, r), By.Atom.price(b, env, r))))), By.Env.with(env, [By.Know.list{By.Atom.know(a, env), By.Atom.know(b, env)}]), False{}}
    case Nv.Op.unpair{+a} St{x, +env, l}:
      St{Nat.add(x, Nat.add(Nat.add(Nu.n58(), Nat.mul(6n, r)), Nat.mul(3n, By.Atom.price(a, env, r)))), By.Env.with(env, [By.Know.loc(r), By.Know.load(r), By.Know.load(r)]), False{}}

# the last one of ops comes first
def Ops.st(ops: List<&2, Nv.Op>, +r: Nat, +o: Nat, s: St) -> St:
  match ops:
    case Nil{}:
      s
    case Con{op, rest}:
      Op.st(op, r, o, Ops.st(rest, r, o, s))

# the bytes so far, and those of the code d from here on
def St.cost(s: St, d: Cd.Code, r: Nat, o: Nat, k: Nat) -> Nat:
  match s:
    case St{x, env, l}:
      Nat.add(x, By.Code.cost(d, r, o, env, k, l))

def Op.code(op: Nv.Op, d: Cd.Code) -> Cd.Code:
  match op:
    case Nv.Op.open{a}:
      Cd.Code.open{a, d}
    case Nv.Op.con{a, b}:
      Cd.Code.con{a, b, d}
    case Nv.Op.unpair{a}:
      Cd.Code.unpair{a, d}

def sum.two(+x: Nat, +a: Nat, +b: Nat, +c: Nat) -> {Nat.add(x, Nat.add(a, Nat.add(b, c))) == Nat.add(Nat.add(x, Nat.add(a, b)), c) : Nat}:
  Li.lineq([x, a, b, c], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, {==})

def sum.three(+x: Nat, +a: Nat, +l: Nat, +b: Nat, +c: Nat) -> {Nat.add(x, Nat.add(a, Nat.add(l, Nat.add(b, c)))) == Nat.add(Nat.add(x, Nat.add(a, Nat.add(l, b))), c) : Nat}:
  Li.lineq([x, a, l, b, c], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.v{4n}}, {==})

def sum.four(+x: Nat, +a: Nat, +l: Nat, +b: Nat, +d: Nat, +c: Nat) -> {Nat.add(x, Nat.add(a, Nat.add(l, Nat.add(b, Nat.add(d, c))))) == Nat.add(Nat.add(x, Nat.add(a, Nat.add(l, Nat.add(b, d)))), c) : Nat}:
  Li.lineq([x, a, l, b, d, c], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}, Li.Ex.v{5n}}, {==})

# the bytes of a list that is not known
def open.unknown(+y: Nat, +d: Cd.Code, +r: Nat, +o: Nat, +k: Nat, +x: Nat, +env: Env(), +l: Bool) ->
  {Nat.add(x, Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(By.Late(l, r, o), Nat.add(Nat.mul(2n, y), By.Code.cost(d, r, o, By.Env.with(env, [By.Know.loc(r), By.Know.loc(r)]), k, False{}))))) ==
    Nat.add(Nat.add(x, Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(By.Late(l, r, o), Nat.mul(2n, y)))), By.Code.cost(d, r, o, By.Env.with(env, [By.Know.loc(r), By.Know.loc(r)]), k, False{})) : Nat}:
  sum.three(x, Nat.add(12n, Nat.mul(4n, r)), By.Late(l, r, o), Nat.mul(2n, y), By.Code.cost(d, r, o, By.Env.with(env, [By.Know.loc(r), By.Know.loc(r)]), k, False{}))

def open.cost(y: By.Know, +d: Cd.Code, +r: Nat, +o: Nat, +k: Nat, +x: Nat, +env: Env(), +l: Bool) ->
  {Nat.add(x, By.Open.cost(y, r, o, l, u => v => m => By.Code.cost(d, r, o, By.Env.with(env, [u, v]), k, m))) == St.cost(St.open(y, r, o, St{x, env, l}), d, r, o, k) : Nat}:
  match y:
    case By.Know.at{+b}:
      open.unknown(b, d, r, o, k, x, env, l)
    case By.Know.list{+u, +v}:
      {==}
    case By.Know.lab{}:
      open.unknown(8n, d, r, o, k, x, env, l)
    case By.Know.nil{}:
      open.unknown(8n, d, r, o, k, x, env, l)
    case By.Know.imm{}:
      open.unknown(8n, d, r, o, k, x, env, l)

def op.cost(op: Nv.Op, +d: Cd.Code, +r: Nat, +o: Nat, +k: Nat, s: St) -> {St.cost(s, Op.code(op, d), r, o, k) == St.cost(Op.st(op, r, o, s), d, r, o, k) : Nat}:
  match op s:
    case Nv.Op.open{+a} St{+x, +env, +l}:
      open.cost(By.Atom.know(a, env), d, r, o, k, x, env, l)
    case Nv.Op.con{+a, +b} St{+x, +env, +l}:
      sum.four(x, Nat.add(6n, Nat.mul(2n, r)), By.Late(l, r, o), By.Atom.price(a, env, r), By.Atom.price(b, env, r), By.Code.cost(d, r, o, By.Env.with(env, [By.Know.list{By.Atom.know(a, env), By.Atom.know(b, env)}]), k, False{}))
    case Nv.Op.unpair{+a} St{+x, +env, +l}:
      sum.two(x, Nat.add(Nu.n58(), Nat.mul(6n, r)), Nat.mul(3n, By.Atom.price(a, env, r)), By.Code.cost(d, r, o, By.Env.with(env, [By.Know.loc(r), By.Know.load(r), By.Know.load(r)]), k, False{}))

def code.con(op: Nv.Op, +rest: List<&2, Nv.Op>, +d: Cd.Code) -> {Nv.Ops.code(Con{op, rest}, d) == Nv.Ops.code(rest, Op.code(op, d)) : Cd.Code}:
  match op:
    case Nv.Op.open{_}:
      {==}
    case Nv.Op.con{_, _}:
      {==}
    case Nv.Op.unpair{_}:
      {==}

# FACT: the cost of a code that begins with the steps ops
def ops.cost(ops: List<&2, Nv.Op>, +d: Cd.Code, +r: Nat, +o: Nat, +k: Nat, +s: St) -> {St.cost(s, Nv.Ops.code(ops, d), r, o, k) == St.cost(Ops.st(ops, r, o, s), d, r, o, k) : Nat}:
  match ops:
    case Nil{}:
      {==}
    case Con{+op, +rest}:
      %Equal.sym(Cd.Code, Nv.Ops.code(Con{op, rest}, d), Nv.Ops.code(rest, Op.code(op, d)), code.con(op, rest, d)) : {St.cost(s, _, r, o, k) == St.cost(Op.st(op, r, o, Ops.st(rest, r, o, s)), d, r, o, k) : Nat}
      Equal.trans(Nat, St.cost(s, Nv.Ops.code(rest, Op.code(op, d)), r, o, k), St.cost(Ops.st(rest, r, o, s), Op.code(op, d), r, o, k), St.cost(Op.st(op, r, o, Ops.st(rest, r, o, s)), d, r, o, k),
        ops.cost(rest, Op.code(op, d), r, o, k, s), op.cost(op, d, r, o, k, Ops.st(rest, r, o, s)))

# Values of an environment
# ------------------------

def size(env: Env()) -> Nat:
  List.length(&2, By.Know, env)

def with.with(env: Env(), +xs: Env(), +ys: Env()) -> {with(with(env, xs), ys) == with(env, with(xs, ys)) : Env()}:
  match env:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Env(), Env(), t => Con{x, t}, with(with(rest, xs), ys), with(rest, with(xs, ys)), with.with(rest, xs, ys))

def size.with(env: Env(), +xs: Env()) -> {size(with(env, xs)) == Nat.add(size(env), size(xs)) : Nat}:
  match env:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, size(with(rest, xs)), Nat.add(size(rest), size(xs)), size.with(rest, xs))

def get.old(env: Env(), +more: Env(), i: Nat, h: {Nat.is_lt(i, size(env)) == True{} : Bool}) -> {List.get(&2, By.Know, with(env, more), i) == List.get(&2, By.Know, env, i) : Maybe<&2, By.Know>}:
  match env i:
    case Nil{} 0n:
      K.ff({List.get(&2, By.Know, more, 0n) == None{} : Maybe<&2, By.Know>}, h)
    case Nil{} 1n+(+p):
      K.ff({List.get(&2, By.Know, more, 1n+p) == None{} : Maybe<&2, By.Know>}, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, +rest} 1n+(+p):
      get.old(rest, more, p, h)

# the first new value, and the one after it
def get.here(env: Env(), +u: By.Know, +more: Env()) -> {List.get(&2, By.Know, with(env, Con{u, more}), size(env)) == Some{u} : Maybe<&2, By.Know>}:
  match env:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      get.here(rest, u, more)

def get.next(env: Env(), +u: By.Know, +v: By.Know, +more: Env()) -> {List.get(&2, By.Know, with(env, Con{u, Con{v, more}}), 1n+size(env)) == Some{v} : Maybe<&2, By.Know>}:
  match env:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      get.next(rest, u, v, more)

# FACT: an atom that env has is the same with more values
def know.old(a: Cd.Atom, +env: Env(), +more: Env(), h: {Ws.Atom.is_old(a, size(env)) == True{} : Bool}) -> {By.Atom.know(a, with(env, more)) == By.Atom.know(a, env) : By.Know}:
  match a:
    case Cd.Atom.loc{+i}:
      Equal.cong(Maybe<&2, By.Know>, By.Know, m => By.Know.or(m), List.get(&2, By.Know, with(env, more), i), List.get(&2, By.Know, env, i), get.old(env, more, i, h))
    case Cd.Atom.lab{_}:
      {==}
    case Cd.Atom.rfl{}:
      {==}
    case Cd.Atom.opq{}:
      {==}
    case Cd.Atom.nil{}:
      {==}
    case Cd.Atom.glo{_}:
      {==}
    case Cd.Atom.bad{}:
      {==}

# FACT: the new values
def know.here(+env: Env(), +u: By.Know, +more: Env(), +n: Nat, e: {size(env) == n : Nat}) -> {By.Atom.know(Cd.Atom.loc{n}, with(env, Con{u, more})) == u : By.Know}:
  %e : {By.Atom.know(Cd.Atom.loc{_}, with(env, Con{u, more})) == u : By.Know}
  Equal.cong(Maybe<&2, By.Know>, By.Know, m => By.Know.or(m), List.get(&2, By.Know, with(env, Con{u, more}), size(env)), Some{u}, get.here(env, u, more))

def know.next(+env: Env(), +u: By.Know, +v: By.Know, +more: Env(), +n: Nat, e: {size(env) == n : Nat}) -> {By.Atom.know(Cd.Atom.loc{1n+n}, with(env, Con{u, Con{v, more}})) == v : By.Know}:
  %e : {By.Atom.know(Cd.Atom.loc{1n+_}, with(env, Con{u, Con{v, more}})) == v : By.Know}
  Equal.cong(Maybe<&2, By.Know>, By.Know, m => By.Know.or(m), List.get(&2, By.Know, with(env, Con{u, Con{v, more}}), 1n+size(env)), Some{v}, get.next(env, u, v, more))

# the value j places after env
def get.at(env: Env(), +xs: Env(), +j: Nat) -> {List.get(&2, By.Know, with(env, xs), Nat.add(j, size(env))) == List.get(&2, By.Know, xs, j) : Maybe<&2, By.Know>}:
  match env:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) : {List.get(&2, By.Know, xs, _) == List.get(&2, By.Know, xs, j) : Maybe<&2, By.Know>}
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Nat, Nat.add(j, 1n+size(rest)), 1n+Nat.add(j, size(rest)), K.add.succ(j, size(rest))) : {List.get(&2, By.Know, Con{x, with(rest, xs)}, _) == List.get(&2, By.Know, xs, j) : Maybe<&2, By.Know>}
      get.at(rest, xs, j)

def know.at(+env: Env(), +xs: Env(), +j: Nat, +n: Nat, e: {size(env) == n : Nat}) -> {By.Atom.know(Cd.Atom.loc{Nat.add(j, n)}, with(env, xs)) == By.Know.or(List.get(&2, By.Know, xs, j)) : By.Know}:
  %e : {By.Atom.know(Cd.Atom.loc{Nat.add(j, _)}, with(env, xs)) == By.Know.or(List.get(&2, By.Know, xs, j)) : By.Know}
  Equal.cong(Maybe<&2, By.Know>, By.Know, m => By.Know.or(m), List.get(&2, By.Know, with(env, xs), Nat.add(j, size(env))), List.get(&2, By.Know, xs, j), get.at(env, xs, j))
