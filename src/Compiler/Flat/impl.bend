import Base
import ../../Shared/shared.bend as Sd
import ../Names/impl.bend as Nm
import ../Code/impl.bend as Cd
import ../Native/impl.bend as Nt
import ../Flow/impl.bend as Fl
import ../Face/impl.bend as Fc

# Flat code
# =========
#
# The blocks (Flow) that do what a naive code (Code) does, step by step: a
# block for each code that a frame, a function or a thunk holds. The levels of
# the naive environment become atoms here, so a list that a code only moves to
# its next environment costs nothing, and a block captures no constant.
#
# A def that is a function has three sets of functions (Nt.Side), and a program has
# those that it needs. The other sets of the program know this of them:
#
#   Nt.Fn.call(k)       takes the arguments that Fc.Info says
#   Nt.Fn.value(k, i)   is what k is once it has the first i of these arguments,
#                       which it captured, for each i below their number
#   Nt.Fn.tree(k)       takes the list of any number of arguments, each after its
#                       label. This set is always plain
#
# Any other def has the first set only, with no arguments.

# Types
# -----

# a code, the blocks made so far, the last one first, and the next number
type Flat is Data:
  Flat{c: Fl.Code, bs: List<&2, Fl.Block>, u: Nat}

# what the code of a block knows of its level i: it is the list of the value a and the
# list b
type Known is Data:
  Known{i: Nat, a: Fl.Atom, b: Fl.Atom}

# the head and the tail of a list
type Ends is Data:
  Ends{a: Fl.Atom, b: Fl.Atom}

# where a code is: h names its blocks; ns: what is known of the defs
type Place is Data:
  Place{h: Nt.Home, ns: Nm.Trie<Fc.Info>}

# what a block captures: the atoms, and what the levels of its naive
# environment are
type Caps is Data:
  Caps{as: List<&2, Fl.Atom>, env: List<&2, Fl.Atom>}

# the function k
def Val.glo(k: List<&2, Word(8n)>) -> Fl.Val:
  Fl.Val.fun{Nt.Fn.value(k, 0n), Fl.Val.nil{}}

# Environments
# ------------

def Env.at(env: List<&2, Fl.Atom>, i: Nat) -> Fl.Atom:
  match env i:
    case Nil{} _:
      Fl.Atom.imm{Fl.Val.nil{}}
    case Con{a, _} 0n:
      a
    case Con{_, rest} 1n+p:
      Env.at(rest, p)

def Env.append(env: List<&2, Fl.Atom>, as: List<&2, Fl.Atom>) -> List<&2, Fl.Atom>:
  match env:
    case Nil{}:
      as
    case Con{a, rest}:
      Con{a, Env.append(rest, as)}

# n levels from i on
def Env.levels(n: Nat, +i: Nat) -> List<&2, Fl.Atom>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Fl.Atom.loc{i}, Env.levels(p, 1n+i)}

def Atom.flat(env: List<&2, Fl.Atom>, a: Cd.Atom) -> Fl.Atom:
  match a:
    case Cd.Atom.loc{i}:
      Env.at(env, i)
    case Cd.Atom.lab{k}:
      Fl.Atom.imm{Fl.Val.lab{k}}
    case Cd.Atom.rfl{}:
      Fl.Atom.imm{Fl.Val.rfl{}}
    case Cd.Atom.opq{}:
      Fl.Atom.imm{Fl.Val.opq{}}
    case Cd.Atom.nil{}:
      Fl.Atom.imm{Fl.Val.nil{}}
    case Cd.Atom.glo{k}:
      Fl.Atom.imm{Val.glo(k)}
    case Cd.Atom.bad{}:
      Fl.Atom.imm{Fl.Val.exp{Fl.Rt.stuck(), Fl.Val.nil{}}}

def Atoms.flat(+env: List<&2, Fl.Atom>, as: List<&2, Cd.Atom>) -> List<&2, Fl.Atom>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{Atom.flat(env, a), Atoms.flat(env, rest)}

def Known.find.if(hit: Bool, a: Fl.Atom, b: Fl.Atom, rest: Unit -> Maybe<&2, Ends>) -> Maybe<&2, Ends>:
  match hit:
    case True{}:
      Some{Ends{a, b}}
    case False{}:
      rest(Unit{})

def Known.find(ks: List<&2, Known>, +i: Nat) -> Maybe<&2, Ends>:
  match ks:
    case Nil{}:
      None{}
    case Con{Known{j, a, b}, rest}:
      Known.find.if(Nat.is_eq(j, i), a, b, u => Known.find(rest, i))

# the head and the tail of the list a, when they are known
def Known.at(ks: List<&2, Known>, a: Fl.Atom) -> Maybe<&2, Ends>:
  match a:
    case Fl.Atom.loc{i}:
      Known.find(ks, i)
    case Fl.Atom.imm{_}:
      None{}

# Blocks
# ------

def Caps.con(a: Fl.Atom, l: Fl.Atom, r: Caps) -> Caps:
  match r:
    case Caps{as, env}:
      Caps{Con{a, as}, Con{l, env}}

def Caps.known(a: Fl.Atom, r: Caps) -> Caps:
  match r:
    case Caps{as, env}:
      Caps{as, Con{a, env}}

# the block finds what it captures in its values from i on; last: the end of
# its naive environment
def Caps.of(as: List<&2, Fl.Atom>, +i: Nat, last: List<&2, Fl.Atom>) -> Caps:
  match as:
    case Nil{}:
      Caps{Nil{}, last}
    case Con{Fl.Atom.imm{v}, rest}:
      Caps.known(Fl.Atom.imm{v}, Caps.of(rest, i, last))
    case Con{Fl.Atom.loc{j}, rest}:
      Caps.con(Fl.Atom.loc{j}, Fl.Atom.loc{i}, Caps.of(rest, 1n+i, last))

def Flat.with(r: Flat, f: Fl.Code -> Fl.Code) -> Flat:
  match r:
    case Flat{c, bs, u}:
      Flat{f(c), bs, u}

# the instruction that f puts in front of d only binds values: none when d is stuck
def Flat.op.of(d: Fl.Code, f: Fl.Code -> Fl.Code) -> Fl.Code:
  match d:
    case Fl.Code.stuck{}:
      Fl.Code.stuck{}
    case d0:
      f(d0)

def Flat.op(r: Flat, f: Fl.Code -> Fl.Code) -> Flat:
  match r:
    case Flat{c, bs, u}:
      Flat{Flat.op.of(c, f), bs, u}

def Flat.or.of(r: Flat, c: Fl.Code, f: Fl.Code -> Fl.Code -> Fl.Code) -> Flat:
  match r:
    case Flat{d, bs, u}:
      Flat{f(c, d), bs, u}

# the code r or the one that next gives, with the blocks of both
def Flat.or(r: Flat, next: List<&2, Fl.Block> -> Nat -> Flat, f: Fl.Code -> Fl.Code -> Fl.Code) -> Flat:
  match r:
    case Flat{c, bs, u}:
      Flat.or.of(next(bs, u), c, f)

# r is the code of a block that gets n values in the way w; next gets its name
def Place.fn(p: Place, u: Nat) -> Nt.Fn:
  match p:
    case Place{h, _}:
      Nt.Home.fn(h, u)

def Flat.block(r: Flat, o: Place, w: Fl.Way, n: Nat, next: Nt.Fn -> List<&2, Fl.Block> -> Nat -> Flat) -> Flat:
  match r:
    case Flat{c, bs, +u}:
      +f = Place.fn(o, u)
      next(f, Con{Fl.Block{f, w, n, c}, bs}, 1n+u)

def Flat.push(r: Caps, o: Place, body: List<&2, Fl.Atom> -> Nat -> Flat, rest: List<&2, Fl.Block> -> Nat -> Flat) -> Flat:
  match r:
    case Caps{+as, env}:
      +n = Nat.add(1n, List.length(&2, Fl.Atom, as))
      Flat.block(body(env, n), o, Fl.Way.frame{}, n, f => bs => u => Flat.with(rest(bs, u), c => Fl.Code.push{f, as, c}))

# go on with the value of a function or a thunk: the atom w when it captures
# nothing, and else the next level n, which the operation o binds
def Flat.hold(as: List<&2, Fl.Atom>, w: Fl.Val, o: Fl.Op, +n: Nat, rest: Fl.Atom -> Nat -> Flat) -> Flat:
  match as:
    case Nil{}:
      rest(Fl.Atom.imm{w}, n)
    case Con{_, _}:
      Flat.op(rest(Fl.Atom.loc{n}, 1n+n), c => Fl.Code.op{o, c})

def Flat.clo(r: Caps, o: Place, +d: Bool, +n: Nat, body: List<&2, Fl.Atom> -> Nat -> Flat, rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Flat) -> Flat:
  match r:
    case Caps{+as, env}:
      +m = Nat.add(1n, List.length(&2, Fl.Atom, as))
      Flat.block(body(env, m), o, Fl.Way.fun{d}, m, +f => bs => u => Flat.hold(as, Fl.Val.fun{f, Fl.Val.nil{}}, Fl.Op.fun{f, as}, n, rest(bs, u)))

def Flat.exp(r: Caps, o: Place, +n: Nat, body: List<&2, Fl.Atom> -> Nat -> Flat, rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Flat) -> Flat:
  match r:
    case Caps{+as, env}:
      +m = List.length(&2, Fl.Atom, as)
      Flat.block(body(env, m), o, Fl.Way.exp{}, m, +f => bs => u => Flat.hold(as, Fl.Val.exp{f, Fl.Val.nil{}}, Fl.Op.exp{f, as}, n, rest(bs, u)))

# go on with the head and the tail of the list a, of which k is known
def Flat.open(k: Maybe<&2, Ends>, a: Fl.Atom, +n: Nat, body: List<&2, Fl.Atom> -> Nat -> Flat) -> Flat:
  match k:
    case Some{Ends{x, y}}:
      body([x, y], n)
    case None{}:
      Flat.op(body(Env.levels(2n, n), 2n+n), d => Fl.Code.open{a, d})

# whether a is the label k, when a is a constant
def Atom.is_lab(a: Fl.Atom, k: List<&2, Word(8n)>) -> Maybe<&2, Bool>:
  match a:
    case Fl.Atom.imm{Fl.Val.lab{j}}:
      Some{Sd.Name.is_eq(j, k)}
    case _:
      None{}

# the code h or m when a match is known (k), else both of them
def Flat.mat(k: Maybe<&2, Bool>, h: Unit -> Flat, m: Unit -> Flat, both: Unit -> Flat) -> Flat:
  match k:
    case Some{True{}}:
      h(Unit{})
    case Some{False{}}:
      m(Unit{})
    case None{}:
      both(Unit{})

# Calls
# -----

def Atoms.fit.con(ok: Bool, x: Fl.Atom, r: Maybe<&2, List<&2, Fl.Atom>>) -> Maybe<&2, List<&2, Fl.Atom>>:
  match ok r:
    case True{} Some{xs}:
      Some{Con{x, xs}}
    case _ _:
      None{}

# the values in as, a label and a value for each argument, when these arguments are
# those that the def takes at once (ds)
def Atoms.fit(ds: List<&2, Bool>, as: List<&2, Fl.Atom>) -> Maybe<&2, List<&2, Fl.Atom>>:
  match ds as:
    case Nil{} Nil{}:
      Some{Nil{}}
    case Con{d, rest} Con{Fl.Atom.imm{Fl.Val.lab{q}}, Con{x, as2}}:
      Atoms.fit.con(Sd.Name.is_eq(q, Cd.Name.quan(d)), x, Atoms.fit(rest, as2))
    case _ _:
      None{}

# go on with the list of the values as; n: the next level
def Atoms.list(as: List<&2, Fl.Atom>, +n: Nat, go: Fl.Atom -> Nat -> Fl.Code) -> Fl.Code:
  match as:
    case Nil{}:
      go(Fl.Atom.imm{Fl.Val.nil{}}, n)
    case Con{a, rest}:
      Atoms.list(rest, n, p => +m => Fl.Code.op{Fl.Op.con{a, p}, go(Fl.Atom.loc{m}, 1n+m)})

# call the def k with the arguments as; n: the next level
def Call.code(xs: Maybe<&2, List<&2, Fl.Atom>>, k: List<&2, Word(8n)>, as: List<&2, Fl.Atom>, n: Nat) -> Fl.Code:
  match xs:
    case Some{xs0}:
      Fl.Code.jump{Nt.Fn.call(k), xs0}
    case None{}:
      Atoms.list(as, n, p => m => Fl.Code.jump{Nt.Fn.tree(k), [p]})

def Place.args(p: Place, k: List<&2, Word(8n)>) -> List<&2, Bool>:
  match p:
    case Place{_, ns}:
      Fc.Info.args(Nm.Trie.get(Fc.Info, k, ns))

# the function that the def k is with the list of its first arguments, which it
# captured; d: the next one is dead
def Fn.pap(k: List<&2, Word(8n)>, d: Bool) -> Nt.Fn:
  match d:
    case False{}:
      Nt.Fn.def{Nt.Side.tree{}, k, 1n}
    case True{}:
      Nt.Fn.def{Nt.Side.tree{}, k, 2n}

# Constants
# ---------

# go on with the value x, or with the pair that rest makes
def Lit.or(x: Maybe<&2, Fl.Val>, +n: Nat, go: Fl.Atom -> Nat -> Fl.Code, rest: (Fl.Atom -> Nat -> Fl.Code) -> Fl.Code) -> Fl.Code:
  match x:
    case Some{v}:
      go(Fl.Atom.imm{v}, n)
    case None{}:
      rest(go)

# go on with the constant v; n: the next level
def Lit.code(+v: Cd.Val, +n: Nat, go: Fl.Atom -> Nat -> Fl.Code) -> Fl.Code:
  match v:
    case Cd.Val.lab{k}:
      go(Fl.Atom.imm{Fl.Val.lab{k}}, n)
    case Cd.Val.tup{+q, +a, +b}:
      Lit.or(Fc.Lit.number(Cd.Val.tup{q, a, b}), n, go,
        go2 => Lit.code(a, n, x => n2 => Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x, y}, go2(Fl.Atom.loc{n3}, 1n+n3)})))
    case _:
      go(Fl.Atom.imm{Fl.Val.rfl{}}, n)

# Codes
# -----

# the code c, whose naive environment has the atoms env, after n values, of which ks are
# known; the blocks bs are there, and the next one has the number u
def Code.flat(c: Cd.Code, +o: Place, +env: List<&2, Fl.Atom>, +ks: List<&2, Known>, +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat) -> Flat:
  match c:
    case Cd.Code.ret{a}:
      Flat{Fl.Code.ret{Atom.flat(env, a)}, bs, u}
    case Cd.Code.lit{v}:
      Flat{Lit.code(v, n, a => m => Fl.Code.ret{a}), bs, u}
    case Cd.Code.eval{a}:
      Flat{Fl.Code.eval{Atom.flat(env, a)}, bs, u}
    case Cd.Code.app{d, f, x}:
      Flat{Fl.Code.app{d, Atom.flat(env, f), Atom.flat(env, x)}, bs, u}
    case Cd.Code.apply{t, f, p}:
      Flat{Fl.Code.apply{t, Atom.flat(env, f), Atom.flat(env, p)}, bs, u}
    case Cd.Code.call{+k, as}:
      +xs = Atoms.flat(env, as)
      Flat{Call.code(Atoms.fit(Place.args(o, k), xs), k, xs, n), bs, u}
    case Cd.Code.jump{k}:
      Flat{Fl.Code.jump{Nt.Fn.call(k), Nil{}}, bs, u}
    case Cd.Code.push{f, as, c2}:
      Flat.push(Caps.of(Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}]), o,
        env2 => n2 => Code.flat(f, o, env2, Nil{}, n2, bs, u),
        bs2 => u2 => Code.flat(c2, o, env, ks, n, bs2, u2))
    case Cd.Code.tup{q, a, b, c2}:
      Flat.op(Code.flat(c2, o, Env.append(env, [Fl.Atom.loc{n}]), ks, 1n+n, bs, u), d => Fl.Code.op{Fl.Op.tup{q, Atom.flat(env, a), Atom.flat(env, b)}, d})
    case Cd.Code.con{a, b, c2}:
      +x = Atom.flat(env, a)
      +y = Atom.flat(env, b)
      Flat.op(Code.flat(c2, o, Env.append(env, [Fl.Atom.loc{n}]), Con{Known{n, x, y}, ks}, 1n+n, bs, u), d => Fl.Code.op{Fl.Op.con{x, y}, d})
    case Cd.Code.clo{d, f, as, c2}:
      Flat.clo(Caps.of(Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}]), o, d, n,
        env2 => n2 => Code.flat(f, o, env2, Nil{}, n2, bs, u),
        bs2 => u2 => a => n2 => Code.flat(c2, o, Env.append(env, [a]), ks, n2, bs2, u2))
    case Cd.Code.exp{f, as, c2}:
      Flat.exp(Caps.of(Atoms.flat(env, as), 0n, Nil{}), o, n,
        env2 => n2 => Code.flat(f, o, env2, Nil{}, n2, bs, u),
        bs2 => u2 => a => n2 => Code.flat(c2, o, Env.append(env, [a]), ks, n2, bs2, u2))
    case Cd.Code.pap{k, d, a, c2}:
      Flat.op(Code.flat(c2, o, Env.append(env, [Fl.Atom.loc{n}]), ks, 1n+n, bs, u), c3 => Fl.Code.op{Fl.Op.fun{Fn.pap(k, d), [Atom.flat(env, a)]}, c3})
    case Cd.Code.more{a, h, m}:
      Flat.or(Code.flat(h, o, env, ks, n, bs, u), bs2 => u2 => Code.flat(m, o, env, ks, n, bs2, u2), ch => cm => Fl.Code.more{Atom.flat(env, a), ch, cm})
    case Cd.Code.open{a, c2}:
      +x = Atom.flat(env, a)
      Flat.open(Known.at(ks, x), x, n, es => n2 => Code.flat(c2, o, Env.append(env, es), ks, n2, bs, u))
    case Cd.Code.split{q, a, c2}:
      Flat.with(Code.flat(c2, o, Env.append(env, Env.levels(2n, n)), ks, 2n+n, bs, u), d => Fl.Code.split{q, Atom.flat(env, a), d})
    case Cd.Code.unpair{a, c2}:
      Flat.with(Code.flat(c2, o, Env.append(env, Env.levels(3n, n)), ks, 3n+n, bs, u), d => Fl.Code.unpair{Atom.flat(env, a), d})
    case Cd.Code.data{a, c2}:
      Flat.with(Code.flat(c2, o, env, ks, n, bs, u), d => Fl.Code.data{Atom.flat(env, a), d})
    case Cd.Code.mat{a, +k, +h, +m}:
      +x = Atom.flat(env, a)
      Flat.mat(Atom.is_lab(x, k), z => Code.flat(h, o, env, ks, n, bs, u), z => Code.flat(m, o, env, ks, n, bs, u),
        z => Flat.or(Code.flat(h, o, env, ks, n, bs, u), bs2 => u2 => Code.flat(m, o, env, ks, n, bs2, u2), ch => cm => Fl.Code.mat{x, k, ch, cm}))
    case Cd.Code.case{a, k, +r, h, m}:
      Flat.or(Code.flat(h, o, Env.append(env, Env.levels(r, 1n+n)), ks, Nat.add(r, 1n+n), bs, u), bs2 => u2 => Code.flat(m, o, env, ks, 1n+n, bs2, u2),
        ch => cm => Fl.Code.norm{Atom.flat(env, a), Fl.Code.arm{Fl.Atom.loc{n}, k, r, ch, Fl.Code.stuck{}, cm}})
    case Cd.Code.rfl{a, c2}:
      Flat.with(Code.flat(c2, o, env, ks, n, bs, u), d => Fl.Code.rfl{Atom.flat(env, a), d})
    case Cd.Code.min{a, b}:
      Flat{Fl.Code.min{Atom.flat(env, a), Atom.flat(env, b)}, bs, u}
    case Cd.Code.cut{as, c2}:
      Code.flat(c2, o, Atoms.flat(env, as), ks, n, bs, u)
    case Cd.Code.stuck{}:
      Flat{Fl.Code.stuck{}, bs, u}

# Defs
# ----

def Blocks.rev(bs: List<&2, Fl.Block>, r: List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  match bs:
    case Nil{}:
      r
    case Con{b, rest}:
      Blocks.rev(rest, Con{b, r})

# the blocks of the code r, which is the code of the first one; then: those that
# come next
def Flat.blocks(r: Flat, f: Nt.Fn, n: Nat, then: List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  match r:
    case Flat{c, bs, _}:
      Con{Fl.Block{f, Fl.Way.run{}, n, c}, List.append(&2, Fl.Block, then, Blocks.rev(bs, Nil{}))}

# the arguments xs, dead or not (ds), each after its label
def Args.zip(ds: List<&2, Bool>, xs: List<&2, Fl.Atom>) -> List<&2, Fl.Atom>:
  match ds xs:
    case Con{d, ds2} Con{x, xs2}:
      Con{Fl.Atom.imm{Fl.Val.lab{Cd.Name.quan(d)}}, Con{x, Args.zip(ds2, xs2)}}
    case _ _:
      Nil{}

# give the arguments xs to the code of the def k; n: the next level
def Args.code(k: List<&2, Word(8n)>, ds: List<&2, Bool>, xs: List<&2, Fl.Atom>, n: Nat) -> Fl.Code:
  Atoms.list(Args.zip(ds, xs), n, p => m => Fl.Code.jump{Nt.Fn.tree(k), [p]})

# the blocks for the calls of the def d, which give it the arguments ds; ns: what
# is known of the defs
def Def.call(ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>, d: Cd.Def) -> List<&2, Fl.Block>:
  match d:
    case Cd.Def.fun{+k, _, _}:
      +n = List.length(&2, Bool, ds)
      [Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, n, Args.code(k, ds, Env.levels(n, 0n), n)}]
    case Cd.Def.run{+k, c}:
      Flat.blocks(Code.flat(c, Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, [Fl.Atom.imm{Fl.Val.nil{}}], Nil{}, 0n, Nil{}, 1n), Nt.Fn.call(k), 0n, Nil{})

# the first 1 + i arguments in the function that takes the last one of them
def Vals.atoms(+i: Nat) -> List<&2, Fl.Atom>:
  List.append(&2, Fl.Atom, Env.levels(i, 1n), [Fl.Atom.loc{0n}])

# what the function does that has the first 1 + i of the arguments all; last: they
# are all of them
def Val.code(last: Bool, k: List<&2, Word(8n)>, +i: Nat, all: List<&2, Bool>) -> Fl.Code:
  match last:
    case True{}:
      Fl.Code.jump{Nt.Fn.call(k), Vals.atoms(i)}
    case False{}:
      Args.code(k, all, Vals.atoms(i), 1n+i)

def Bools.is_nil(ds: List<&2, Bool>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# the functions that the def k is with its first arguments, from the first i ones
# on; ds: the arguments after these; all: all of them
def Vals.blocks(ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>) -> List<&2, Fl.Block>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, +rest}:
      Con{Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Val.code(Bools.is_nil(rest), k, i, all)}, Vals.blocks(rest, k, 1n+i, all)}

# the blocks for the value of the def d, a function of the arguments ds
def Def.value(+ds: List<&2, Bool>, d: Cd.Def) -> List<&2, Fl.Block>:
  Vals.blocks(ds, Cd.Def.name(d), 0n, ds)

# a function that captured the list of the first arguments of the def k; d: the
# next one is dead. It adds this one to the list, and gives it to the code of k
def Block.pap(+k: List<&2, Word(8n)>, +d: Bool) -> Fl.Block:
  Fl.Block{Fn.pap(k, d), Fl.Way.fun{d}, 2n, Fl.Code.push{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Nil{},
    Atoms.list([Fl.Atom.imm{Fl.Val.lab{Cd.Name.quan(d)}}, Fl.Atom.loc{0n}], 2n, p => n => Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{1n}, Fl.Atom.imm{Fl.Val.nil{}}, p]})}}

# the blocks for the code of the def d, a function
def Def.tree(ns: Nm.Trie<Fc.Info>, d: Cd.Def) -> List<&2, Fl.Block>:
  match d:
    case Cd.Def.fun{+k, _, c}:
      Flat.blocks(Code.flat(c, Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, [Fl.Atom.loc{0n}], Nil{}, 1n, Nil{}, 4n), Nt.Fn.tree(k), 1n,
        [Block.pap(k, False{}), Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}])
    case Cd.Def.run{_, _}:
      Nil{}

# the blocks that start a program with the code c, whose environment is the
# input: the functions of the runtime from the number u on
def Start.flat(+u: Nat, ns: Nm.Trie<Fc.Info>, c: Cd.Code) -> List<&2, Fl.Block>:
  Flat.blocks(Code.flat(c, Place{Nt.Home.rt{}, ns}, [Fl.Atom.loc{0n}], Nil{}, 1n, Nil{}, 1n+u), Nt.Fn.rt{u}, 1n, Nil{})
