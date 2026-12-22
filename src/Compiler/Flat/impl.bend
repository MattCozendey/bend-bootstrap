import Base
import ../Names/impl.bend as Nm
import ../Code/impl.bend as Cd
import ../Native/impl.bend as Nt
import ../Flow/impl.bend as Fl

# Flat code
# =========
#
# The blocks (Flow) that do what a naive code (Code) does, step by step: a
# block for each code that a frame, a function or a thunk holds. The levels of
# the naive environment become atoms here, so a list that a code only moves to
# its next environment costs nothing, and a block captures no constant.

# Types
# -----

# what the blocks of a def, or of the start of a program, are named after
type Home is Data:
  Home.def{k: List<&2, Word(8n)>}
  # the functions of the runtime from the number u on
  Home.rt{u: Nat}

# a code, the blocks made so far, the last one first, and the next number
type Flat is Data:
  Flat{c: Fl.Code, bs: List<&2, Fl.Block>, u: Nat}

# what a block captures: the atoms, and what the levels of its naive
# environment are
type Caps is Data:
  Caps{as: List<&2, Fl.Atom>, env: List<&2, Fl.Atom>}

# Names of blocks
# ---------------

# the block u
def Home.fn(o: Home, u: Nat) -> Nt.Fn:
  match o:
    case Home.def{k}:
      Nt.Fn.def{k, u}
    case Home.rt{n}:
      Nt.Fn.rt{Nat.add(u, n)}

def Dead.of(d: Maybe<&2, Bool>) -> Bool:
  match d:
    case Some{b}:
      b
    case None{}:
      False{}

# the function k. dd: which defs are functions of a dead argument
def Val.glo(dd: Nm.Trie<Bool>, +k: List<&2, Word(8n)>) -> Fl.Val:
  Fl.Val.fun{Dead.of(Nm.Trie.get(Bool, k, dd)), Nt.Fn.def{k, 0n}, Fl.Val.nil{}}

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

def Atom.flat(+dd: Nm.Trie<Bool>, env: List<&2, Fl.Atom>, a: Cd.Atom) -> Fl.Atom:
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
      Fl.Atom.imm{Val.glo(dd, k)}
    case Cd.Atom.bad{}:
      Fl.Atom.imm{Fl.Val.exp{Fl.Rt.stuck(), Fl.Val.nil{}}}

def Atoms.flat(+dd: Nm.Trie<Bool>, +env: List<&2, Fl.Atom>, as: List<&2, Cd.Atom>) -> List<&2, Fl.Atom>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{Atom.flat(dd, env, a), Atoms.flat(dd, env, rest)}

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
def Flat.block(r: Flat, o: Home, w: Fl.Way, n: Nat, next: Nt.Fn -> List<&2, Fl.Block> -> Nat -> Flat) -> Flat:
  match r:
    case Flat{c, bs, +u}:
      +f = Home.fn(o, u)
      next(f, Con{Fl.Block{f, w, n, c}, bs}, 1n+u)

def Flat.push(r: Caps, o: Home, body: List<&2, Fl.Atom> -> Nat -> Flat, rest: List<&2, Fl.Block> -> Nat -> Flat) -> Flat:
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
      Flat.with(rest(Fl.Atom.loc{n}, 1n+n), c => Fl.Code.op{o, c})

def Flat.clo(r: Caps, o: Home, +d: Bool, +n: Nat, body: List<&2, Fl.Atom> -> Nat -> Flat, rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Flat) -> Flat:
  match r:
    case Caps{+as, env}:
      +m = Nat.add(1n, List.length(&2, Fl.Atom, as))
      Flat.block(body(env, m), o, Fl.Way.fun{d}, m, +f => bs => u => Flat.hold(as, Fl.Val.fun{d, f, Fl.Val.nil{}}, Fl.Op.fun{d, f, as}, n, rest(bs, u)))

def Flat.exp(r: Caps, o: Home, +n: Nat, body: List<&2, Fl.Atom> -> Nat -> Flat, rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Flat) -> Flat:
  match r:
    case Caps{+as, env}:
      +m = List.length(&2, Fl.Atom, as)
      Flat.block(body(env, m), o, Fl.Way.exp{}, m, +f => bs => u => Flat.hold(as, Fl.Val.exp{f, Fl.Val.nil{}}, Fl.Op.exp{f, as}, n, rest(bs, u)))

# Codes
# -----

# the code c, whose naive environment has the atoms env, after n values; the
# blocks bs are there, and the next one has the number u
def Code.flat(c: Cd.Code, +dd: Nm.Trie<Bool>, +o: Home, +env: List<&2, Fl.Atom>, +n: Nat, bs: List<&2, Fl.Block>, u: Nat) -> Flat:
  match c:
    case Cd.Code.ret{a}:
      Flat{Fl.Code.ret{Atom.flat(dd, env, a)}, bs, u}
    case Cd.Code.eval{a}:
      Flat{Fl.Code.eval{Atom.flat(dd, env, a)}, bs, u}
    case Cd.Code.app{d, f, x}:
      Flat{Fl.Code.app{d, Atom.flat(dd, env, f), Atom.flat(dd, env, x)}, bs, u}
    case Cd.Code.apply{t, f, p}:
      Flat{Fl.Code.apply{t, Atom.flat(dd, env, f), Atom.flat(dd, env, p)}, bs, u}
    # a def that is no function: its code starts with an empty environment list
    case Cd.Code.jump{k, i, _}:
      Flat{Fl.Code.jump{Nt.Fn.def{k, i}, Nil{}}, bs, u}
    case Cd.Code.push{f, as, c2}:
      Flat.push(Caps.of(Atoms.flat(dd, env, as), 1n, [Fl.Atom.loc{0n}]), o,
        env2 => n2 => Code.flat(f, dd, o, env2, n2, bs, u),
        bs2 => u2 => Code.flat(c2, dd, o, env, n, bs2, u2))
    case Cd.Code.tup{q, a, b, c2}:
      Flat.with(Code.flat(c2, dd, o, Env.append(env, [Fl.Atom.loc{n}]), 1n+n, bs, u), d => Fl.Code.op{Fl.Op.tup{q, Atom.flat(dd, env, a), Atom.flat(dd, env, b)}, d})
    case Cd.Code.con{a, b, c2}:
      Flat.with(Code.flat(c2, dd, o, Env.append(env, [Fl.Atom.loc{n}]), 1n+n, bs, u), d => Fl.Code.op{Fl.Op.con{Atom.flat(dd, env, a), Atom.flat(dd, env, b)}, d})
    case Cd.Code.clo{d, f, as, c2}:
      Flat.clo(Caps.of(Atoms.flat(dd, env, as), 1n, [Fl.Atom.loc{0n}]), o, d, n,
        env2 => n2 => Code.flat(f, dd, o, env2, n2, bs, u),
        bs2 => u2 => a => n2 => Code.flat(c2, dd, o, Env.append(env, [a]), n2, bs2, u2))
    case Cd.Code.exp{f, as, c2}:
      Flat.exp(Caps.of(Atoms.flat(dd, env, as), 0n, Nil{}), o, n,
        env2 => n2 => Code.flat(f, dd, o, env2, n2, bs, u),
        bs2 => u2 => a => n2 => Code.flat(c2, dd, o, Env.append(env, [a]), n2, bs2, u2))
    case Cd.Code.open{a, c2}:
      Flat.with(Code.flat(c2, dd, o, Env.append(env, Env.levels(2n, n)), 2n+n, bs, u), d => Fl.Code.open{Atom.flat(dd, env, a), d})
    case Cd.Code.split{q, a, c2}:
      Flat.with(Code.flat(c2, dd, o, Env.append(env, Env.levels(2n, n)), 2n+n, bs, u), d => Fl.Code.split{q, Atom.flat(dd, env, a), d})
    case Cd.Code.unpair{a, c2}:
      Flat.with(Code.flat(c2, dd, o, Env.append(env, Env.levels(3n, n)), 3n+n, bs, u), d => Fl.Code.unpair{Atom.flat(dd, env, a), d})
    case Cd.Code.data{a, c2}:
      Flat.with(Code.flat(c2, dd, o, env, n, bs, u), d => Fl.Code.data{Atom.flat(dd, env, a), d})
    case Cd.Code.mat{a, k, h, m}:
      Flat.or(Code.flat(h, dd, o, env, n, bs, u), bs2 => u2 => Code.flat(m, dd, o, env, n, bs2, u2),
        ch => cm => Fl.Code.mat{Atom.flat(dd, env, a), k, ch, cm})
    case Cd.Code.case{a, k, +r, h, m}:
      Flat.or(Code.flat(h, dd, o, Env.append(env, Env.levels(r, 1n+n)), Nat.add(r, 1n+n), bs, u), bs2 => u2 => Code.flat(m, dd, o, env, 1n+n, bs2, u2),
        ch => cm => Fl.Code.norm{Atom.flat(dd, env, a), Fl.Code.arm{Fl.Atom.loc{n}, k, r, ch, cm}})
    case Cd.Code.rfl{a, c2}:
      Flat.with(Code.flat(c2, dd, o, env, n, bs, u), d => Fl.Code.rfl{Atom.flat(dd, env, a), d})
    case Cd.Code.min{a, b}:
      Flat{Fl.Code.min{Atom.flat(dd, env, a), Atom.flat(dd, env, b)}, bs, u}
    case Cd.Code.cut{as, c2}:
      Code.flat(c2, dd, o, Atoms.flat(dd, env, as), n, bs, u)
    case Cd.Code.mark{_, _, c2}:
      Code.flat(c2, dd, o, env, n, bs, u)
    case Cd.Code.stuck{}:
      Flat{Fl.Code.stuck{}, bs, u}

# Defs
# ----
#
# The block 0 of a def that is a function is the function, and the block 1 takes
# all the arguments that a call gives it. The block 0 of any other def is its
# code.

# the list of the arguments from the level i on, with the labels of ds, then c
def Args.code(ds: List<&2, Bool>, +i: Nat, +n: Nat, go: Fl.Atom -> Nat -> Fl.Code) -> Fl.Code:
  match ds:
    case Nil{}:
      go(Fl.Atom.imm{Fl.Val.nil{}}, n)
    case Con{d, rest}:
      Args.code(rest, 1n+i, n, p => +m => Fl.Code.op{Fl.Op.con{Fl.Atom.loc{i}, p},
        Fl.Code.op{Fl.Op.con{Fl.Atom.imm{Fl.Val.lab{Cd.Name.quan(d)}}, Fl.Atom.loc{m}}, go(Fl.Atom.loc{1n+m}, 2n+m)}})

# the block that calls the function k of the arguments ds, whose first one is
# dead or not (d)
def Block.worker(+k: List<&2, Word(8n)>, d: Bool, +ds: List<&2, Bool>) -> Fl.Block:
  +n = List.length(&2, Bool, ds)
  Fl.Block{Nt.Fn.def{k, 1n}, Fl.Way.run{}, n, Args.code(ds, 0n, n, p => m => Fl.Code.apply{False{}, Fl.Atom.imm{Fl.Val.fun{d, Nt.Fn.def{k, 0n}, Fl.Val.nil{}}}, p})}

def Blocks.rev(bs: List<&2, Fl.Block>, r: List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  match bs:
    case Nil{}:
      r
    case Con{b, rest}:
      Blocks.rev(rest, Con{b, r})

# the blocks of a def: the one of the code r, then first, then those of r
def Flat.blocks(r: Flat, f: Nt.Fn, w: Fl.Way, n: Nat, first: List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  match r:
    case Flat{c, bs, _}:
      Con{Fl.Block{f, w, n, c}, List.append(&2, Fl.Block, first, Blocks.rev(bs, Nil{}))}

def Env.nil() -> Fl.Atom:
  Fl.Atom.imm{Fl.Val.nil{}}

# the blocks of a def, whose calls give it the arguments ds. dd: which defs are
# functions of a dead argument
def Def.flat(+dd: Nm.Trie<Bool>, +ds: List<&2, Bool>, d: Cd.Def) -> List<&2, Fl.Block>:
  match d:
    case Cd.Def.fun{+k, _, +q, c}:
      Flat.blocks(Code.flat(c, dd, Home.def{k}, [Env.nil(), Fl.Atom.loc{0n}], 1n, Nil{}, 2n), Nt.Fn.def{k, 0n}, Fl.Way.fun{q}, 1n, [Block.worker(k, q, ds)])
    case Cd.Def.run{+k, _, c}:
      Flat.blocks(Code.flat(c, dd, Home.def{k}, [Env.nil()], 0n, Nil{}, 1n), Nt.Fn.def{k, 0n}, Fl.Way.run{}, 0n, Nil{})

# the blocks that start a program with the code c, whose environment is the
# input: the functions of the runtime from the number u on
def Start.flat(+dd: Nm.Trie<Bool>, +u: Nat, c: Cd.Code) -> List<&2, Fl.Block>:
  Flat.blocks(Code.flat(c, dd, Home.rt{u}, [Fl.Atom.loc{0n}], 1n, Nil{}, 1n), Nt.Fn.rt{u}, Fl.Way.run{}, 1n, Nil{})
