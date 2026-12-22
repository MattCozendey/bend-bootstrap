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
# A def has blocks for its calls (Nt.Fn.def), and when it is a function it has
# blocks for its value (Nt.Fn.val): a program needs both, or one, or none. What
# they know of each other, and what the blocks of other defs know of them:
#
#   Nt.Fn.def{k, 0n}   the calls of a function k: it takes the arguments that
#                      Fc.Info says. Or the code of any other def k
#   Nt.Fn.val{k, i}    the function that k is once it has its first i arguments,
#                      which it captured; for each i below their number

# Types
# -----

# a code, the blocks made so far, the last one first, and the next number
type Flat is Data:
  Flat{c: Fl.Code, bs: List<&2, Fl.Block>, u: Nat}

# what a code can call: o names its own blocks; the code of its own def is the
# block t, and the functions that it is with some arguments are the next two
type Place is Data:
  Place{o: Nt.Home, t: Nat, ns: Nm.Trie<Fc.Info>}

# what a block captures: the atoms, and what the levels of its naive
# environment are
type Caps is Data:
  Caps{as: List<&2, Fl.Atom>, env: List<&2, Fl.Atom>}

# the function k
def Val.glo(k: List<&2, Word(8n)>) -> Fl.Val:
  Fl.Val.fun{Nt.Fn.val{k, 0n}, Fl.Val.nil{}}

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
def Place.fn(p: Place, u: Nat) -> Nt.Fn:
  match p:
    case Place{o, _, _}:
      Nt.Home.fn(o, u)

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
      Flat.with(rest(Fl.Atom.loc{n}, 1n+n), c => Fl.Code.op{o, c})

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

# Calls
# -----

# how the arguments of a call fit those that the def takes at once
type Fit is Data:
  # they are all of them
  Fit.all{xs: List<&2, Fl.Atom>}
  # they are the first ones: xs, then x, which is dead (d) or not
  Fit.some{xs: List<&2, Fl.Atom>, d: Bool, x: Fl.Atom}
  # there are no more
  Fit.end{}
  Fit.no{}

def Fit.con(ok: Bool, d: Bool, x: Fl.Atom, r: Fit) -> Fit:
  match ok r:
    case True{} Fit.all{xs}:
      Fit.all{Con{x, xs}}
    case True{} Fit.some{xs, e, y}:
      Fit.some{Con{x, xs}, e, y}
    case True{} Fit.end{}:
      Fit.some{Nil{}, d, x}
    case _ _:
      Fit.no{}

# ds: the arguments that the def takes; as: a label and a value for each argument
def Args.fit(ds: List<&2, Bool>, as: List<&2, Fl.Atom>) -> Fit:
  match ds as:
    case Nil{} Nil{}:
      Fit.all{Nil{}}
    case Con{+d, rest} Con{Fl.Atom.imm{Fl.Val.lab{q}}, Con{x, as2}}:
      Fit.con(Sd.Name.is_eq(q, Cd.Name.quan(d)), d, x, Args.fit(rest, as2))
    case Con{_, _} Nil{}:
      Fit.end{}
    case _ _:
      Fit.no{}

# go on with the list of the values as; n: the next level
def Atoms.list(as: List<&2, Fl.Atom>, +n: Nat, go: Fl.Atom -> Nat -> Fl.Code) -> Fl.Code:
  match as:
    case Nil{}:
      go(Fl.Atom.imm{Fl.Val.nil{}}, n)
    case Con{a, rest}:
      Atoms.list(rest, n, p => +m => Fl.Code.op{Fl.Op.con{a, p}, go(Fl.Atom.loc{m}, 1n+m)})

# call the def k with the arguments as; n: the next level
def Call.code(f: Fit, +k: List<&2, Word(8n)>, as: List<&2, Fl.Atom>, +n: Nat) -> Fl.Code:
  match f:
    case Fit.all{xs}:
      Fl.Code.jump{Nt.Fn.def{k, 0n}, xs}
    case Fit.some{Nil{}, d, x}:
      Fl.Code.app{d, Fl.Atom.imm{Val.glo(k)}, x}
    case Fit.some{+xs, d, x}:
      Fl.Code.op{Fl.Op.fun{Nt.Fn.val{k, List.length(&2, Fl.Atom, xs)}, xs}, Fl.Code.app{d, Fl.Atom.loc{n}, x}}
    case _:
      Atoms.list(as, n, p => m => Fl.Code.apply{False{}, Fl.Atom.imm{Val.glo(k)}, p})

def Place.args(p: Place, k: List<&2, Word(8n)>) -> List<&2, Bool>:
  match p:
    case Place{_, _, ns}:
      Fc.Info.args(Nm.Trie.get(Fc.Info, k, ns))

# the function that a def is with some of its arguments; d: the next one is dead
def Place.pap(p: Place, d: Bool) -> Nt.Fn:
  match p d:
    case Place{o, t, _} False{}:
      Nt.Home.fn(o, 1n+t)
    case Place{o, t, _} True{}:
      Nt.Home.fn(o, 2n+t)

# Codes
# -----

# the code c, whose naive environment has the atoms env, after n values; the
# blocks bs are there, and the next one has the number u
def Code.flat(c: Cd.Code, +o: Place, +env: List<&2, Fl.Atom>, +n: Nat, bs: List<&2, Fl.Block>, u: Nat) -> Flat:
  match c:
    case Cd.Code.ret{a}:
      Flat{Fl.Code.ret{Atom.flat(env, a)}, bs, u}
    case Cd.Code.eval{a}:
      Flat{Fl.Code.eval{Atom.flat(env, a)}, bs, u}
    case Cd.Code.app{d, f, x}:
      Flat{Fl.Code.app{d, Atom.flat(env, f), Atom.flat(env, x)}, bs, u}
    case Cd.Code.apply{t, f, p}:
      Flat{Fl.Code.apply{t, Atom.flat(env, f), Atom.flat(env, p)}, bs, u}
    case Cd.Code.call{+k, as}:
      +xs = Atoms.flat(env, as)
      Flat{Call.code(Args.fit(Place.args(o, k), xs), k, xs, n), bs, u}
    case Cd.Code.jump{k}:
      Flat{Fl.Code.jump{Nt.Fn.def{k, 0n}, Nil{}}, bs, u}
    case Cd.Code.push{f, as, c2}:
      Flat.push(Caps.of(Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}]), o,
        env2 => n2 => Code.flat(f, o, env2, n2, bs, u),
        bs2 => u2 => Code.flat(c2, o, env, n, bs2, u2))
    case Cd.Code.tup{q, a, b, c2}:
      Flat.with(Code.flat(c2, o, Env.append(env, [Fl.Atom.loc{n}]), 1n+n, bs, u), d => Fl.Code.op{Fl.Op.tup{q, Atom.flat(env, a), Atom.flat(env, b)}, d})
    case Cd.Code.con{a, b, c2}:
      Flat.with(Code.flat(c2, o, Env.append(env, [Fl.Atom.loc{n}]), 1n+n, bs, u), d => Fl.Code.op{Fl.Op.con{Atom.flat(env, a), Atom.flat(env, b)}, d})
    case Cd.Code.clo{d, f, as, c2}:
      Flat.clo(Caps.of(Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}]), o, d, n,
        env2 => n2 => Code.flat(f, o, env2, n2, bs, u),
        bs2 => u2 => a => n2 => Code.flat(c2, o, Env.append(env, [a]), n2, bs2, u2))
    case Cd.Code.exp{f, as, c2}:
      Flat.exp(Caps.of(Atoms.flat(env, as), 0n, Nil{}), o, n,
        env2 => n2 => Code.flat(f, o, env2, n2, bs, u),
        bs2 => u2 => a => n2 => Code.flat(c2, o, Env.append(env, [a]), n2, bs2, u2))
    case Cd.Code.pap{_, d, a, c2}:
      Flat.with(Code.flat(c2, o, Env.append(env, [Fl.Atom.loc{n}]), 1n+n, bs, u), c3 => Fl.Code.op{Fl.Op.fun{Place.pap(o, d), [Atom.flat(env, a)]}, c3})
    case Cd.Code.more{a, h, m}:
      Flat.or(Code.flat(h, o, env, n, bs, u), bs2 => u2 => Code.flat(m, o, env, n, bs2, u2), ch => cm => Fl.Code.more{Atom.flat(env, a), ch, cm})
    case Cd.Code.open{a, c2}:
      Flat.with(Code.flat(c2, o, Env.append(env, Env.levels(2n, n)), 2n+n, bs, u), d => Fl.Code.open{Atom.flat(env, a), d})
    case Cd.Code.split{q, a, c2}:
      Flat.with(Code.flat(c2, o, Env.append(env, Env.levels(2n, n)), 2n+n, bs, u), d => Fl.Code.split{q, Atom.flat(env, a), d})
    case Cd.Code.unpair{a, c2}:
      Flat.with(Code.flat(c2, o, Env.append(env, Env.levels(3n, n)), 3n+n, bs, u), d => Fl.Code.unpair{Atom.flat(env, a), d})
    case Cd.Code.data{a, c2}:
      Flat.with(Code.flat(c2, o, env, n, bs, u), d => Fl.Code.data{Atom.flat(env, a), d})
    case Cd.Code.mat{a, k, h, m}:
      Flat.or(Code.flat(h, o, env, n, bs, u), bs2 => u2 => Code.flat(m, o, env, n, bs2, u2),
        ch => cm => Fl.Code.mat{Atom.flat(env, a), k, ch, cm})
    case Cd.Code.case{a, k, +r, h, m}:
      Flat.or(Code.flat(h, o, Env.append(env, Env.levels(r, 1n+n)), Nat.add(r, 1n+n), bs, u), bs2 => u2 => Code.flat(m, o, env, 1n+n, bs2, u2),
        ch => cm => Fl.Code.norm{Atom.flat(env, a), Fl.Code.arm{Fl.Atom.loc{n}, k, r, ch, Fl.Code.stuck{}, cm}})
    case Cd.Code.rfl{a, c2}:
      Flat.with(Code.flat(c2, o, env, n, bs, u), d => Fl.Code.rfl{Atom.flat(env, a), d})
    case Cd.Code.min{a, b}:
      Flat{Fl.Code.min{Atom.flat(env, a), Atom.flat(env, b)}, bs, u}
    case Cd.Code.cut{as, c2}:
      Code.flat(c2, o, Atoms.flat(env, as), n, bs, u)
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

# a function that captured the list of its first arguments; d: the next one is
# dead. It adds this one to the list, and gives it to the code of the def
def Block.pap(+o: Nt.Home, +t: Nat, +d: Bool) -> Fl.Block:
  Fl.Block{Place.pap(Place{o, t, Nm.Trie.empty{}}, d), Fl.Way.fun{d}, 2n, Fl.Code.push{Nt.Home.fn(o, 3n+t), Nil{},
    Atoms.list([Fl.Atom.imm{Fl.Val.lab{Cd.Name.quan(d)}}, Fl.Atom.loc{0n}], 2n, p => n => Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{1n}, Fl.Atom.imm{Fl.Val.nil{}}, p]})}}

# the code c of a function, from the block t on: it takes the list of the
# arguments
def Tree.blocks(+o: Nt.Home, +t: Nat, ns: Nm.Trie<Fc.Info>, c: Cd.Code) -> List<&2, Fl.Block>:
  Flat.blocks(Code.flat(c, Place{o, t, ns}, [Fl.Atom.loc{0n}], 1n, Nil{}, 4n+t), Nt.Home.fn(o, t), 1n,
    [Block.pap(o, t, False{}), Block.pap(o, t, True{}), Fl.Block{Nt.Home.fn(o, 3n+t), Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Home.fn(o, t), [Fl.Atom.loc{0n}]}}])

# the arguments xs, dead or not (ds), each after its label
def Args.zip(ds: List<&2, Bool>, xs: List<&2, Fl.Atom>) -> List<&2, Fl.Atom>:
  match ds xs:
    case Con{d, ds2} Con{x, xs2}:
      Con{Fl.Atom.imm{Fl.Val.lab{Cd.Name.quan(d)}}, Con{x, Args.zip(ds2, xs2)}}
    case _ _:
      Nil{}

# end with the block f, which takes the list of the arguments xs
def Args.code(f: Nt.Fn, ds: List<&2, Bool>, xs: List<&2, Fl.Atom>, n: Nat) -> Fl.Code:
  Atoms.list(Args.zip(ds, xs), n, p => m => Fl.Code.jump{f, [p]})

# the blocks for the calls of the def d, which give it the arguments ds. ns: what
# is known of the defs that it calls
def Def.call(ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>, d: Cd.Def) -> List<&2, Fl.Block>:
  match d:
    case Cd.Def.fun{+k, _, c}:
      +n = List.length(&2, Bool, ds)
      Con{Fl.Block{Nt.Fn.def{k, 0n}, Fl.Way.run{}, n, Args.code(Nt.Fn.def{k, 1n}, ds, Env.levels(n, 0n), n)}, Tree.blocks(Nt.Home.def{k}, 1n, ns, c)}
    case Cd.Def.run{+k, c}:
      Flat.blocks(Code.flat(c, Place{Nt.Home.def{k}, 0n, ns}, [Fl.Atom.imm{Fl.Val.nil{}}], 0n, Nil{}, 1n), Nt.Fn.def{k, 0n}, 0n, Nil{})

# the first 1 + i arguments in the function that takes the last one of them
def Vals.atoms(+i: Nat) -> List<&2, Fl.Atom>:
  List.append(&2, Fl.Atom, Env.levels(i, 1n), [Fl.Atom.loc{0n}])

# the function that the def k is with its first i arguments: it takes the next
# one, which is dead (d) or not. When it is not the last one, the block t goes on
def Block.val(last: Bool, +k: List<&2, Word(8n)>, +i: Nat, d: Bool, all: List<&2, Bool>, t: Nat) -> Fl.Block:
  match last:
    case True{}:
      Fl.Block{Nt.Fn.val{k, i}, Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.def{k, 0n}, Vals.atoms(i)}}
    case False{}:
      Fl.Block{Nt.Fn.val{k, i}, Fl.Way.fun{d}, 1n+i, Args.code(Nt.Fn.val{k, t}, all, Vals.atoms(i), 1n+i)}

def Bools.is_nil(ds: List<&2, Bool>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# those of the arguments ds, which come after i others; all: all of them
def Blocks.vals(ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>, +t: Nat) -> List<&2, Fl.Block>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, +rest}:
      Con{Block.val(Bools.is_nil(rest), k, i, d, all, t), Blocks.vals(rest, k, 1n+i, all, t)}

def Tree.rest(n: Nat, k: List<&2, Word(8n)>, ns: Nm.Trie<Fc.Info>, c: Cd.Code) -> List<&2, Fl.Block>:
  match n:
    case 2n+m:
      Tree.blocks(Nt.Home.val{k}, 2n+m, ns, c)
    # the calls do it all
    case _:
      Nil{}

# the blocks for the value of the def d, a function that takes the arguments ds
def Def.value(ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>, d: Cd.Def) -> List<&2, Fl.Block>:
  match d:
    case Cd.Def.fun{+k, _, c}:
      +n = List.length(&2, Bool, ds)
      List.append(&2, Fl.Block, Blocks.vals(ds, k, 0n, ds, n), Tree.rest(n, k, ns, c))
    case Cd.Def.run{_, _}:
      Nil{}

# the blocks that start a program with the code c, whose environment is the
# input: the functions of the runtime from the number u on
def Start.flat(+u: Nat, ns: Nm.Trie<Fc.Info>, c: Cd.Code) -> List<&2, Fl.Block>:
  Flat.blocks(Code.flat(c, Place{Nt.Home.rt{}, u, ns}, [Fl.Atom.loc{0n}], 1n, Nil{}, 1n+u), Nt.Fn.rt{u}, 1n, Nil{})
