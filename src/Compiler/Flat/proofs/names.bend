# flat: each plain block has the name of its place
# ================================================
#
# Code.flat puts the new blocks in front of those that are there, so the last one comes
# first, and each block gets the next number.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/shared.bend as Sd
import ../../Prims/proofs/kit.bend as Pk
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Levels/impl.bend as Lv
import ../impl.bend as Fa
import ./plain.bend as Pl
import ./spec.bend as Sp
import ./kit.bend as K1

def Ok(b: Bool) -> Data:
  {b == True{} : Bool}

# bs, the last one first, are the blocks of h with the numbers from m up to below u
def Down(bs: List<&2, Fl.Block>, +h: Nt.Home, +m: Nat, u: Nat) -> Data:
  match bs u:
    case Nil{} u0:
      {m == u0 : Nat}
    case Con{_, _} 0n:
      Ok(False{})
    case Con{b, rest} 1n+(+v):
      K.P2(Ok(Fl.Block.is_at(b, Nt.Home.fn(h, v))), Down(rest, h, m, v))

def Is(r: Fa.Flat, +h: Nt.Home, +m: Nat) -> Data:
  match r:
    case Fa.Flat{_, bs, u}:
      Down(bs, h, m, u)

# Names
# -----

def side.refl(s: Nt.Side) -> Ok(Nt.Side.is_eq(s, s)):
  match s:
    case Nt.Side.call{}:
      {==}
    case Nt.Side.value{}:
      {==}
    case Nt.Side.tree{}:
      {==}

def fn.def(+s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat) -> Ok(Nt.Fn.is_eq(Nt.Fn.def{s, k, u}, Nt.Fn.def{s, k, u})):
  K.and.i(Bool.and(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k)), Nat.is_eq(u, u), K.and.i(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k), side.refl(s), Pk.name.refl(k)), K.eq.refl(u))

def fn.refl(h: Nt.Home, +u: Nat) -> Ok(Nt.Fn.is_eq(Nt.Home.fn(h, u), Nt.Home.fn(h, u))):
  match h:
    case Nt.Home.rt{}:
      K.eq.refl(u)
    case Nt.Home.def{+s, +k}:
      fn.def(s, k, u)

# The parts of Code.flat
# ----------------------

def with.is(r: Fa.Flat, -f: Fl.Code -> Fl.Code, -h: Nt.Home, -m: Nat, x: Is(r, h, m)) -> Is(Fa.Flat.with(r, f), h, m):
  match r:
    case Fa.Flat{_, _, _}:
      x

def or.of.is(r: Fa.Flat, -c: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, -h: Nt.Home, -m: Nat, x: Is(r, h, m)) -> Is(Fa.Flat.or.of(r, c, f), h, m):
  match r:
    case Fa.Flat{_, _, _}:
      x

def or.is(r: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, -f: Fl.Code -> Fl.Code -> Fl.Code, -h: Nt.Home, -m: Nat, x: Is(r, h, m),
  g: @+bs: List<&2, Fl.Block> -> @+u: Nat -> Down(bs, h, m, u) -> Is(next(bs, u), h, m)) -> Is(Fa.Flat.or(r, next, f), h, m):
  match r:
    case Fa.Flat{c, +bs, +u}:
      or.of.is(next(bs, u), c, f, h, m, g(bs, u, x))

def block.is(r: Fa.Flat, +h: Nt.Home, -ns: Nm.Trie<Fc.Info>, w: Fl.Way, n: Nat, -next: Nt.Fn -> List<&2, Fl.Block> -> Nat -> Fa.Flat, -m: Nat, x: Is(r, h, m),
  g: @+f: Nt.Fn -> @+bs: List<&2, Fl.Block> -> @+u: Nat -> Down(bs, h, m, u) -> Is(next(f, bs, u), h, m)) -> Is(Fa.Flat.block(r, Fa.Place{h, ns}, w, n, next), h, m):
  match r:
    case Fa.Flat{+c, +bs, +u}:
      g(Nt.Home.fn(h, u), Con{Fl.Block{Nt.Home.fn(h, u), w, n, c}, bs}, 1n+u, (fn.refl(h, u), x))

def push.is(r: Fa.Caps, +h: Nt.Home, -ns: Nm.Trie<Fc.Info>, body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, rest: List<&2, Fl.Block> -> Nat -> Fa.Flat, -m: Nat,
  x: @+as: List<&2, Fl.Atom> -> @+n: Nat -> Is(body(as, n), h, m), g: @+bs: List<&2, Fl.Block> -> @+u: Nat -> Down(bs, h, m, u) -> Is(rest(bs, u), h, m)) -> Is(Fa.Flat.push(r, Fa.Place{h, ns}, body, rest), h, m):
  match r:
    case Fa.Caps{+as, +env}:
      +n = Nat.add(1n, List.length(&2, Fl.Atom, as))
      block.is(body(env, n), h, ns, Fl.Way.frame{}, n, f => bs => u => Fa.Flat.with(rest(bs, u), c => Fl.Code.push{f, as, c}), m, x(env, n),
        +f => +bs => +u => y => with.is(rest(bs, u), c => Fl.Code.push{f, as, c}, h, m, g(bs, u, y)))

def hold.is(as: List<&2, Fl.Atom>, w: Fl.Val, -o: Fl.Op, +n: Nat, rest: Fl.Atom -> Nat -> Fa.Flat, -h: Nt.Home, -m: Nat, g: @+a: Fl.Atom -> @+k: Nat -> Is(rest(a, k), h, m)) -> Is(Fa.Flat.hold(as, w, o, n, rest), h, m):
  match as:
    case Nil{}:
      g(Fl.Atom.imm{w}, n)
    case Con{_, _}:
      with.is(rest(Fl.Atom.loc{n}, 1n+n), c => Fl.Code.op{o, c}, h, m, g(Fl.Atom.loc{n}, 1n+n))

def clo.is(r: Fa.Caps, +h: Nt.Home, -ns: Nm.Trie<Fc.Info>, +d: Bool, +n: Nat, body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, -m: Nat,
  x: @+as: List<&2, Fl.Atom> -> @+k: Nat -> Is(body(as, k), h, m), g: @+bs: List<&2, Fl.Block> -> @+u: Nat -> Down(bs, h, m, u) -> @+a: Fl.Atom -> @+k: Nat -> Is(rest(bs, u, a, k), h, m)) ->
  Is(Fa.Flat.clo(r, Fa.Place{h, ns}, d, n, body, rest), h, m):
  match r:
    case Fa.Caps{+as, +env}:
      +k = Nat.add(1n, List.length(&2, Fl.Atom, as))
      block.is(body(env, k), h, ns, Fl.Way.fun{d}, k, +f => bs => u => Fa.Flat.hold(as, Fl.Val.fun{f, Fl.Val.nil{}}, Fl.Op.fun{f, as}, n, rest(bs, u)), m, x(env, k),
        +f => +bs => +u => y => hold.is(as, Fl.Val.fun{f, Fl.Val.nil{}}, Fl.Op.fun{f, as}, n, rest(bs, u), h, m, g(bs, u, y)))

def exp.is(r: Fa.Caps, +h: Nt.Home, -ns: Nm.Trie<Fc.Info>, +n: Nat, body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, rest: List<&2, Fl.Block> -> Nat -> Fl.Atom -> Nat -> Fa.Flat, -m: Nat,
  x: @+as: List<&2, Fl.Atom> -> @+k: Nat -> Is(body(as, k), h, m), g: @+bs: List<&2, Fl.Block> -> @+u: Nat -> Down(bs, h, m, u) -> @+a: Fl.Atom -> @+k: Nat -> Is(rest(bs, u, a, k), h, m)) ->
  Is(Fa.Flat.exp(r, Fa.Place{h, ns}, n, body, rest), h, m):
  match r:
    case Fa.Caps{+as, +env}:
      +k = List.length(&2, Fl.Atom, as)
      block.is(body(env, k), h, ns, Fl.Way.exp{}, k, +f => bs => u => Fa.Flat.hold(as, Fl.Val.exp{f, Fl.Val.nil{}}, Fl.Op.exp{f, as}, n, rest(bs, u)), m, x(env, k),
        +f => +bs => +u => y => hold.is(as, Fl.Val.exp{f, Fl.Val.nil{}}, Fl.Op.exp{f, as}, n, rest(bs, u), h, m, g(bs, u, y)))

def open.is(s: Fa.Sym, +n: Nat, body: Fa.Sym -> Fa.Sym -> Nat -> Fa.Flat, -h: Nt.Home, -m: Nat, g: @+a: Fa.Sym -> @+b: Fa.Sym -> @+k: Nat -> Is(body(a, b, k), h, m)) -> Is(Fa.Flat.open(s, n, body), h, m):
  match s:
    case Fa.Sym.list{_, +a, +b}:
      g(a, b, n)
    case Fa.Sym.atom{a}:
      with.is(body(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n), d => Fl.Code.open{a, d}, h, m, g(Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}, 2n+n))

# Codes
# -----

# Code.flat makes the blocks of the numbers from u on
def flat.is(c: Cd.Code, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +env: Fa.Env(), +n: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +m: Nat, +x: Down(bs, h, m, u)) -> Is(Fa.Code.flat(c, Fa.Place{h, ns}, env, n, bs, u), h, m):
  match c:
    case Cd.Code.ret{_}:
      x
    case Cd.Code.lit{_}:
      x
    case Cd.Code.eval{_}:
      x
    case Cd.Code.app{_, _, _}:
      x
    case Cd.Code.apply{_, _, _}:
      x
    case Cd.Code.call{_, _}:
      x
    case Cd.Code.jump{_}:
      x
    case Cd.Code.min{_, _}:
      x
    case Cd.Code.stuck{}:
      x
    case Cd.Code.push{+f, +as, +d}:
      push.is(Fa.Caps.of(Fa.Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}]), h, ns, as2 => n2 => Fa.Code.flat(f, Fa.Place{h, ns}, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => Fa.Code.flat(d, Fa.Place{h, ns}, env, n, bs2, u2), m,
        +as2 => +n2 => flat.is(f, h, ns, Fa.Env.of(as2), n2, bs, u, m, x), +bs2 => +u2 => +y => flat.is(d, h, ns, env, n, bs2, u2, m, y))
    case Cd.Code.tup{+q, +a, +b, +d}:
      with.is(Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.level(env, n), 1n+n, bs, u), d2 => Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(env, a), Fa.Atom.flat(env, b)}, d2}, h, m,
        flat.is(d, h, ns, Fa.Env.level(env, n), 1n+n, bs, u, m, x))
    case Cd.Code.con{+a, +b, +d}:
      +env2 = Fa.Env.push(env, Fa.Sym.list{n, Fa.Env.sym(env, a), Fa.Env.sym(env, b)})
      with.is(Fa.Code.flat(d, Fa.Place{h, ns}, env2, 1n+n, bs, u), d2 => Fl.Code.op{Fl.Op.con{Fa.Atom.flat(env, a), Fa.Atom.flat(env, b)}, d2}, h, m, flat.is(d, h, ns, env2, 1n+n, bs, u, m, x))
    case Cd.Code.clo{+l, +f, +as, +d}:
      clo.is(Fa.Caps.of(Fa.Atoms.flat(env, as), 1n, [Fl.Atom.loc{0n}]), h, ns, l, n, as2 => n2 => Fa.Code.flat(f, Fa.Place{h, ns}, Fa.Env.of(as2), n2, bs, u),
        bs2 => u2 => a => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2), m,
        +as2 => +n2 => flat.is(f, h, ns, Fa.Env.of(as2), n2, bs, u, m, x), +bs2 => +u2 => +y => +a => +n2 => flat.is(d, h, ns, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2, m, y))
    case Cd.Code.exp{+f, +as, +d}:
      exp.is(Fa.Caps.of(Fa.Atoms.flat(env, as), 0n, Nil{}), h, ns, n, as2 => n2 => Fa.Code.flat(f, Fa.Place{h, ns}, Fa.Env.of(as2), n2, bs, u),
        bs2 => u2 => a => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2), m,
        +as2 => +n2 => flat.is(f, h, ns, Fa.Env.of(as2), n2, bs, u, m, x), +bs2 => +u2 => +y => +a => +n2 => flat.is(d, h, ns, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2, m, y))
    case Cd.Code.pap{+k, +l, +a, +d}:
      with.is(Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.level(env, n), 1n+n, bs, u), d2 => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(k, l), [Fa.Atom.flat(env, a)]}, d2}, h, m,
        flat.is(d, h, ns, Fa.Env.level(env, n), 1n+n, bs, u, m, x))
    case Cd.Code.more{+a, +c1, +c2}:
      +y = flat.is(c1, h, ns, env, n, bs, u, m, x)
      K1.more.any(r => Is(r, h, m), Fa.Env.sym(env, a), z => Fa.Code.flat(c1, Fa.Place{h, ns}, env, n, bs, u), z => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(c1, Fa.Place{h, ns}, env, n, bs, u), bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs2, u2), ch => cm => Fl.Code.more{Fa.Atom.flat(env, a), ch, cm}),
        y, flat.is(c2, h, ns, env, n, bs, u, m, x),
        or.is(Fa.Code.flat(c1, Fa.Place{h, ns}, env, n, bs, u), bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs2, u2), ch => cm => Fl.Code.more{Fa.Atom.flat(env, a), ch, cm}, h, m, y,
          +bs2 => +u2 => +w => flat.is(c2, h, ns, env, n, bs2, u2, m, w)))
    case Cd.Code.open{+a, +d}:
      open.is(Fa.Env.sym(env, a), n, s => t => n2 => Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.push(Fa.Env.push(env, s), t), n2, bs, u), h, m,
        +s => +t => +n2 => flat.is(d, h, ns, Fa.Env.push(Fa.Env.push(env, s), t), n2, bs, u, m, x))
    case Cd.Code.split{+q, +a, +d}:
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.levels(2n, n, env), 2n+n, bs, u)
      K1.apart.any(z => Is(z, h, m), Fa.Atom.flat(env, a), bs, u, z => Fa.Flat.with(r, d2 => Fa.Split.code(q, Fa.Atom.flat(env, a), n, d2)), x,
        with.is(r, d2 => Fa.Split.code(q, Fa.Atom.flat(env, a), n, d2), h, m, flat.is(d, h, ns, Fa.Env.levels(2n, n, env), 2n+n, bs, u, m, x)))
    case Cd.Code.unpair{+a, +d}:
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, Fa.Env.levels(3n, n, env), 3n+n, bs, u)
      K1.apart.any(z => Is(z, h, m), Fa.Atom.flat(env, a), bs, u, z => Fa.Flat.with(r, d2 => Fl.Code.unpair{Fa.Atom.flat(env, a), d2}), x,
        with.is(r, d2 => Fl.Code.unpair{Fa.Atom.flat(env, a), d2}, h, m, flat.is(d, h, ns, Fa.Env.levels(3n, n, env), 3n+n, bs, u, m, x)))
    case Cd.Code.data{+a, +d}:
      +y = flat.is(d, h, ns, env, n, bs, u, m, x)
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, env, n, bs, u)
      K1.test.any(z => Is(z, h, m), Fa.Atom.flat(env, a), v => Fl.Val.is_data(v), bs, u, z => r, d2 => Fl.Code.data{Fa.Atom.flat(env, a), d2}, x, y, with.is(r, d2 => Fl.Code.data{Fa.Atom.flat(env, a), d2}, h, m, y))
    case Cd.Code.rfl{+a, +d}:
      +y = flat.is(d, h, ns, env, n, bs, u, m, x)
      +r = Fa.Code.flat(d, Fa.Place{h, ns}, env, n, bs, u)
      K1.test.any(z => Is(z, h, m), Fa.Atom.flat(env, a), v => Fa.Val.is_rfl(v), bs, u, z => r, d2 => Fl.Code.rfl{Fa.Atom.flat(env, a), d2}, x, y, with.is(r, d2 => Fl.Code.rfl{Fa.Atom.flat(env, a), d2}, h, m, y))
    case Cd.Code.mat{+a, +k, +c1, +c2}:
      +y = flat.is(c1, h, ns, env, n, bs, u, m, x)
      +r = Fa.Code.flat(c1, Fa.Place{h, ns}, env, n, bs, u)
      K1.mat.any(z => Is(z, h, m), Fa.Atom.flat(env, a), k, bs, u, z => r, z => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs, u),
        z => Fa.Flat.or(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs2, u2), ch => cm => Fl.Code.mat{Fa.Atom.flat(env, a), k, ch, cm}),
        x, y, flat.is(c2, h, ns, env, n, bs, u, m, x),
        or.is(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, n, bs2, u2), ch => cm => Fl.Code.mat{Fa.Atom.flat(env, a), k, ch, cm}, h, m, y,
          +bs2 => +u2 => +w => flat.is(c2, h, ns, env, n, bs2, u2, m, w)))
    case Cd.Code.case{+a, +k, +l, +c1, +c2}:
      +r = Fa.Code.flat(c1, Fa.Place{h, ns}, Fa.Env.levels(l, 1n+n, env), Nat.add(l, 1n+n), bs, u)
      K1.apart.any(z => Is(z, h, m), Fa.Atom.flat(env, a), bs, u, z => Fa.Flat.or(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, 1n+n, bs2, u2), ch => cm => Fl.Code.norm{Fa.Atom.flat(env, a), Fl.Code.arm{Fl.Atom.loc{n}, k, l, ch, Fl.Code.stuck{}, cm}}), x,
        or.is(r, bs2 => u2 => Fa.Code.flat(c2, Fa.Place{h, ns}, env, 1n+n, bs2, u2), ch => cm => Fl.Code.norm{Fa.Atom.flat(env, a), Fl.Code.arm{Fl.Atom.loc{n}, k, l, ch, Fl.Code.stuck{}, cm}},
          h, m, flat.is(c1, h, ns, Fa.Env.levels(l, 1n+n, env), Nat.add(l, 1n+n), bs, u, m, x),
          +bs2 => +u2 => +w => flat.is(c2, h, ns, env, 1n+n, bs2, u2, m, w)))
    case Cd.Code.cut{+as, +d}:
      flat.is(d, h, ns, Fa.Env.cut(as, env, Lv.Levels.none(Fa.Sym)), n, bs, u, m, x)

# Blocks
# ------

def con.is(+b: Fl.Block, -bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, x: Ok(Fl.Block.is_at(b, Nt.Home.fn(h, u))), y: Ok(Fs.Blocks.are_of(bs, h, 1n+u))) -> Ok(Fs.Blocks.are_of(Con{b, bs}, h, u)):
  K.and.i(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(bs, h, 1n+u), x, y)

# the blocks bs from the last one on, then those of next: these start at the number u
def rev.is(bs: List<&2, Fl.Block>, +next: List<&2, Fl.Block>, +h: Nt.Home, +m: Nat, u: Nat, +x: Down(bs, h, m, u), y: Ok(Fs.Blocks.are_of(next, h, u))) -> Ok(Fs.Blocks.are_of(Fa.Blocks.rev(bs, next), h, m)):
  match bs u:
    case Nil{} +u0:
      %Equal.sym(Nat, m, u0, x) : Ok(Fs.Blocks.are_of(next, h, _)); y
    case Con{_, _} 0n:
      K.ff(Ok(Fs.Blocks.are_of(Fa.Blocks.rev(bs, next), h, m)), x)
    case Con{+b, +rest} 1n+(+v):
      rev.is(rest, Con{b, next}, h, m, v, K.p2.snd(Ok(Fl.Block.is_at(b, Nt.Home.fn(h, v))), Down(rest, h, m, v), x),
        con.is(b, next, h, v, K.p2.fst(Ok(Fl.Block.is_at(b, Nt.Home.fn(h, v))), Down(rest, h, m, v), x), y))

# the blocks of a code that makes them from the number 1n+u on
def run.is(r: Fa.Flat, +f: Nt.Fn, +n: Nat, +h: Nt.Home, +u: Nat, x: Is(r, h, 1n+u), y: Ok(Nt.Fn.is_eq(f, Nt.Home.fn(h, u)))) -> Ok(Fs.Blocks.are_of(Fa.Flat.blocks(r, f, n, Nil{}), h, u)):
  match r:
    case Fa.Flat{+c, +bs, +u2}:
      con.is(Fl.Block{f, Fl.Way.run{}, n, c}, Fa.Blocks.rev(bs, Nil{}), h, u, y, rev.is(bs, Nil{}, h, 1n+u, u2, x, {==}))

def tree.is(r: Fa.Flat, +k: List<&2, Word(8n)>, x: Is(r, Nt.Home.def{Nt.Side.tree{}, k}, 4n)) ->
  Ok(Fs.Blocks.are_of(Fa.Flat.blocks(r, Nt.Fn.tree(k), 1n, [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}]), Nt.Home.def{Nt.Side.tree{}, k}, 0n)):
  match r:
    case Fa.Flat{+c, +bs, +u}:
      +h = {Nt.Home.def{Nt.Side.tree{}, k} : Nt.Home}
      +new = Fa.Blocks.rev(bs, Nil{})
      +b = {Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}} : Fl.Block}
      +bs3 = {Con{b, new} : List<&2, Fl.Block>}
      +bs2 = {Con{Fa.Block.pap(k, True{}), bs3} : List<&2, Fl.Block>}
      con.is(Fl.Block{Nt.Fn.tree(k), Fl.Way.run{}, 1n, c}, Con{Fa.Block.pap(k, False{}), bs2}, h, 0n, fn.def(Nt.Side.tree{}, k, 0n),
        con.is(Fa.Block.pap(k, False{}), bs2, h, 1n, fn.def(Nt.Side.tree{}, k, 1n), con.is(Fa.Block.pap(k, True{}), bs3, h, 2n, fn.def(Nt.Side.tree{}, k, 2n),
          con.is(b, new, h, 3n, fn.def(Nt.Side.tree{}, k, 3n), rev.is(bs, Nil{}, h, 4n, u, x, {==})))))

def values.is(ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>) -> Ok(Fs.Blocks.are_of(Fa.Vals.blocks(ds, k, i, all), Nt.Home.def{Nt.Side.value{}, k}, i)):
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      con.is(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all)}, Fa.Vals.blocks(rest, k, 1n+i, all), Nt.Home.def{Nt.Side.value{}, k}, i, fn.def(Nt.Side.value{}, k, i), values.is(rest, k, 1n+i, all))

# Defs
# ----

def side.is(s: Nt.Side, +ns: Nm.Trie<Fc.Info>, +ds: List<&2, Bool>, d: Cd.Def) -> Ok(Fs.Blocks.are_of(Pl.Side.blocks(s, ns, ds, d), Nt.Home.def{s, Cd.Def.name(d)}, 0n)):
  match s d:
    case Nt.Side.call{} Cd.Def.fun{+k, _, _}:
      +n = List.length(&2, Bool, ds)
      con.is(Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, n, Fa.Args.code(k, ds, Fa.Atoms.levels(n, 0n), n)}, Nil{}, Nt.Home.def{Nt.Side.call{}, k}, 0n, fn.def(Nt.Side.call{}, k, 0n), {==})
    case Nt.Side.call{} Cd.Def.run{+k, +c}:
      +h = {Nt.Home.def{Nt.Side.call{}, k} : Nt.Home}
      +env = Fa.Env.of([Fl.Atom.imm{Fl.Val.nil{}}])
      run.is(Fa.Code.flat(c, Fa.Place{h, ns}, env, 0n, Nil{}, 1n), Nt.Fn.call(k), 0n, h, 0n, flat.is(c, h, ns, env, 0n, Nil{}, 1n, 1n, {==}), fn.def(Nt.Side.call{}, k, 0n))
    case Nt.Side.value{} Cd.Def.fun{+k, _, _}:
      values.is(ds, k, 0n, ds)
    case Nt.Side.value{} Cd.Def.run{+k, _}:
      values.is(ds, k, 0n, ds)
    case Nt.Side.tree{} Cd.Def.fun{+k, _, +c}:
      +h = {Nt.Home.def{Nt.Side.tree{}, k} : Nt.Home}
      +env = Fa.Env.of([Fl.Atom.loc{0n}])
      tree.is(Fa.Code.flat(c, Fa.Place{h, ns}, env, 1n, Nil{}, 4n), k, flat.is(c, h, ns, env, 1n, Nil{}, 4n, 4n, {==}))
    case Nt.Side.tree{} Cd.Def.run{_, _}:
      {==}

def code.name(g: Nv.Sig, -sg: Nm.Trie<Nv.Sig>, -k: List<&2, Word(8n)>, -v: Bk.Term) -> {Cd.Def.name(Nv.Def.code.of(g, sg, k, v)) == k : List<&2, Word(8n)>}:
  match g:
    case Nv.Sig.fun{_}:
      {==}
    case Nv.Sig.run{}:
      {==}

def Sp.names(s, sg, ns, d):
  match d:
    case Bk.Def{+k, _, +v, _}:
      +g = Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v))
      +c = Nv.Def.code.of(g, sg, k, v)
      %code.name(g, sg, k, v) : Ok(Fs.Blocks.are_of(Pl.Side.blocks(s, ns, Fc.Def.args(Nv.Term.is_fun(v), v), c), Nt.Home.def{s, _}, 0n))
      side.is(s, ns, Fc.Def.args(Nv.Term.is_fun(v), v), c)
