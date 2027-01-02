# selection: the jumps of a joined code
# =====================================
#
# A joined code has the codes of blocks of its home in it, and a jump has as many atoms as before:
# so each jump goes to a block that takes so many values.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Names/impl.bend as Nm
import ../../../Shared/proofs/split.bend as By

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Atms() -> Data:
  List<&2, Fl.Atom>

# the jumps of c are fine
def Ok(+c: Fl.Code, +B: Bls()) -> Data:
  T(Fs.Code.jumps(c, B))

def both(-a: Bool, -b: Bool, x: T(a), y: T(b)) -> T(Bool.and(a, b)):
  %Equal.sym(Bool, a, True{}, x) : T(Bool.and(_, b))
  y

# Parts of a joined code
# ----------------------

def ops(os: List<&2, Fl.Op>, -c: Fl.Code, +B: Bls(), w: Ok(c, B)) -> Ok(Sl.Ops.code(os, c), B):
  match os:
    case Nil{}:
      w
    case Con{_, +rest}:
      ops(rest, c, B, w)

def helds(ws: List<&2, Sl.Held>, +c: Fl.Code, +B: Bls(), w: Ok(c, B)) -> Ok(Sl.Helds.code(ws, c), B):
  match ws:
    case Nil{}:
      w
    case Con{Sl.Held{+f, +as}, +rest}:
      helds(rest, Fl.Code.push{f, as, c}, B, w)

def got(g: Sl.Got, +B: Bls(), -go: List<&2, Fl.Atom> -> Nat -> Fl.Code, k: @+as: Atms() -> @+m: Nat -> Ok(go(as, m), B)) -> Ok(Sl.Got.code(g, go), B):
  match g:
    case Sl.Got{+as, +os, +n}:
      ops(os, go(as, n), B, k(as, n))

# g has r atoms
def Len(g: Sl.Got, +r: Nat) -> Data:
  match g:
    case Sl.Got{+as, _, _}:
      {List.length(&2, Fl.Atom, as) == r : Nat}

def got.len(g: Sl.Got, +B: Bls(), +r: Nat, l: Len(g, r), -go: List<&2, Fl.Atom> -> Nat -> Fl.Code, k: @+as: Atms() -> @+m: Nat -> @+e: {List.length(&2, Fl.Atom, as) == r : Nat} -> Ok(go(as, m), B)) -> Ok(Sl.Got.code(g, go), B):
  match g:
    case Sl.Got{+as, +os, +n}:
      ops(os, go(as, n), B, k(as, n, l))

def len.one(g: Sl.Got, +a: Fl.Atom, +os: List<&2, Fl.Op>, +r: Nat, l: Len(g, r)) -> Len(Sl.Got.before([a], os, g), 1n+r):
  match g:
    case Sl.Got{+as, _, _}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Fl.Atom, as), r, l)

# as many atoms as before
def len.of(as: Atms(), +env: List<&2, Sl.Sym>, +n: Nat) -> Len(Sl.Gots.of(as, env, n), List.length(&2, Fl.Atom, as)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      {\{Sl.Sym.atom: +a2 => len.one(Sl.Gots.of(rest, env, n), a2, Nil{}, List.length(&2, Fl.Atom, rest), len.of(rest, env, n)); \{Sl.Sym.ctor: +c => +cs => len.one(Sl.Gots.of(rest, env, 1n+n), Sl.Loc(n), [Fl.Op.ctor{c, cs}], List.length(&2, Fl.Atom, rest), len.of(rest, env, 1n+n)); \{}}} : @s2: Sl.Sym -> Len(Sl.Got.then(Sl.Sym.got(s2, n), m3 => Sl.Gots.of(rest, env, m3)), 1n+List.length(&2, Fl.Atom, rest))}(Sl.Env.sym(env, a))

def sym(s: Sl.Sym, +B: Bls(), -f: List<&2, Word(8n)> -> List<&2, Fl.Atom> -> Fl.Code, -g: Unit -> Fl.Code, x: @+k: List<&2, Word(8n)> -> @+as: Atms() -> Ok(f(k, as), B), y: Ok(g(Unit{}), B)) -> Ok(Sl.Sym.code(s, f, g), B):
  match s:
    case Sl.Sym.ctor{+k, +as}:
      x(k, as)
    case Sl.Sym.atom{_}:
      y

def bool(b: Bool, +B: Bls(), -h: Unit -> Fl.Code, -m: Unit -> Fl.Code, x: Ok(h(Unit{}), B), y: Ok(m(Unit{}), B)) -> Ok(Sl.Bool.code(b, h, m), B):
  match b:
    case True{}:
      x
    case False{}:
      y

# The codes of the home
# ---------------------

def Good(b: Maybe<&2, Fl.Block>, +B: Bls()) -> Data:
  match b:
    case None{}:
      Unit
    case Some{+x}:
      T(Fs.Block.jumps(x, B))

def Cod(c: Maybe<&2, Fl.Code>, +B: Bls()) -> Data:
  match c:
    case None{}:
      Unit
    case Some{+x}:
      Ok(x, B)

# the jumps of each block
def All(all: Bls(), +B: Bls()) -> Data:
  match all:
    case Nil{}:
      Unit
    case Con{+b, rest}:
      K.P2(T(Fs.Block.jumps(b, B)), All(rest, B))

def all.get(all: Bls(), u: Nat, +B: Bls(), g: All(all, B)) -> Good(List.get(&2, Fl.Block, all, u), B):
  match all u:
    case Nil{} _:
      Unit{}
    case Con{_, _} 0n:
      (x, _) = g
      x
    case Con{_, +rest} 1n+(+p):
      (_, y) = g
      all.get(rest, p, B, y)

def next(x: Sl.Next, +n: Nat, +m: Fl.Code, +B: Bls(), -go: List<&2, Sl.Known> -> Sl.Sym -> Nat -> Fl.Code, +w: Ok(m, B), k: @+a: List<&2, Sl.Known> -> @+s: Sl.Sym -> @+i: Nat -> Ok(go(a, s, i), B)) -> Ok(Sl.Next.code(x, n, m, go), B):
  match x:
    case Sl.Next.jump{}:
      w
    case Sl.Next.size{+a}:
      both(Fs.Code.jumps(go([Sl.Known.u32{n}], Sl.Sym.pair(a, Sl.Loc(n)), 1n+n), B), Fs.Code.jumps(m, B), k([Sl.Known.u32{n}], Sl.Sym.pair(a, Sl.Loc(n)), 1n+n), w)
    case Sl.Next.get{+a, _, _}:
      both(Fs.Code.jumps(go(Nil{}, Sl.Sym.pair(a, Sl.Loc(n)), 1n+n), B), Fs.Code.jumps(m, B), k(Nil{}, Sl.Sym.pair(a, Sl.Loc(n)), 1n+n), w)
    case Sl.Next.set{_, _, _, _}:
      -c = go(Nil{}, Sl.Sym.pair(Sl.Loc(1n+n), Sl.Loc(n)), 2n+n)
      both(Bool.and(Fs.Code.jumps(c, B), Fs.Code.jumps(m, B)), Fs.Code.jumps(m, B), both(Fs.Code.jumps(c, B), Fs.Code.jumps(m, B), k(Nil{}, Sl.Sym.pair(Sl.Loc(1n+n), Sl.Loc(n)), 2n+n), w), w)

# The joined code
# ---------------

def join(z: Nat, c: Fl.Code, +n: Nat, +env: List<&2, Sl.Sym>, +ks: List<&2, Sl.Known>, +ws: List<&2, Sl.Held>, +h: Nt.Home, +all: Bls(), +B: Bls(), +g: All(all, B), +w: Ok(c, B)) -> Ok(Sl.Code.join(z, c, n, env, ks, ws, h, all), B):
  match z c:
    case +z0 Fl.Code.op{+o, +d}:
      got(Sl.Gots.of(Sl.Op.atoms(o), env, n), B, +as => +m => Fl.Code.op{Sl.Op.on(o, as), Sl.Code.join(z0, d, 1n+m, Sl.Syms.more(env, 1n, m), Con{Sl.Known.op{m, Sl.Op.on(o, as)}, ks}, ws, h, all)}, as => m => join(z0, d, 1n+m, Sl.Syms.more(env, 1n, m), Con{Sl.Known.op{m, Sl.Op.on(o, as)}, ks}, ws, h, all, B, g, w))
    case +z0 Fl.Code.push{+f, +bs, +d}:
      got(Sl.Gots.of(bs, env, n), B, +as => +m => Sl.Code.join(z0, d, m, env, ks, Con{Sl.Held{f, as}, ws}, h, all), as => m => join(z0, d, m, env, ks, Con{Sl.Held{f, as}, ws}, h, all, B, g, w))
    case +z0 Fl.Code.norm{+a, +d}:
      sym(Sl.Env.sym(env, a), B, k => as => Sl.Code.join(z0, d, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, h, all), u => Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.norm{Sl.Atoms.nth(as, 0n), Sl.Code.join(z0, d, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)}), k => as => join(z0, d, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, h, all, B, g, w), got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.norm{Sl.Atoms.nth(as, 0n), Sl.Code.join(z0, d, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)}, as => m => join(z0, d, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all, B, g, w)))
    case +z0 Fl.Code.arm{+a, +k, +r, +x, +o, +y}:
      sym(Sl.Env.sym(env, a), B, j => as => Sl.Arm.code(j, as, k, r, bs => Sl.Code.join(z0, x, n, List.append(&2, Sl.Sym, env, bs), ks, ws, h, all), u => Sl.Code.join(z0, o, n, env, ks, ws, h, all), u => Sl.Code.join(z0, y, n, env, ks, ws, h, all)), u => Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.arm{Sl.Atoms.nth(as, 0n), k, r, Sl.Code.join(z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), Sl.Code.join(z0, o, m, env, ks, ws, h, all), Sl.Code.join(z0, y, m, env, ks, ws, h, all)}), j => as => {\{True: \{True: join(z0, x, n, List.append(&2, Sl.Sym, env, Sl.Syms.atoms(as)), ks, ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B), K.and.l(Bool.and(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B)), Fs.Code.jumps(y, B), w))); \{False: join(z0, o, n, env, ks, ws, h, all, B, g, K.and.r(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B), K.and.l(Bool.and(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B)), Fs.Code.jumps(y, B), w))); \{}}}; \{False: _ => join(z0, y, n, env, ks, ws, h, all, B, g, K.and.r(Bool.and(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B)), Fs.Code.jumps(y, B), w)); \{}}} : @a2: Bool -> @b2: Bool -> Ok(Sl.Arm.pick(a2, b2, u => Sl.Code.join(z0, x, n, List.append(&2, Sl.Sym, env, Sl.Syms.atoms(as)), ks, ws, h, all), u => Sl.Code.join(z0, o, n, env, ks, ws, h, all), u => Sl.Code.join(z0, y, n, env, ks, ws, h, all)), B)}(Nm.Name.same(j, k), Nat.is_eq(List.length(&2, Fl.Atom, as), r)), got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.arm{Sl.Atoms.nth(as, 0n), k, r, Sl.Code.join(z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), Sl.Code.join(z0, o, m, env, ks, ws, h, all), Sl.Code.join(z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Bool.and(Fs.Code.jumps(Sl.Code.join(z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), B), Fs.Code.jumps(Sl.Code.join(z0, o, m, env, ks, ws, h, all), B)), Fs.Code.jumps(Sl.Code.join(z0, y, m, env, ks, ws, h, all), B), K.and.i(Fs.Code.jumps(Sl.Code.join(z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), B), Fs.Code.jumps(Sl.Code.join(z0, o, m, env, ks, ws, h, all), B), join(z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B), K.and.l(Bool.and(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B)), Fs.Code.jumps(y, B), w))), join(z0, o, m, env, ks, ws, h, all, B, g, K.and.r(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B), K.and.l(Bool.and(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B)), Fs.Code.jumps(y, B), w)))), join(z0, y, m, env, ks, ws, h, all, B, g, K.and.r(Bool.and(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B)), Fs.Code.jumps(y, B), w)))))
    case +z0 Fl.Code.open{+a, +d}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.open{Sl.Atoms.nth(as, 0n), Sl.Code.join(z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, as => m => join(z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all, B, g, w))
    case +z0 Fl.Code.split{+q, +a, +d}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.split{q, Sl.Atoms.nth(as, 0n), Sl.Code.join(z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, as => m => join(z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all, B, g, w))
    case +z0 Fl.Code.unpair{+a, +d}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.unpair{Sl.Atoms.nth(as, 0n), Sl.Code.join(z0, d, 3n+m, Sl.Syms.more(env, 3n, m), ks, ws, h, all)}, as => m => join(z0, d, 3n+m, Sl.Syms.more(env, 3n, m), ks, ws, h, all, B, g, w))
    case +z0 Fl.Code.pair{+q, +a, +d}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.pair{q, Sl.Atoms.nth(as, 0n), Sl.Code.join(z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, as => m => join(z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all, B, g, w))
    case +z0 Fl.Code.data{+a, +d}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Sl.Bool.code(Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n)), u => Sl.Code.join(z0, d, m, env, ks, ws, h, all), u => Fl.Code.data{Sl.Atoms.nth(as, 0n), Sl.Code.join(z0, d, m, env, ks, ws, h, all)}), as => m => bool(Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n)), B, u => Sl.Code.join(z0, d, m, env, ks, ws, h, all), u => Fl.Code.data{Sl.Atoms.nth(as, 0n), Sl.Code.join(z0, d, m, env, ks, ws, h, all)}, join(z0, d, m, env, ks, ws, h, all, B, g, w), join(z0, d, m, env, ks, ws, h, all, B, g, w)))
    case +z0 Fl.Code.rfl{+a, +d}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.rfl{Sl.Atoms.nth(as, 0n), Sl.Code.join(z0, d, m, env, ks, ws, h, all)}, as => m => join(z0, d, m, env, ks, ws, h, all, B, g, w))
    case +z0 Fl.Code.mat{+a, +k, +x, +y}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.mat{Sl.Atoms.nth(as, 0n), k, Sl.Code.join(z0, x, m, env, ks, ws, h, all), Sl.Code.join(z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Fs.Code.jumps(Sl.Code.join(z0, x, m, env, ks, ws, h, all), B), Fs.Code.jumps(Sl.Code.join(z0, y, m, env, ks, ws, h, all), B), join(z0, x, m, env, ks, ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w)), join(z0, y, m, env, ks, ws, h, all, B, g, K.and.r(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w))))
    case +z0 Fl.Code.more{+a, +x, +y}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.more{Sl.Atoms.nth(as, 0n), Sl.Code.join(z0, x, m, env, ks, ws, h, all), Sl.Code.join(z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Fs.Code.jumps(Sl.Code.join(z0, x, m, env, ks, ws, h, all), B), Fs.Code.jumps(Sl.Code.join(z0, y, m, env, ks, ws, h, all), B), join(z0, x, m, env, ks, ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w)), join(z0, y, m, env, ks, ws, h, all, B, g, K.and.r(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w))))
    case +z0 Fl.Code.num{+t, +a, +x, +y}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Sl.Bool.code(Nat.is_lt(z0, Sl.Join.limit()) && (Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n))), u => Sl.Code.join(z0, x, m, env, ks, ws, h, all), u => Fl.Code.num{t, Sl.Atoms.nth(as, 0n), Sl.Code.join(z0, x, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all), Sl.Code.join(z0, y, m, env, ks, ws, h, all)}), as => m => bool(Nat.is_lt(z0, Sl.Join.limit()) && (Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n))), B, u => Sl.Code.join(z0, x, m, env, ks, ws, h, all), u => Fl.Code.num{t, Sl.Atoms.nth(as, 0n), Sl.Code.join(z0, x, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all), Sl.Code.join(z0, y, m, env, ks, ws, h, all)}, join(z0, x, m, env, ks, ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w)), K.and.i(Fs.Code.jumps(Sl.Code.join(z0, x, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all), B), Fs.Code.jumps(Sl.Code.join(z0, y, m, env, ks, ws, h, all), B), join(z0, x, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w)), join(z0, y, m, env, ks, ws, h, all, B, g, K.and.r(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w)))))
    case +z0 Fl.Code.test{+r, +a, +b, +x, +y}:
      got(Sl.Gots.of([a, b], env, n), B, +as => +m => Fl.Code.test{r, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Code.join(z0, x, m, env, ks, ws, h, all), Sl.Code.join(z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Fs.Code.jumps(Sl.Code.join(z0, x, m, env, ks, ws, h, all), B), Fs.Code.jumps(Sl.Code.join(z0, y, m, env, ks, ws, h, all), B), join(z0, x, m, env, ks, ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w)), join(z0, y, m, env, ks, ws, h, all, B, g, K.and.r(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w))))
    case +z0 Fl.Code.len{+a, +x, +y}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.len{Sl.Atoms.nth(as, 0n), Sl.Code.join(z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Fs.Code.jumps(Sl.Code.join(z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), B), Fs.Code.jumps(Sl.Code.join(z0, y, m, env, ks, ws, h, all), B), join(z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w)), join(z0, y, m, env, ks, ws, h, all, B, g, K.and.r(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w))))
    case +z0 Fl.Code.at{+a, +k, +i, +x, +y}:
      got(Sl.Gots.of([a, k, i], env, n), B, +as => +m => Fl.Code.at{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Atoms.nth(as, 2n), Sl.Code.join(z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Fs.Code.jumps(Sl.Code.join(z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), B), Fs.Code.jumps(Sl.Code.join(z0, y, m, env, ks, ws, h, all), B), join(z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w)), join(z0, y, m, env, ks, ws, h, all, B, g, K.and.r(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w))))
    case +z0 Fl.Code.put{+a, +k, +i, +v, +x, +y}:
      got(Sl.Gots.of([a, k, i, v], env, n), B, +as => +m => Fl.Code.put{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Atoms.nth(as, 2n), Sl.Atoms.nth(as, 3n), Sl.Code.join(z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Fs.Code.jumps(Sl.Code.join(z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), B), Fs.Code.jumps(Sl.Code.join(z0, y, m, env, ks, ws, h, all), B), join(z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w)), join(z0, y, m, env, ks, ws, h, all, B, g, K.and.r(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w))))
    case 0n Fl.Code.ret{+a}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}), as => m => helds(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}, B, {==}))
    case 1n+(+p) Fl.Code.ret{+a}:
      sym(Sl.Env.sym(env, a), B, k => as => Sl.Held.code(ws, Sl.Got.code(Sl.Gots.of([a], env, n), as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), h, all, f => bs => rest => Sl.Code.join(p, f, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all)), u => Sl.Got.code(Sl.Gots.of([a], env, n), as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), k => as => {\{Nil: got(Sl.Gots.of([a], env, n), B, +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}), as => m => helds(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}, B, {==})); \{Con: \{Sl.Held: +f2 => +as2 => +rest2 => By.maybe(Fl.Code, Sl.Frame.code(Sl.Block.at(all, f2, h), 1n+List.length(&2, Fl.Atom, as2)), c2 => @g2: Cod(c2, B) -> Ok(Sl.Ret.code(c2, Sl.Got.code(Sl.Gots.of([a], env, n), as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), c4 => Sl.Code.join(p, c4, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(as2)}, ks, rest2, h, all)), B), g2 => got(Sl.Gots.of([a], env, n), B, +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}), as => m => helds(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}, B, {==})), +c0 => g2 => join(p, c0, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(as2)}, ks, rest2, h, all, B, g, g2))({\{None: g3 => Unit{}; \{Some: \{Fl.Block: _ => \{Fl.Way.frame: +m2 => +c3 => g3 => By.bool(Nat.is_eq(m2, 1n+List.length(&2, Fl.Atom, as2)), z2 => Cod(Sl.Frame.code.if(z2, c3), B), g3, Unit{}); \{Fl.Way.run: _ => _ => g3 => Unit{}; \{Fl.Way.fun: _ => _ => _ => g3 => Unit{}; \{Fl.Way.exp: _ => _ => g3 => Unit{}; \{}}}}}; \{}}; \{}}} : @b22: Maybe<&2, Fl.Block> -> @g3: Good(b22, B) -> Cod(Sl.Frame.code(b22, 1n+List.length(&2, Fl.Atom, as2)), B)}(Sl.Block.at(all, f2, h), By.bool(Nt.Fn.is_eq(f2, Nt.Home.fn(h, Sl.Fn.num(f2))), z3 => Good(Sl.Block.at.if(z3, List.get(&2, Fl.Block, all, Sl.Fn.num(f2))), B), all.get(all, Sl.Fn.num(f2), B, g), Unit{}))); \{}}; \{}}} : @ws2: List<&2, Sl.Held> -> Ok(Sl.Held.code(ws2, Sl.Got.code(Sl.Gots.of([a], env, n), as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), h, all, f => bs => rest => Sl.Code.join(p, f, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all)), B)}(ws), got(Sl.Gots.of([a], env, n), B, +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}), as => m => helds(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}, B, {==})))
    case 0n Fl.Code.jump{+f, +xs}:
      got.len(Sl.Gots.of(xs, env, n), B, List.length(&2, Fl.Atom, xs), len.of(xs, env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.jump{f, as}), as => m => e => helds(ws, Fl.Code.jump{f, as}, B, (%Equal.sym(Nat, List.length(&2, Fl.Atom, as), List.length(&2, Fl.Atom, xs), e) : T(Fs.Block.takes(Fl.Block.find(B, f), _)); w)))
    case 1n+(+p) Fl.Code.jump{+f, +xs}:
      got.len(Sl.Gots.of(xs, env, n), B, List.length(&2, Fl.Atom, xs), len.of(xs, env, n), +as => +m => Sl.Next.code(Sl.Next.of(Sl.Walk.at(Sl.Block.at(all, f, h), h, all), as, ks), m, Sl.Helds.code(ws, Fl.Code.jump{f, as}), js => s => +i => Sl.Code.join(p, Fl.Code.ret{Sl.Loc(0n)}, i, [s], List.append(&2, Sl.Known, js, ks), ws, h, all)), as => m => e => next(Sl.Next.of(Sl.Walk.at(Sl.Block.at(all, f, h), h, all), as, ks), m, Sl.Helds.code(ws, Fl.Code.jump{f, as}), B, js => s => +i => Sl.Code.join(p, Fl.Code.ret{Sl.Loc(0n)}, i, [s], List.append(&2, Sl.Known, js, ks), ws, h, all), helds(ws, Fl.Code.jump{f, as}, B, (%Equal.sym(Nat, List.length(&2, Fl.Atom, as), List.length(&2, Fl.Atom, xs), e) : T(Fs.Block.takes(Fl.Block.find(B, f), _)); w)), js => s => i => join(p, Fl.Code.ret{Sl.Loc(0n)}, i, [s], List.append(&2, Sl.Known, js, ks), ws, h, all, B, g, {==})))
    case _ Fl.Code.eval{+a}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Sl.Helds.code(ws, Fl.Code.eval{Sl.Atoms.nth(as, 0n)}), as => m => helds(ws, Fl.Code.eval{Sl.Atoms.nth(as, 0n)}, B, {==}))
    case _ Fl.Code.app{+d, +f, +x}:
      got(Sl.Gots.of([f, x], env, n), B, +as => +m => Sl.Helds.code(ws, Fl.Code.app{d, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), as => m => helds(ws, Fl.Code.app{d, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}, B, {==}))
    case _ Fl.Code.apply{+t, +f, +p}:
      got(Sl.Gots.of([f, p], env, n), B, +as => +m => Sl.Helds.code(ws, Fl.Code.apply{t, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), as => m => helds(ws, Fl.Code.apply{t, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}, B, {==}))
    case _ Fl.Code.min{+a, +b}:
      got(Sl.Gots.of([a, b], env, n), B, +as => +m => Sl.Helds.code(ws, Fl.Code.min{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), as => m => helds(ws, Fl.Code.min{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}, B, {==}))
    case _ Fl.Code.stuck{}:
      helds(ws, c, B, {==})

# the first instruction of a walk
def walk(t: Sl.Walk, +c: Fl.Code, +B: Bls(), w: Ok(c, B)) -> Ok(Sl.Walk.code(t, c), B):
  match t:
    case Sl.Walk.size{_, _}:
      w
    case Sl.Walk.get{_, _}:
      w
    case Sl.Walk.set{_, _}:
      w
    case Sl.Walk.new{_, _}:
      w
    case Sl.Walk.none{}:
      w

# LAW: the jumps of a joined block
def block(b: Fl.Block, +h: Nt.Home, +all: Bls(), +B: Bls(), +g: All(all, B), +w: T(Fs.Block.jumps(b, B))) -> T(Fs.Block.jumps(Sl.Block.join(b, h, all), B)):
  match b:
    case Fl.Block{+f, +k, +n, +c}:
      +d = Sl.Code.join(Sl.Join.limit(), c, n, Sl.Syms.atoms(Sl.Locs.from(n, 0n)), Nil{}, Nil{}, h, all)
      walk(Sl.Walk.of(h, all, b), d, B, join(Sl.Join.limit(), c, n, Sl.Syms.atoms(Sl.Locs.from(n, 0n)), Nil{}, Nil{}, h, all, B, g, w))
