# selection: the jumps of a joined code
# =====================================
#
# A joined code has the codes of blocks of its home in it, and a jump has as many atoms as before:
# so each jump goes to a block that takes so many values.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl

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
    case Con{o, +rest}:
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

def len.sym(s: Sl.Sym, +n: Nat, +as: Atms(), +env: List<&2, Sl.Sym>, +r: Nat, k: @+m: Nat -> Len(Sl.Gots.of(as, env, m), r)) -> Len(Sl.Got.then(Sl.Sym.got(s, n), m => Sl.Gots.of(as, env, m)), 1n+r):
  match s:
    case Sl.Sym.atom{+a}:
      len.one(Sl.Gots.of(as, env, n), a, Nil{}, r, k(n))
    case Sl.Sym.ctor{+c, +cs}:
      len.one(Sl.Gots.of(as, env, 1n+n), Sl.Loc(n), [Fl.Op.ctor{c, cs}], r, k(1n+n))

# as many atoms as before
def len.of(as: Atms(), +env: List<&2, Sl.Sym>, +n: Nat) -> Len(Sl.Gots.of(as, env, n), List.length(&2, Fl.Atom, as)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      len.sym(Sl.Env.sym(env, a), n, rest, env, List.length(&2, Fl.Atom, rest), m => len.of(rest, env, m))

def sym(s: Sl.Sym, +B: Bls(), -f: List<&2, Word(8n)> -> List<&2, Fl.Atom> -> Fl.Code, -g: Unit -> Fl.Code, x: @+k: List<&2, Word(8n)> -> @+as: Atms() -> Ok(f(k, as), B), y: Ok(g(Unit{}), B)) -> Ok(Sl.Sym.code(s, f, g), B):
  match s:
    case Sl.Sym.ctor{+k, +as}:
      x(k, as)
    case Sl.Sym.atom{_}:
      y

def pick(a: Bool, b: Bool, +B: Bls(), -h: Unit -> Fl.Code, -o: Unit -> Fl.Code, -m: Unit -> Fl.Code, x: Ok(h(Unit{}), B), y: Ok(o(Unit{}), B), z: Ok(m(Unit{}), B)) -> Ok(Sl.Arm.pick(a, b, h, o, m), B):
  match a b:
    case True{} True{}:
      x
    case True{} False{}:
      y
    case False{} _:
      z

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
    case Con{+b, +rest} 0n:
      (x, _) = g
      x
    case Con{+b, +rest} 1n+(+p):
      (_, y) = g
      all.get(rest, p, B, y)

def at.if(z: Bool, +b: Maybe<&2, Fl.Block>, +B: Bls(), g: Good(b, B)) -> Good(Sl.Block.at.if(z, b), B):
  match z:
    case True{}:
      g
    case False{}:
      Unit{}

def at(+all: Bls(), +f: Nt.Fn, +h: Nt.Home, +B: Bls(), g: All(all, B)) -> Good(Sl.Block.at(all, f, h), B):
  at.if(Nt.Fn.is_eq(f, Nt.Home.fn(h, Sl.Fn.num(f))), List.get(&2, Fl.Block, all, Sl.Fn.num(f)), B, all.get(all, Sl.Fn.num(f), B, g))

def frame.if(z: Bool, +c: Fl.Code, +B: Bls(), w: Ok(c, B)) -> Cod(Sl.Frame.code.if(z, c), B):
  match z:
    case True{}:
      w
    case False{}:
      Unit{}

def frame(b: Maybe<&2, Fl.Block>, +n: Nat, +B: Bls(), g: Good(b, B)) -> Cod(Sl.Frame.code(b, n), B):
  match b:
    case None{}:
      Unit{}
    case Some{Fl.Block{_, Fl.Way.frame{}, +m, +c}}:
      frame.if(Nat.is_eq(m, n), c, B, g)
    case Some{Fl.Block{_, Fl.Way.run{}, _, _}}:
      Unit{}
    case Some{Fl.Block{_, Fl.Way.fun{_}, _, _}}:
      Unit{}
    case Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      Unit{}

def ret(c: Maybe<&2, Fl.Code>, +B: Bls(), -old: Fl.Code, -go: Fl.Code -> Fl.Code, o: Ok(old, B), g: Cod(c, B), k: @+d: Fl.Code -> @+w: Ok(d, B) -> Ok(go(d), B)) -> Ok(Sl.Ret.code(c, old, go), B):
  match c:
    case Some{+c0}:
      k(c0, g)
    case None{}:
      o

def held(ws: List<&2, Sl.Held>, +B: Bls(), -old: Fl.Code, +h: Nt.Home, +all: Bls(), +g: All(all, B), -go: Fl.Code -> List<&2, Fl.Atom> -> List<&2, Sl.Held> -> Fl.Code, o: Ok(old, B),
  k: @+d: Fl.Code -> @+as: Atms() -> @+rest: List<&2, Sl.Held> -> @+w: Ok(d, B) -> Ok(go(d, as, rest), B)) -> Ok(Sl.Held.code(ws, old, h, all, go), B):
  match ws:
    case Nil{}:
      o
    case Con{Sl.Held{+f, +as}, +rest}:
      ret(Sl.Frame.code(Sl.Block.at(all, f, h), 1n+List.length(&2, Fl.Atom, as)), B, old, c => go(c, as, rest), o, frame(Sl.Block.at(all, f, h), 1n+List.length(&2, Fl.Atom, as), B, at(all, f, h, B, g)), d => w => k(d, as, rest, w))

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

def join(~limits: Cfg.Limits, z: Nat, c: Fl.Code, +n: Nat, +env: List<&2, Sl.Sym>, +ks: List<&2, Sl.Known>, +ws: List<&2, Sl.Held>, +h: Nt.Home, +all: Bls(), +B: Bls(), +g: All(all, B), +w: Ok(c, B)) -> Ok(Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), B):
  match z c:
    case +z0 Fl.Code.op{+o, +d}:
      got(Sl.Gots.of(Sl.Op.atoms(o), env, n), B, +as => +m => Fl.Code.op{Sl.Op.on(o, as), Sl.Code.join(~limits, z0, d, 1n+m, Sl.Syms.more(env, 1n, m), Con{Sl.Known.op{m, Sl.Op.on(o, as)}, ks}, ws, h, all)}, as => m => join(~limits, z0, d, 1n+m, Sl.Syms.more(env, 1n, m), Con{Sl.Known.op{m, Sl.Op.on(o, as)}, ks}, ws, h, all, B, g, w))
    case +z0 Fl.Code.push{+f, +bs, +d}:
      got(Sl.Gots.of(bs, env, n), B, +as => +m => Sl.Code.join(~limits, z0, d, m, env, ks, Con{Sl.Held{f, as}, ws}, h, all), as => m => join(~limits, z0, d, m, env, ks, Con{Sl.Held{f, as}, ws}, h, all, B, g, w))
    case +z0 Fl.Code.norm{+a, +d}:
      sym(Sl.Env.sym(env, a), B, k => as => Sl.Code.join(~limits, z0, d, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, h, all), u => Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.norm{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)}), k => as => join(~limits, z0, d, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{k, as}]), ks, ws, h, all, B, g, w), got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.norm{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)}, as => m => join(~limits, z0, d, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all, B, g, w)))
    case +z0 Fl.Code.arm{+a, +k, +r, +x, +o, +y}:
      sym(Sl.Env.sym(env, a), B, j => as => Sl.Arm.code(j, as, k, r, bs => Sl.Code.join(~limits, z0, x, n, List.append(&2, Sl.Sym, env, bs), ks, ws, h, all), u => Sl.Code.join(~limits, z0, o, n, env, ks, ws, h, all), u => Sl.Code.join(~limits, z0, y, n, env, ks, ws, h, all)), u => Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.arm{Sl.Atoms.nth(as, 0n), k, r, Sl.Code.join(~limits, z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), Sl.Code.join(~limits, z0, o, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}), j => as => pick(Sd.Name.is_eq(j, k), Nat.is_eq(List.length(&2, Fl.Atom, as), r), B, u => Sl.Code.join(~limits, z0, x, n, List.append(&2, Sl.Sym, env, Sl.Syms.atoms(as)), ks, ws, h, all), u => Sl.Code.join(~limits, z0, o, n, env, ks, ws, h, all), u => Sl.Code.join(~limits, z0, y, n, env, ks, ws, h, all), join(~limits, z0, x, n, List.append(&2, Sl.Sym, env, Sl.Syms.atoms(as)), ks, ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B), K.and.l(Bool.and(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B)), Fs.Code.jumps(y, B), w))), join(~limits, z0, o, n, env, ks, ws, h, all, B, g, K.and.r(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B), K.and.l(Bool.and(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B)), Fs.Code.jumps(y, B), w))), join(~limits, z0, y, n, env, ks, ws, h, all, B, g, K.and.r(Bool.and(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B)), Fs.Code.jumps(y, B), w))), got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.arm{Sl.Atoms.nth(as, 0n), k, r, Sl.Code.join(~limits, z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), Sl.Code.join(~limits, z0, o, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Bool.and(Fs.Code.jumps(Sl.Code.join(~limits, z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), B), Fs.Code.jumps(Sl.Code.join(~limits, z0, o, m, env, ks, ws, h, all), B)), Fs.Code.jumps(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all), B), K.and.i(Fs.Code.jumps(Sl.Code.join(~limits, z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), B), Fs.Code.jumps(Sl.Code.join(~limits, z0, o, m, env, ks, ws, h, all), B), join(~limits, z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B), K.and.l(Bool.and(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B)), Fs.Code.jumps(y, B), w))), join(~limits, z0, o, m, env, ks, ws, h, all, B, g, K.and.r(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B), K.and.l(Bool.and(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B)), Fs.Code.jumps(y, B), w)))), join(~limits, z0, y, m, env, ks, ws, h, all, B, g, K.and.r(Bool.and(Fs.Code.jumps(x, B), Fs.Code.jumps(o, B)), Fs.Code.jumps(y, B), w)))))
    case +z0 Fl.Code.open{+a, +d}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.open{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, as => m => join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all, B, g, w))
    case +z0 Fl.Code.split{+q, +a, +d}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.split{q, Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, as => m => join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all, B, g, w))
    case +z0 Fl.Code.unpair{+a, +d}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.unpair{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 3n+m, Sl.Syms.more(env, 3n, m), ks, ws, h, all)}, as => m => join(~limits, z0, d, 3n+m, Sl.Syms.more(env, 3n, m), ks, ws, h, all, B, g, w))
    case +z0 Fl.Code.pair{+q, +a, +d}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.pair{q, Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, as => m => join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all, B, g, w))
    case +z0 Fl.Code.data{+a, +d}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Sl.Bool.code(Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n)), u => Sl.Code.join(~limits, z0, d, m, env, ks, ws, h, all), u => Fl.Code.data{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, m, env, ks, ws, h, all)}), as => m => bool(Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n)), B, u => Sl.Code.join(~limits, z0, d, m, env, ks, ws, h, all), u => Fl.Code.data{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, m, env, ks, ws, h, all)}, join(~limits, z0, d, m, env, ks, ws, h, all, B, g, w), join(~limits, z0, d, m, env, ks, ws, h, all, B, g, w)))
    case +z0 Fl.Code.rfl{+a, +d}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.rfl{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, m, env, ks, ws, h, all)}, as => m => join(~limits, z0, d, m, env, ks, ws, h, all, B, g, w))
    case +z0 Fl.Code.mat{+a, +k, +x, +y}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.mat{Sl.Atoms.nth(as, 0n), k, Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Fs.Code.jumps(Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), B), Fs.Code.jumps(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all), B), join(~limits, z0, x, m, env, ks, ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w)), join(~limits, z0, y, m, env, ks, ws, h, all, B, g, K.and.r(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w))))
    case +z0 Fl.Code.more{+a, +x, +y}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.more{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Fs.Code.jumps(Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), B), Fs.Code.jumps(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all), B), join(~limits, z0, x, m, env, ks, ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w)), join(~limits, z0, y, m, env, ks, ws, h, all, B, g, K.and.r(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w))))
    case +z0 Fl.Code.num{+t, +a, +x, +y}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Sl.Bool.code(Nat.is_lt(z0, Cfg.limit(~Sl.Join.limit(limits))) && (Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n))), u => Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), u => Fl.Code.num{t, Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, x, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}), as => m => bool(Nat.is_lt(z0, Cfg.limit(~Sl.Join.limit(limits))) && (Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n))), B, u => Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), u => Fl.Code.num{t, Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, x, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, join(~limits, z0, x, m, env, ks, ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w)), K.and.i(Fs.Code.jumps(Sl.Code.join(~limits, z0, x, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all), B), Fs.Code.jumps(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all), B), join(~limits, z0, x, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w)), join(~limits, z0, y, m, env, ks, ws, h, all, B, g, K.and.r(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w)))))
    case +z0 Fl.Code.test{+r, +a, +b, +x, +y}:
      got(Sl.Gots.of([a, b], env, n), B, +as => +m => Fl.Code.test{r, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Fs.Code.jumps(Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), B), Fs.Code.jumps(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all), B), join(~limits, z0, x, m, env, ks, ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w)), join(~limits, z0, y, m, env, ks, ws, h, all, B, g, K.and.r(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w))))
    case +z0 Fl.Code.len{+a, +x, +y}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Fl.Code.len{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Fs.Code.jumps(Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), B), Fs.Code.jumps(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all), B), join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w)), join(~limits, z0, y, m, env, ks, ws, h, all, B, g, K.and.r(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w))))
    case +z0 Fl.Code.at{+a, +k, +i, +x, +y}:
      got(Sl.Gots.of([a, k, i], env, n), B, +as => +m => Fl.Code.at{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Atoms.nth(as, 2n), Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Fs.Code.jumps(Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), B), Fs.Code.jumps(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all), B), join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w)), join(~limits, z0, y, m, env, ks, ws, h, all, B, g, K.and.r(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w))))
    case +z0 Fl.Code.put{+a, +k, +i, +v, +x, +y}:
      got(Sl.Gots.of([a, k, i, v], env, n), B, +as => +m => Fl.Code.put{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Atoms.nth(as, 2n), Sl.Atoms.nth(as, 3n), Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, as => m => K.and.i(Fs.Code.jumps(Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), B), Fs.Code.jumps(Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all), B), join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all, B, g, K.and.l(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w)), join(~limits, z0, y, m, env, ks, ws, h, all, B, g, K.and.r(Fs.Code.jumps(x, B), Fs.Code.jumps(y, B), w))))
    case 0n Fl.Code.ret{+a}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}), as => m => helds(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}, B, {==}))
    case 1n+(+p) Fl.Code.ret{+a}:
      sym(Sl.Env.sym(env, a), B, k => as => Sl.Held.code(ws, Sl.Got.code(Sl.Gots.of([a], env, n), as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), h, all, f => bs => rest => Sl.Code.join(~limits, p, f, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all)), u => Sl.Got.code(Sl.Gots.of([a], env, n), as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), k => as => held(ws, B, Sl.Got.code(Sl.Gots.of([a], env, n), as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), h, all, g, f => bs => rest => Sl.Code.join(~limits, p, f, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all), got(Sl.Gots.of([a], env, n), B, +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}), as => m => helds(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}, B, {==})), f => bs => rest => v => join(~limits, p, f, n, Con{Sl.Sym.ctor{k, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all, B, g, v)), got(Sl.Gots.of([a], env, n), B, +as => +m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}), as => m => helds(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}, B, {==})))
    case 0n Fl.Code.jump{+f, +xs}:
      got.len(Sl.Gots.of(xs, env, n), B, List.length(&2, Fl.Atom, xs), len.of(xs, env, n), +as => +m => Sl.Helds.code(ws, Fl.Code.jump{f, as}), as => m => e => helds(ws, Fl.Code.jump{f, as}, B, (%Equal.sym(Nat, List.length(&2, Fl.Atom, as), List.length(&2, Fl.Atom, xs), e) : T(Fs.Block.takes(Fl.Block.find(B, f), _)); w)))
    case 1n+(+p) Fl.Code.jump{+f, +xs}:
      got.len(Sl.Gots.of(xs, env, n), B, List.length(&2, Fl.Atom, xs), len.of(xs, env, n), +as => +m => Sl.Next.code(Sl.Next.of(Sl.Walk.at(Sl.Block.at(all, f, h), h, all), as, ks), m, Sl.Helds.code(ws, Fl.Code.jump{f, as}), js => s => +i => Sl.Code.join(~limits, p, Fl.Code.ret{Sl.Loc(0n)}, i, [s], List.append(&2, Sl.Known, js, ks), ws, h, all)), as => m => e => next(Sl.Next.of(Sl.Walk.at(Sl.Block.at(all, f, h), h, all), as, ks), m, Sl.Helds.code(ws, Fl.Code.jump{f, as}), B, js => s => +i => Sl.Code.join(~limits, p, Fl.Code.ret{Sl.Loc(0n)}, i, [s], List.append(&2, Sl.Known, js, ks), ws, h, all), helds(ws, Fl.Code.jump{f, as}, B, (%Equal.sym(Nat, List.length(&2, Fl.Atom, as), List.length(&2, Fl.Atom, xs), e) : T(Fs.Block.takes(Fl.Block.find(B, f), _)); w)), js => s => i => join(~limits, p, Fl.Code.ret{Sl.Loc(0n)}, i, [s], List.append(&2, Sl.Known, js, ks), ws, h, all, B, g, {==})))
    case _ Fl.Code.eval{+a}:
      got(Sl.Gots.of([a], env, n), B, +as => +m => Sl.Helds.code(ws, Fl.Code.eval{Sl.Atoms.nth(as, 0n)}), as => m => helds(ws, Fl.Code.eval{Sl.Atoms.nth(as, 0n)}, B, {==}))
    case _ Fl.Code.app{+d, +f, +x}:
      got(Sl.Gots.of([f, x], env, n), B, +as => +m => Sl.Helds.code(ws, Fl.Code.app{d, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), as => m => helds(ws, Fl.Code.app{d, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}, B, {==}))
    case _ Fl.Code.apply{+t, +f, +p}:
      got(Sl.Gots.of([f, p], env, n), B, +as => +m => Sl.Helds.code(ws, Fl.Code.apply{t, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), as => m => helds(ws, Fl.Code.apply{t, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}, B, {==}))
    case _ Fl.Code.min{+a, +b}:
      got(Sl.Gots.of([a, b], env, n), B, +as => +m => Sl.Helds.code(ws, Fl.Code.min{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), as => m => helds(ws, Fl.Code.min{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}, B, {==}))
    case _ Fl.Code.stuck{}:
      helds(ws, Fl.Code.stuck{}, B, {==})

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
def block(~limits: Cfg.Limits, b: Fl.Block, +h: Nt.Home, +all: Bls(), +B: Bls(), +g: All(all, B), +w: T(Fs.Block.jumps(b, B))) -> T(Fs.Block.jumps(Sl.Block.join(~limits, b, h, all), B)):
  match b:
    case Fl.Block{+f, +k, +n, +c}:
      +d = Sl.Code.join(~limits, Cfg.limit(~Sl.Join.limit(limits)), c, n, Sl.Syms.atoms(Sl.Locs.from(n, 0n)), Nil{}, Nil{}, h, all)
      walk(Sl.Walk.of(h, all, Fl.Block{f, k, n, c}), d, B, join(~limits, Cfg.limit(~Sl.Join.limit(limits)), c, n, Sl.Syms.atoms(Sl.Locs.from(n, 0n)), Nil{}, Nil{}, h, all, B, g, w))
